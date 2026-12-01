# -*- coding: utf-8 -*-
"""卷密钥轮换离线演练:用途核验、audit 与冻结复算。

全部接口只处理占位编号(卷号 / 符号化密钥编号 / 封装票号),不执行任何加解密。
输入仅含:卷号、密钥编号、封装票、用途、轮换批次、不可导出标记。
上限:5 卷、10 密钥号、8 票、24 记录。

轮换生命周期(按事件重放确定各密钥号窗口):
  plan     轮换拟定,交接期开始 —— 开锁可用旧号或新号;
  activate 新版激活 —— 写入转移到新号,旧号写入窗口关闭;
  retire   交接终点 —— 旧号开锁失效。
"""
from __future__ import annotations

import copy
import hashlib
import json

MAX_VOLUMES, MAX_KEYS, MAX_TICKETS, MAX_RECORDS = 5, 10, 8, 24
UNLOCK, WRITE, RECOVER, ARCHIVE = "unlock", "write", "recover", "archive"


# ---------- 纯函数:窗口推算与单次核验(供实时执行与冻结复算共用) ----------

def compute_windows(keys, events, upto_t):
    """重放 upto_t(含)之前的轮换事件,给出每个密钥号的开锁/写入窗口。"""
    win = {}
    for kid, k in keys.items():
        start = 0 if k["initial"] else None
        win[kid] = {"unlock_from": start, "unlock_until": None,
                    "write_from": start, "write_until": None}
    for ev in sorted(events, key=lambda e: e["t"]):
        if ev["t"] > upto_t:
            continue
        if ev["kind"] == "plan":            # 交接期开始,新号可开锁
            win[ev["key"]]["unlock_from"] = ev["t"]
        elif ev["kind"] == "activate":      # 写入转移到新号
            win[ev["key"]]["write_from"] = ev["t"]
            for other, w in win.items():
                if (other != ev["key"] and keys[other]["volume_id"] == ev["volume"]
                        and w["write_from"] is not None and w["write_until"] is None):
                    w["write_until"] = ev["t"]
        elif ev["kind"] == "retire":        # 交接终点,旧号开锁失效
            win[ev["key"]]["unlock_until"] = ev["t"]
    return win


def evaluate(volumes, keys, tickets, win, t, op,
             volume_id, key_id, ticket_id, target_volume_id=None):
    """对单次操作做用途核验,返回结果、最小凭证集与拒绝依据。每个操作必须
    系到该卷该代实际生效的票(票绑定卷号+密钥号+用途)。"""
    reasons = []
    tk = tickets.get(ticket_id)
    key = keys.get(key_id)

    if volume_id not in volumes:
        reasons.append("UNKNOWN_VOLUME")
    if key is None:
        reasons.append("UNKNOWN_KEY")
    elif key["volume_id"] != volume_id:
        reasons.append("KEY_NOT_OF_VOLUME")

    if tk is None:
        reasons.append("UNKNOWN_TICKET")
    else:
        if tk["volume_id"] != volume_id:
            reasons.append("VOLUME_MISMATCH")        # 同名克隆亦属错卷,单独核算
        if tk["key_id"] != key_id:
            reasons.append("KEY_MISMATCH")
        if tk["expires_at"] is not None and t >= tk["expires_at"]:
            reasons.append("TICKET_EXPIRED")
        if tk["purpose"] == ARCHIVE and op != ARCHIVE:
            reasons.append("ARCHIVE_TICKET_ONLY")    # 归档票只准归档用途
        elif op == ARCHIVE and tk["purpose"] != ARCHIVE:
            reasons.append("PURPOSE_MISMATCH")
        elif op in (UNLOCK, WRITE) and tk["purpose"] != op:
            reasons.append("PURPOSE_MISMATCH")
        elif op == RECOVER:
            if tk["purpose"] != RECOVER:
                reasons.append("PURPOSE_MISMATCH")
            else:
                if tk["target_volume_id"] != target_volume_id:
                    reasons.append("TARGET_MISMATCH")
                if len(set(tk["signatures"])) < 2:
                    reasons.append("DUAL_SIGN_REQUIRED")  # 跨卷恢复需绑定两端的双签例外

    if op == RECOVER:
        if key is not None and key["non_exportable"]:
            reasons.append("NON_EXPORTABLE")         # 不可导出标记
        if target_volume_id not in volumes:
            reasons.append("UNKNOWN_TARGET_VOLUME")

    if key is not None and op in (UNLOCK, RECOVER):
        w = win.get(key_id)
        if w is None or w["unlock_from"] is None or t < w["unlock_from"]:
            reasons.append("KEY_NOT_UNLOCKABLE")
        elif w["unlock_until"] is not None and t >= w["unlock_until"]:
            reasons.append("OLD_KEY_RETIRED")        # 旧号已在交接终点失效
    if key is not None and op == WRITE:
        w = win.get(key_id)
        if w is None or w["write_from"] is None or t < w["write_from"]:
            reasons.append("WRITE_NOT_ACTIVE")
        elif w["write_until"] is not None and t >= w["write_until"]:
            reasons.append("WRITE_MOVED_TO_NEW_KEY")  # 写入已随新版激活转移

    creds = [f"ticket:{ticket_id}", f"key:{key_id}"]
    if op == RECOVER:
        creds.append(f"target:{target_volume_id}")
        sigs = list(dict.fromkeys(tk["signatures"])) if tk else []
        creds += [f"sig:{s}" for s in sigs[:2]]
        creds += ["sig:<missing>"] * max(0, 2 - len(sigs))
    return {"result": "OK" if not reasons else "REJECT",
            "reasons": reasons, "credentials": creds}


def evaluate_frozen(frozen, t, op, volume_id, key_id, ticket_id, target_volume_id=None):
    """在冻结输入上复算某一操作时点的核验结果。"""
    win = compute_windows(frozen["keys"], frozen["events"], t)
    return evaluate(frozen["volumes"], frozen["keys"], frozen["tickets"], win,
                    t, op, volume_id, key_id, ticket_id, target_volume_id)


# ---------- 演练台账 ----------

class Drill:
    def __init__(self):
        self.volumes, self.keys, self.tickets = {}, {}, {}
        self.events, self.records = [], []

    def add_volume(self, volume_id, name, clone_of=None):
        if len(self.volumes) >= MAX_VOLUMES:
            raise ValueError("卷数超限")
        self.volumes[volume_id] = {"name": name, "clone_of": clone_of}

    def add_key(self, key_id, volume_id, batch, non_exportable=False, initial=True):
        if len(self.keys) >= MAX_KEYS:
            raise ValueError("密钥号超限")
        self.keys[key_id] = {"volume_id": volume_id, "batch": batch,
                             "non_exportable": non_exportable, "initial": initial}

    def add_ticket(self, ticket_id, volume_id, key_id, purpose, batch,
                   expires_at=None, target_volume_id=None, signatures=()):
        if len(self.tickets) >= MAX_TICKETS:
            raise ValueError("票数超限")
        self.tickets[ticket_id] = {
            "volume_id": volume_id, "key_id": key_id, "purpose": purpose,
            "batch": batch, "expires_at": expires_at,
            "target_volume_id": target_volume_id, "signatures": list(signatures)}

    def plan_rotation(self, t, volume_id, new_key_id, batch):
        self.add_key(new_key_id, volume_id, batch, initial=False)
        self.events.append({"t": t, "kind": "plan", "volume": volume_id, "key": new_key_id})

    def activate(self, t, volume_id, key_id):
        self.events.append({"t": t, "kind": "activate", "volume": volume_id, "key": key_id})

    def retire(self, t, key_id):
        self.events.append({"t": t, "kind": "retire", "key": key_id})

    def execute(self, t, op, volume_id, key_id, ticket_id, target_volume_id=None):
        if len(self.records) >= MAX_RECORDS:
            raise ValueError("记录数超限")
        win = compute_windows(self.keys, self.events, t)
        r = evaluate(self.volumes, self.keys, self.tickets, win, t, op,
                     volume_id, key_id, ticket_id, target_volume_id)
        rec = {"seq": len(self.records), "t": t, "op": op, "volume": volume_id,
               "key": key_id, "ticket": ticket_id, "target": target_volume_id, **r}
        self.records.append(rec)
        return rec

    def audit(self, t, ops=(UNLOCK, WRITE)):
        """指定时点:列解锁/写入结果、最小凭证集与拒绝依据。"""
        return [r for r in self.records if r["t"] == t and r["op"] in ops]

    def freeze(self, t):
        """冻结 t 时点(含)之前的全部输入,供事后复算。"""
        return {"t": t,
                "volumes": copy.deepcopy(self.volumes),
                "keys": copy.deepcopy(self.keys),
                "tickets": copy.deepcopy(self.tickets),
                "events": [dict(e) for e in self.events if e["t"] <= t]}

    def verify(self, t):
        """用 t 时点冻结输入复算所有不晚于 t 的记录,比对结果并给出摘要。"""
        frozen = self.freeze(t)
        mismatches = []
        for rec in self.records:
            if rec["t"] > t:
                continue
            again = evaluate_frozen(frozen, rec["t"], rec["op"], rec["volume"],
                                    rec["key"], rec["ticket"], rec["target"])
            if again["result"] != rec["result"] or again["reasons"] != rec["reasons"]:
                mismatches.append(rec["seq"])
        digest = hashlib.sha256(
            json.dumps(frozen, sort_keys=True).encode()).hexdigest()[:16]
        return {"t": t,
                "checked": sum(1 for r in self.records if r["t"] <= t),
                "mismatches": mismatches, "digest": digest}


# ---------- 演示场景 ----------

def build_scenario():
    d = Drill()
    # 卷:V2 与 V1 同名(克隆),单独核算
    d.add_volume("V1", "ledger")
    d.add_volume("V2", "ledger", clone_of="V1")
    d.add_volume("V3", "archive-store")
    d.add_volume("V4", "field-kit")
    # 密钥号(符号化):K5 带不可导出标记
    d.add_key("K1", "V1", "B1")
    d.add_key("K3", "V2", "B1")
    d.add_key("K4", "V3", "B1")
    d.add_key("K5", "V4", "B1", non_exportable=True)
    # 封装票(8 张)
    d.add_ticket("T1", "V1", "K1", UNLOCK, "B1")
    d.add_ticket("T2", "V1", "K1", WRITE, "B1")
    d.add_ticket("T3", "V1", "K2", UNLOCK, "B2")
    d.add_ticket("T4", "V1", "K2", WRITE, "B2")
    d.add_ticket("T5", "V1", "K1", RECOVER, "B1", expires_at=9,
                 target_volume_id="V2", signatures=("alice",))   # 将过期且缺双签
    d.add_ticket("T6", "V4", "K5", RECOVER, "B1",
                 target_volume_id="V1", signatures=("alice", "bob"))
    d.add_ticket("T7", "V3", "K4", ARCHIVE, "B1")                # 归档票
    d.add_ticket("T8", "V2", "K3", UNLOCK, "B1")                 # 克隆卷自己的票

    # V1 对照组:六条记录
    d.execute(1, UNLOCK, "V1", "K1", "T1")          # 1 轮换前开锁
    d.execute(2, WRITE, "V1", "K1", "T2")           # 2 轮换前写入
    d.plan_rotation(3, "V1", "K2", "B2")            # 轮换拟定,交接期开始
    d.execute(4, UNLOCK, "V1", "K1", "T1")          # 3 交接期旧号开锁
    d.execute(4, UNLOCK, "V1", "K2", "T3")          # 4 交接期新号开锁
    d.execute(5, WRITE, "V1", "K1", "T2")           # 5 激活前仍写旧号
    d.activate(6, "V1", "K2")                       # 新版激活,写入转移
    d.execute(7, WRITE, "V1", "K1", "T2")           # 6 写入已转移,旧号写被拒

    d.execute(7, WRITE, "V1", "K2", "T4")           # 7 新号写入
    d.retire(8, "K1")                               # 交接终点,旧号先撤
    d.execute(9, UNLOCK, "V1", "K1", "T1")          # 8 旧号已失效
    d.execute(10, RECOVER, "V1", "K1", "T5", "V2")  # 9 过期恢复票 + 缺双签
    d.execute(11, RECOVER, "V4", "K5", "T6", "V1")  # 10 双签齐但源不可导出
    d.execute(12, UNLOCK, "V3", "K4", "T7")         # 11 归档票挪作开锁
    d.execute(13, ARCHIVE, "V3", "K4", "T7")        # 12 归档票归档用途
    d.execute(14, UNLOCK, "V2", "K3", "T1")         # 13 同名克隆错用 V1 的票
    d.execute(14, UNLOCK, "V2", "K3", "T8")         # 14 克隆卷用自己的票
    d.execute(15, ARCHIVE, "V1", "K2", "T4")        # 15 非归档票做归档
    return d


def show_records(d):
    print("seq  t   op       vol  key  ticket  result  拒绝依据")
    for r in d.records:
        print(f"{r['seq']:<4} {r['t']:<3} {r['op']:<8} {r['volume']:<4} "
              f"{r['key']:<4} {r['ticket']:<7} {r['result']:<7} "
              f"{','.join(r['reasons']) or '-'}")


def show_audit(d, t):
    print(f"\naudit(t={t}) 解锁/写入结果:")
    for r in d.audit(t):
        print(f"  seq{r['seq']} {r['op']} {r['volume']}/{r['key']} -> {r['result']}"
              f"  最小凭证集={r['credentials']}"
              f"  拒绝依据={r['reasons'] or '-'}")
    if not d.audit(t):
        print("  (该时点无解锁/写入记录)")


def main():
    d = build_scenario()
    show_records(d)

    for t in (4, 7, 9):
        show_audit(d, t)

    # verify:从冻结输入复算;同一时点重复冻结重读,摘要必须一致
    v15a, v15b, v7 = d.verify(15), d.verify(15), d.verify(7)
    print(f"\nverify(15): checked={v15a['checked']} mismatches={v15a['mismatches']} digest={v15a['digest']}")
    print(f"verify(15) 冻结重读: digest={v15b['digest']} (一致={v15a['digest'] == v15b['digest']})")
    print(f"verify(7) : checked={v7['checked']} mismatches={v7['mismatches']} digest={v7['digest']}")

    # 冻结重读对比:t=7 冻结的输入尚不含 t=8 的撤号事件
    frozen7 = d.freeze(7)
    again = evaluate_frozen(frozen7, 9, UNLOCK, "V1", "K1", "T1")
    live = d.records[7]
    print(f"\n冻结重读:t=7 冻结输入下复算 t=9 旧号开锁 -> {again['result']}"
          f"(当时旧号尚未撤);实时台账 t=9 -> {live['result']} {live['reasons']}")

    # 对照断言:V1 前六条记录为对照组
    assert [r["volume"] for r in d.records[:6]] == ["V1"] * 6, "对照组须为同一卷六条记录"
    assert [r["result"] for r in d.records[:6]] == ["OK"] * 5 + ["REJECT"]
    expect = ["OK", "OK", "OK", "OK", "OK", "REJECT", "OK", "REJECT",
              "REJECT", "REJECT", "REJECT", "OK", "REJECT", "OK", "REJECT"]
    assert [r["result"] for r in d.records] == expect
    assert d.records[5]["reasons"] == ["WRITE_MOVED_TO_NEW_KEY"]
    assert d.records[7]["reasons"] == ["OLD_KEY_RETIRED"]
    assert d.records[8]["reasons"] == ["TICKET_EXPIRED", "DUAL_SIGN_REQUIRED",
                                       "OLD_KEY_RETIRED"]
    assert d.records[9]["reasons"] == ["NON_EXPORTABLE"]
    assert d.records[10]["reasons"] == ["ARCHIVE_TICKET_ONLY"]
    assert "VOLUME_MISMATCH" in d.records[12]["reasons"]
    assert v15a["mismatches"] == [] and v7["mismatches"] == []
    assert v15a["digest"] == v15b["digest"] and v15a["digest"] != v7["digest"]
    assert len(d.volumes) <= MAX_VOLUMES and len(d.keys) <= MAX_KEYS
    assert len(d.tickets) <= MAX_TICKETS and len(d.records) <= MAX_RECORDS
    print("\n全部断言通过。")


if __name__ == "__main__":
    main()
