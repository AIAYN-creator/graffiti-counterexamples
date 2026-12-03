"""Sweep AutoGraphForge proposed conjectures against Neon's Roman/double-Roman/outer-connected killers."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx

from agf_sweep import eval_expr
from agf_sweep_neon import compute_neon_invariants


def gen_roman_outer_killers() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []
    # 1. K_p o K_1
    for p in (4, 6, 8, 12):
        G = nx.complete_graph(p)
        G.add_edges_from((i, p + i) for i in range(p))
        gal.append((f"clique_corona_{p}_1", G, {
            "domination_number": float(p),
            "outer_connected_domination_number": float(p),
            "roman_domination_number": float(p + 1),
            "double_roman_domination_number": float(2 * p + 1),
            "chromatic_number": float(p),
            "min_maximal_matching_number": float((p + 1) // 2) if p > 8 else math.nan,
        }))

    # 2. K_{p,p} o K_1
    for p in (3, 4, 5, 6):
        G = nx.complete_bipartite_graph(p, p)
        G.add_edges_from((i, 2 * p + i) for i in range(2 * p))
        gal.append((f"bip_corona_{p}_1", G, {
            "domination_number": float(2 * p),
            "roman_domination_number": float(2 * p + 2),
            "double_roman_domination_number": float(4 * p + 2),
            "chromatic_number": 2.0,
            "min_maximal_matching_number": float(p),
        }))

    # 3. K_p o K_s^c
    for p in (2, 3, 4):
        for s in (3, 5, 7):
            G = nx.complete_graph(p)
            nxt = p
            for v in range(p):
                for _ in range(s):
                    G.add_edge(v, nxt)
                    nxt += 1
            gal.append((f"clique_multicorona_{p}_{s}", G, {
                "domination_number": float(p),
                "roman_domination_number": float(2 * p),
                "double_roman_domination_number": float(3 * p),
                "outer_connected_domination_number": float(p * s),
                "chromatic_number": float(p),
                "min_maximal_matching_number": float((p + 1) // 2) if p * s > 10 else math.nan,
            }))

    # 4. Friendship F_m
    for m in (4, 6, 8, 12):
        G = nx.Graph()
        for i in range(m):
            u, v = 1 + 2 * i, 2 + 2 * i
            G.add_edges_from([(0, u), (0, v), (u, v)])
        gal.append((f"friendship_{m}", G, {
            "domination_number": 1.0,
            "roman_domination_number": 2.0,
            "double_roman_domination_number": 3.0,
            "outer_connected_domination_number": float(m),
            "chromatic_number": 3.0,
            "min_maximal_matching_number": float(m),
        }))

    # 5. Chain of t copies of K_{2,3}
    for t in (2, 3, 4, 5):
        G = nx.Graph()
        for blk in range(t):
            off = 5 * blk
            for a in (off, off + 1):
                for b in (off + 2, off + 3, off + 4):
                    G.add_edge(a, b)
            if blk > 0:
                G.add_edge(5 * (blk - 1) + 1, off + 2)
        gal.append((f"K23_chain_{t}", G, {
            "domination_number": {2: 3.0, 3: 5.0, 4: 6.0, 5: 8.0}[t],
            "outer_connected_domination_number": float(2 * t),
            "roman_domination_number": float(3 * t),
            "double_roman_domination_number": float(4 * t),
            "chromatic_number": 2.0,
        }))

    return gal


def main() -> None:
    agf_dir = Path(
        r"C:\Users\Usuario\.gemini\antigravity\brain\da3a8452-de3d-4b1f-bafb-e3171ff5b6b9\scratch\AutoGraphForge"
    )
    data = json.loads(
        subprocess.check_output(["git", "-C", str(agf_dir), "show", "HEAD:results/cegis_results.json"], text=True, encoding="utf-8")
    )
    entries = data.get("conjectures", [])
    refuted_txt = ""
    for fn in ("results/cegis_refuted.json", "results/conjecturing_refuted.json", "results/audit_top.json"):
        refuted_txt += subprocess.check_output(["git", "-C", str(agf_dir), "show", f"HEAD:{fn}"], text=True, encoding="utf-8")

    gal_raw = gen_roman_outer_killers()
    print(f"Computing invariants for {len(gal_raw)} Roman/outer killer graphs...")
    gallery = []
    for name, G, ov in gal_raw:
        info = compute_neon_invariants(G, ov)
        for k in ("roman_domination_number", "double_roman_domination_number", "outer_connected_domination_number"):
            info["vals"][k] = ov.get(k, math.nan)
        gallery.append((name, G, info))

    supported_vals = set(gallery[0][2]["vals"].keys())
    supported_props = set(gallery[0][2]["props"].keys())

    refuted = []
    seen: set[str] = set()
    checked = 0
    for e in entries:
        stmt = e.get("statement", "")
        if not stmt or stmt in seen or "⇒" not in stmt:
            continue
        hyp_str, concl_str = [x.strip() for x in stmt.split("⇒", 1)]
        hyps = set(re.findall(r"[A-Za-z0-9_]+", hyp_str))
        if not hyps.issubset(supported_props):
            continue
        if "≤" in concl_str:
            lhs, rhs = [x.strip() for x in concl_str.split("≤", 1)]
            op = "<="
        elif "=" in concl_str:
            lhs, rhs = [x.strip() for x in concl_str.split("=", 1)]
            op = "=="
        else:
            continue
        toks = set(re.findall(r"[a-z][a-z0-9_]+", concl_str))
        if not toks.issubset(supported_vals):
            continue

        seen.add(stmt)
        checked += 1
        for gname, G, info in gallery:
            if not all(info["props"][h] for h in hyps):
                continue
            try:
                lv = eval_expr(lhs, info["vals"])
                rv = eval_expr(rhs, info["vals"])
            except Exception:
                continue
            if math.isnan(lv) or math.isnan(rv) or math.isinf(lv) or math.isinf(rv):
                continue
            violated = (lv > rv + 1e-7) if op == "<=" else (abs(lv - rv) > 1e-7)
            if violated:
                cid = e.get("id", "")
                in_logs = (cid in refuted_txt) or (stmt in refuted_txt)
                refuted.append({
                    "id": cid,
                    "in_agf_refuted_or_audit": in_logs,
                    "statement": stmt,
                    "witness": gname,
                    "n": G.number_of_nodes(),
                    "m": G.number_of_edges(),
                    "lhs": round(lv, 6),
                    "rhs": round(rv, 6),
                })
                break

    clean = [r for r in refuted if not r["in_agf_refuted_or_audit"]]
    print(f"Checked {checked} conjectures -> Total refuted: {len(refuted)} | CLEAN: {len(clean)}")
    for r in clean[:25]:
        print(f"  [CLEAN {r['id']}] {r['statement']}")
        print(f"     -> {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")

    Path("candidates/agf_roman_refuted.json").write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
