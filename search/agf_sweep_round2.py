"""Sweep AutoGraphForge proposed conjectures against Neon's Round-2 P0/P1 gallery."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx

from agf_sweep import eval_expr
from agf_sweep_neon import compute_neon_invariants


def gen_round2_gallery() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []
    for n in (14, 20, 28, 36, 44):
        # 1. Asymmetric Double Brooms DB(a, L, b)
        for L in (4, max(5, n // 3)):
            rem = n - L
            if rem >= 4:
                b = 1
                a = rem - b
                G = nx.path_graph(L)
                nxt = L
                for _ in range(a):
                    G.add_edge(0, nxt); nxt += 1
                for _ in range(b):
                    G.add_edge(L - 1, nxt); nxt += 1
                gal.append((f"double_broom_{a}_{L}_{b}", G, {"chromatic_number": 2.0}))

        # 2. Planar Lollipops W_p --- P_q
        p = n // 2
        q = n - p
        if p >= 5 and q >= 2:
            G = nx.wheel_graph(p)
            prev = 1
            for idx in range(q):
                v = p + idx
                G.add_edge(prev, v)
                prev = v
            gal.append((f"planar_lollipop_{p}_{q}", G, {}))

        # 3. Fans F_n & Bipolar Maximal Planar K_2 join P_{n-2}
        F = nx.path_graph(range(1, n))
        F.add_edges_from((0, v) for v in range(1, n))
        gal.append((f"fan_{n}", F, {"domination_number": 1.0, "independent_domination_number": 1.0, "chromatic_number": 3.0}))

        B = nx.path_graph(range(2, n))
        B.add_edge(0, 1)
        B.add_edges_from((h, v) for h in (0, 1) for v in range(2, n))
        gal.append((f"bipolar_maxplanar_{n}", B, {"domination_number": 1.0, "independent_domination_number": 1.0, "chromatic_number": 4.0}))

    # 4. Ladders & Grids
    for m in (8, 14, 20):
        gal.append((f"ladder_{m}", nx.ladder_graph(m), {"chromatic_number": 2.0}))
    for a, b in ((3, 6), (4, 8), (5, 8)):
        gal.append((f"grid_{a}x{b}", nx.convert_node_labels_to_integers(nx.grid_2d_graph(a, b)), {"chromatic_number": 2.0}))

    # 5. Bridge-joined K_{a,a} --- K_{b,b}
    for a, b in ((4, 6), (5, 10), (6, 12)):
        G = nx.Graph()
        G.add_edges_from((i, a + j) for i in range(a) for j in range(a))
        off = 2 * a
        G.add_edges_from((off + i, off + b + j) for i in range(b) for j in range(b))
        G.add_edge(0, off)
        gal.append((f"bipartite_bridge_{a}_{b}", G, {
            "domination_number": 4.0,
            "chromatic_number": 2.0,
            "matching_number": float(a + b),
        }))

    # 6. K_{a,b} minus star K_{1,s}
    for a, b, s in ((4, 10, 9), (6, 14, 13), (8, 16, 15)):
        G = nx.complete_bipartite_graph(a, b)
        G.remove_edges_from((0, a + j) for j in range(s))
        gal.append((f"K_{a}_{b}_minus_star_{s}", G, {"chromatic_number": 2.0}))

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

    gal_raw = gen_round2_gallery()
    print(f"Computing invariants for {len(gal_raw)} Round-2 graphs...")
    gallery = [(name, G, compute_neon_invariants(G, ov)) for name, G, ov in gal_raw]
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
    for r in clean:
        print(f"  [CLEAN {r['id']}] {r['statement']}")
        print(f"     -> {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")

    Path("candidates/agf_round2_refuted.json").write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
