"""Sweep AutoGraphForge proposed conjectures against Neon's Partition 2 gallery."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx

from agf_sweep import eval_expr
from agf_sweep_neon import compute_neon_invariants


def gen_partition2_gallery(n_min: int = 12, n_max: int = 44) -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []

    # 1. Crown graphs K_{a,a} - M (rad=diam=3, mu*=a-1, nu=a)
    for a in (4, 6, 8, 10, 12):
        G = nx.complete_bipartite_graph(a, a)
        G.remove_edges_from((i, a + i) for i in range(a))
        gal.append((f"crown_{a}", G, {
            "min_maximal_matching_number": float(a - 1),
            "matching_number": float(a),
            "independence_number": float(a),
            "chromatic_number": 2.0,
        }))

    # 2. Balanced blow-ups C_6[t] (diam=3, mu*=2t) and C_8[t] (diam=4, mu*=3t)
    for k, name, mu_mult in ((6, "C6", 2), (8, "C8", 3)):
        for t in (2, 3, 4, 5):
            if k * t > n_max:
                continue
            G = nx.Graph()
            for r in range(k):
                r_next = (r + 1) % k
                G.add_edges_from((r * t + i, r_next * t + j) for i in range(t) for j in range(t))
            gal.append((f"{name}_blowup_{t}", G, {
                "min_maximal_matching_number": float(mu_mult * t),
                "matching_number": float((k // 2) * t),
                "independence_number": float((k // 2) * t),
                "chromatic_number": 2.0,
            }))

    # 3. Generalized Petersen GP(k, s)
    for k in (7, 9, 11, 13, 15, 17):
        for s in (2, 3):
            if 2 * s < k and k != 3 * s:
                G = nx.Graph()
                for i in range(k):
                    G.add_edge(i, (i + 1) % k)
                    G.add_edge(i, k + i)
                    G.add_edge(k + i, k + (i + s) % k)
                gal.append((f"GP_{k}_{s}", G, {}))

    # 4. Asymmetric K_4-free joins mK_2 join K_d^c (mu*=m)
    for m, d in ((2, 10), (3, 14), (4, 16), (6, 18), (8, 12)):
        G = nx.Graph()
        matching = [(d + 2 * i, d + 2 * i + 1) for i in range(m)]
        G.add_edges_from(matching)
        for h in range(d):
            for u, v in matching:
                G.add_edge(h, u)
                G.add_edge(h, v)
        gal.append((f"join_mK2_{m}_Kd_{d}", G, {
            "min_maximal_matching_number": float(m),
            "matching_number": float(m + min(d, 2 * m) // 2),
            "independence_number": float(max(d, m)),
            "chromatic_number": 3.0,
        }))

    # 5. Multi-leaf bipartite coronas K_{k,k} o K_s^c (mu*=k, nu=gamma=2k, alpha=2ks)
    for k in (2, 3, 4, 5, 6):
        for s in (1, 2, 3, 4):
            n = 2 * k * (s + 1)
            if n_min <= n <= n_max:
                G = nx.complete_bipartite_graph(k, k)
                nxt = 2 * k
                for v in range(2 * k):
                    for _ in range(s):
                        G.add_edge(v, nxt)
                        nxt += 1
                gal.append((f"bipartite_corona_{k}_{s}", G, {
                    "min_maximal_matching_number": float(k),
                    "matching_number": float(2 * k),
                    "domination_number": float(2 * k),
                    "independence_number": float(2 * k * s),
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

    gal_raw = gen_partition2_gallery()
    print(f"Computing invariants for {len(gal_raw)} Neon Partition-2 graphs...")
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

    Path("candidates/agf_p2_refuted.json").write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
