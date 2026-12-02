"""Sweep AutoGraphForge proposed conjectures against Neon's slater / forcing killer gallery."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx

from agf_sweep import eval_expr
from agf_sweep_neon import compute_neon_invariants


def slater_number(G: nx.Graph) -> int:
    degs = sorted((d for _, d in G.degree()), reverse=True)
    n, acc = len(degs), 0
    for k, d in enumerate(degs, 1):
        acc += d
        if k + acc >= n:
            return k
    return n


def gen_forcing_slater_killers() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []

    # 1. Slater pouch (planar, chordal, s=2)
    for p in (10, 14, 18):
        q = p - 6
        G = nx.path_graph(p)
        for j in range(q):
            G.add_edges_from([(4, p + j), (5, p + j)])
        gal.append((f"slater_pouch_{p}_{q}", G, {
            "slater": 2.0,
            "chromatic_number": 3.0,
        }))

    # 2. Triangular book B_t = K_2 join K_t^c (planar, 2-connected, chordal: Z+=2, Z=t, gamma_P=1)
    for t in (4, 6, 8, 12, 16):
        G = nx.Graph([(0, 1)])
        for i in range(2, t + 2):
            G.add_edges_from([(0, i), (1, i)])
        gal.append((f"triangular_book_{t}", G, {
            "slater": 1.0,
            "positive_semidefinite_zero_forcing_number": 2.0,
            "zero_forcing_number": float(t),
            "power_domination_number": 1.0,
            "two_forcing_number": float(max(1, t - 1)),
            "domination_number": 1.0,
            "independent_domination_number": 1.0,
            "chromatic_number": 3.0,
            "min_maximal_matching_number": 1.0,
            "matching_number": 2.0,
        }))

    # 3. Fork spider S_t^(2) (tree, diam=4, b=3, gamma_P=t, Z+=1, Z=t+1, Z_t=2t+1)
    for t in (4, 5, 6, 8, 10):
        G = nx.Graph()
        nxt = 1
        for _ in range(t):
            sup = nxt
            nxt += 1
            G.add_edge(0, sup)
            G.add_edges_from([(sup, nxt), (sup, nxt + 1)])
            nxt += 2
        gal.append((f"fork_spider_{t}", G, {
            "slater": float(slater_number(G)),
            "positive_semidefinite_zero_forcing_number": 1.0,
            "zero_forcing_number": float(t + 1),
            "total_zero_forcing_number": float(2 * t + 1),
            "power_domination_number": float(t),
            "burning_number": 3.0,
            "chromatic_number": 2.0,
            "domination_number": float(t),
            "independent_domination_number": float(t),
            "min_maximal_matching_number": float(t),
            "matching_number": float(t),
        }))

    # 4. Complete binary tree T_h (Z_2=1, Z+=1)
    for h in (3, 4):
        G = nx.balanced_tree(2, h)
        gal.append((f"complete_binary_tree_{h}", G, {
            "slater": float(slater_number(G)),
            "positive_semidefinite_zero_forcing_number": 1.0,
            "two_forcing_number": 1.0,
            "chromatic_number": 2.0,
        }))

    # 5. Ladders P_2 x P_m (gamma_P=1, Z_2=1)
    for m in (6, 10, 15, 20):
        G = nx.ladder_graph(m)
        gal.append((f"ladder_{m}", G, {
            "slater": float(slater_number(G)),
            "power_domination_number": 1.0,
            "two_forcing_number": 1.0,
            "chromatic_number": 2.0,
            "min_maximal_matching_number": math.nan if m > 10 else float((2 * m + 2) // 3),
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

    gal_raw = gen_forcing_slater_killers()
    print(f"Computing invariants for {len(gal_raw)} forcing/slater killer graphs...")
    gallery = []
    for name, G, ov in gal_raw:
        info = compute_neon_invariants(G, ov)
        for k in (
            "slater",
            "positive_semidefinite_zero_forcing_number",
            "zero_forcing_number",
            "total_zero_forcing_number",
            "power_domination_number",
            "two_forcing_number",
            "burning_number",
        ):
            info["vals"][k] = ov.get(k, math.nan)
        gallery.append((name, G, info))

    supported_vals = set(gallery[0][2]["vals"].keys())
    supported_props = set(gallery[0][2]["props"].keys())

    # Known external refutations (GreenKeewi/graph-counterexamples)
    external_skip = {"b(G) <= s(G) + 1", "gamma_P <= 3b - 5"}
    _ = external_skip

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
    for r in clean[:30]:
        print(f"  [CLEAN {r['id']}] {r['statement']}")
        print(f"     -> {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")

    Path("candidates/agf_forcing_refuted.json").write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
