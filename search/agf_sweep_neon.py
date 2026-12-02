"""Sweep AutoGraphForge proposed conjectures against Neon's 9 spectral/asymmetric families."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx
import numpy as np

from agf_sweep import chromatic_number_sat, eval_expr, is_claw_free, is_cograph, total_domination_number
from graph_invariants import (
    annihilation_number,
    domination_number,
    havel_hakimi_residue,
    independence_number,
    matching_number,
    randic_index,
    spectral_invariants,
)
from txg2020_search import independent_domination_number, min_maximal_matching_number
from txg2023_search import harmonic_index


def gen_neon_gallery() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []
    for n in (15, 20, 24, 30, 36, 42, 48):
        # 1. Lollipops L(p, q)
        for p in (max(4, n // 4), n // 2):
            q = n - p
            if q >= 2:
                gal.append((f"lollipop_{p}_{q}", nx.lollipop_graph(p, q), {}))

        # 2. Double Lollipops DL(p, q, p)
        p = n // 3
        q = n - 2 * p
        if p >= 4 and q >= 2:
            G = nx.Graph()
            G.add_edges_from(nx.complete_graph(range(p)).edges())
            G.add_edges_from(nx.complete_graph(range(p + q, 2 * p + q)).edges())
            spine = [p - 1] + list(range(p, p + q)) + [p + q]
            nx.add_path(G, spine)
            gal.append((f"double_lollipop_{p}_{q}", G, {}))

        # 3. Brooms B(p, q)
        for p in (4, n // 2):
            q = n - p
            if q >= 4:
                G = nx.path_graph(p)
                G.add_edges_from((p - 1, p + i) for i in range(q))
                gal.append((f"broom_{p}_{q}", G, {}))

        # 4. Asymmetric Caterpillars
        L = max(4, n // 3)
        rem = n - (2 * L - 2)
        if rem >= 2:
            k1, k2 = rem - 1, 1
            G = nx.path_graph(L)
            nxt = L
            for _ in range(k1):
                G.add_edge(0, nxt); nxt += 1
            for v in range(1, L - 1):
                G.add_edge(v, nxt); nxt += 1
            for _ in range(k2):
                G.add_edge(L - 1, nxt); nxt += 1
            gal.append((f"asym_cat_{L}_{k1}_{k2}", G, {}))

        # 5. Split graphs K_a join K_b^c (analytic overrides for fast evaluation)
        for a in (2, 4, n // 3):
            b = n - a
            if b >= 2:
                G = nx.complete_graph(a)
                G.add_nodes_from(range(a, n))
                G.add_edges_from((u, v) for u in range(a) for v in range(a, n))
                gal.append((f"split_{a}_{b}", G, {
                    "domination_number": 1.0,
                    "total_domination_number": 2.0,
                    "independent_domination_number": 1.0,
                    "independence_number": float(b + (1 if a == 0 else 0)),
                    "chromatic_number": float(a + 1),
                    "matching_number": float(min(a + (b // 2 if a > b else 0), n // 2)),
                }))

        # 6. Circulants 4-regular C_n(+-1, +-s)
        s = max(2, int(round(math.sqrt(n))))
        if 2 * s < n:
            G = nx.circulant_graph(n, [1, s])
            gal.append((f"circulant_{n}_1_{s}", G, {}))

        # 7. Unbalanced bipartite K_{a, b}
        for a in (2, 3):
            b = n - a
            if b > a:
                gal.append((f"K_{a}_{b}", nx.complete_bipartite_graph(a, b), {
                    "min_maximal_matching_number": float(a),
                    "matching_number": float(a),
                    "independence_number": float(b),
                    "domination_number": 2.0,
                    "total_domination_number": 2.0,
                    "independent_domination_number": float(a),
                    "chromatic_number": 2.0,
                }))

    # 8. Path coronas P_L o K_1
    for L in (8, 12, 18, 24):
        G = nx.path_graph(L)
        G.add_edges_from((i, L + i) for i in range(L))
        gal.append((f"path_corona_{L}", G, {
            "domination_number": float(L),
            "total_domination_number": float(L),
            "chromatic_number": 2.0,
        }))

    # 9. Planar 5-regular K_4-free chains of icosahedra (n = 12t)
    for t in (2, 3, 4):
        G = nx.Graph()
        removed_right = []
        for idx in range(t):
            ico = nx.icosahedral_graph()
            off = 12 * idx
            G.add_edges_from((u + off, v + off) for u, v in ico.edges())
            if idx > 0:
                u1, v1 = removed_right[-1]
                u2, v2 = 0 + off, 1 + off
                G.remove_edge(u2, v2)
                G.add_edges_from([(u1, u2), (v1, v2)])
            if idx < t - 1:
                u_r, v_r = 10 + off, 11 + off
                G.remove_edge(u_r, v_r)
                removed_right.append((u_r, v_r))
        gal.append((f"planar_5reg_chain_{t}", G, {"chromatic_number": 4.0}))

    return gal


def compute_neon_invariants(G: nx.Graph, ov: dict[str, float]) -> dict:
    n = G.number_of_nodes()
    m = G.number_of_edges()
    degs = [d for _, d in G.degree()]
    conn = nx.is_connected(G)
    spec = spectral_invariants(G)
    planar, _ = nx.check_planarity(G)
    A = nx.to_numpy_array(G, dtype=float)
    L = np.diag(A.sum(axis=1)) - A
    levals = np.linalg.eigvalsh(L)
    ecc_vals = list(nx.eccentricity(G).values()) if conn else []
    clique_num = max((len(c) for c in nx.find_cliques(G)), default=0)

    props = {
        "nontrivial": n >= 2,
        "connected": conn,
        "regular": len(set(degs)) == 1,
        "cubic": set(degs) == {3},
        "subcubic": max(degs, default=0) <= 3,
        "bipartite": nx.is_bipartite(G),
        "eulerian": conn and all(d % 2 == 0 for d in degs),
        "tree": conn and m == n - 1,
        "planar": planar,
        "triangle_free": sum(nx.triangles(G).values()) == 0,
        "K_4_free": clique_num <= 3,
        "claw_free": is_claw_free(G),
        "chordal": nx.is_chordal(G) if conn else False,
        "cograph": is_cograph(G) if n <= 24 else False,
    }

    vals: dict[str, float] = {
        "order": float(n),
        "size": float(m),
        "maximum_degree": float(max(degs, default=0)),
        "minimum_degree": float(min(degs, default=0)),
        "average_degree": float(2 * m / n) if n else 0.0,
        "clique_number": float(clique_num),
        "annihilation_number": float(annihilation_number(G)),
        "residue": float(havel_hakimi_residue(G)),
        "harmonic_index": float(harmonic_index(G)),
        "randic_index": float(randic_index(G)),
        "algebraic_connectivity": spec["algebraic_connectivity"],
        "spectral_radius": spec["spectral_radius"],
        "largest_laplacian_eigenvalue": float(levals[-1]),
        "diameter": float(max(ecc_vals)) if ecc_vals else math.inf,
        "radius": float(min(ecc_vals)) if ecc_vals else math.inf,
        "average_eccentricity": float(sum(ecc_vals) / len(ecc_vals)) if ecc_vals else math.inf,
        "average_distance": float(nx.average_shortest_path_length(G)) if conn else math.inf,
        "wiener_index": float(nx.wiener_index(G)) if conn else math.inf,
    }
    # Fast/analytic or bounded-size SAT invariants
    vals["matching_number"] = ov["matching_number"] if "matching_number" in ov else float(matching_number(G))
    vals["domination_number"] = ov["domination_number"] if "domination_number" in ov else float(domination_number(G))
    vals["total_domination_number"] = ov["total_domination_number"] if "total_domination_number" in ov else float(total_domination_number(G))
    vals["independence_number"] = ov["independence_number"] if "independence_number" in ov else (float(independence_number(G)) if n <= 36 else math.nan)
    vals["independent_domination_number"] = ov["independent_domination_number"] if "independent_domination_number" in ov else (float(independent_domination_number(G)) if n <= 36 else math.nan)
    vals["chromatic_number"] = ov["chromatic_number"] if "chromatic_number" in ov else (float(chromatic_number_sat(G)) if n <= 30 else math.nan)
    vals["min_maximal_matching_number"] = ov["min_maximal_matching_number"] if "min_maximal_matching_number" in ov else (float(min_maximal_matching_number(G)) if m <= 80 else math.nan)
    return {"props": props, "vals": vals}


def main() -> None:
    agf_dir = Path(
        r"C:\Users\Usuario\.gemini\antigravity\brain\da3a8452-de3d-4b1f-bafb-e3171ff5b6b9\scratch\AutoGraphForge"
    )
    data = json.loads(subprocess.check_output(["git", "-C", str(agf_dir), "show", "HEAD:results/cegis_results.json"], text=True, encoding="utf-8"))
    entries = data.get("conjectures", [])

    # Load refuted/audit texts for novelty check
    refuted_txt = ""
    for fn in ("results/cegis_refuted.json", "results/conjecturing_refuted.json", "results/audit_top.json"):
        refuted_txt += subprocess.check_output(["git", "-C", str(agf_dir), "show", f"HEAD:{fn}"], text=True, encoding="utf-8")

    gal_raw = gen_neon_gallery()
    print(f"Computing invariants for {len(gal_raw)} Neon gallery graphs...")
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
    print(f"Checked {checked} unique conjectures -> Total refuted: {len(refuted)} | CLEAN (not in refuted/audit logs): {len(clean)}")
    for r in clean:
        print(f"  [CLEAN {r['id']}] {r['statement']}")
        print(f"     -> {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")

    out = Path("candidates") / "agf_neon_refuted.json"
    out.write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
