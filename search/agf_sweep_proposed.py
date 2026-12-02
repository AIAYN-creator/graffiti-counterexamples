"""Sweep all status=='proposed' AutoGraphForge conjectures in cegis_results.json against a parametric gallery."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx

from agf_sweep import compute_all_fast, eval_expr
from txg2020_search import flower_snark, generalized_petersen, mobius_ladder


def build_expanded_gallery() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []
    for k in (5, 7, 9, 11, 13, 15, 17, 19):
        gal.append((f"K_{k}", nx.complete_graph(k), {
            "min_maximal_matching_number": float(k // 2),
            "matching_number": float(k // 2),
            "independence_number": 1.0,
            "domination_number": 1.0,
            "total_domination_number": 2.0,
            "independent_domination_number": 1.0,
            "chromatic_number": float(k),
        }))
    for a, b in ((4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (16, 16), (3, 12), (4, 16), (2, 14)):
        gal.append((f"K_{a}_{b}", nx.complete_bipartite_graph(a, b), {
            "min_maximal_matching_number": float(min(a, b)),
            "matching_number": float(min(a, b)),
            "independence_number": float(max(a, b)),
            "domination_number": 2.0 if min(a, b) >= 2 else 1.0,
            "total_domination_number": 2.0,
            "independent_domination_number": float(min(a, b)),
            "chromatic_number": 2.0,
        }))
    # Asymmetric joins mK_2 join K_d^c (Neon)
    for m, d in ((4, 1), (6, 1), (5, 2), (8, 2)):
        G = nx.Graph()
        edges = [(d + 2 * i, d + 2 * i + 1) for i in range(m)]
        G.add_edges_from(edges)
        for h in range(d):
            for u, v in edges:
                G.add_edge(h, u)
                G.add_edge(h, v)
        gal.append((f"Join({m}K2,K{d}c)", G, {
            "min_maximal_matching_number": float(m),
            "matching_number": float(m),
        }))
    # Split graphs K_a join K_b^c
    for a, b in ((3, 8), (4, 10), (5, 12)):
        G = nx.complete_graph(a)
        for v in range(a, a + b):
            for u in range(a):
                G.add_edge(u, v)
        gal.append((f"Split(K{a},K{b}c)", G, {}))
    # Parametric regular/cubic & classical
    gal.append(("Petersen", nx.petersen_graph(), {}))
    gal.append(("GP(15,2)", generalized_petersen(15, 2), {}))
    gal.append(("J_5", flower_snark(5), {}))
    gal.append(("M_14", mobius_ladder(7), {}))
    gal.append(("Icosahedron", nx.icosahedral_graph(), {}))
    gal.append(("Dodecahedron", nx.dodecahedral_graph(), {}))
    gal.append(("Lollipop(6,8)", nx.lollipop_graph(6, 8), {}))
    gal.append(("Barbell(6,6)", nx.barbell_graph(6, 6), {}))
    gal.append(("Tadpole(5,12)", nx.tadpole_graph(5, 12), {}))
    gal.append(("Broom(12,6)", nx.star_graph(6), {}))
    # Broom: path P_10 + star of 8 leaves at one end
    B = nx.path_graph(10)
    for i in range(10, 18):
        B.add_edge(9, i)
    gal.append(("Broom(P10,8)", B, {}))
    return gal


def main() -> None:
    agf_dir = Path(
        r"C:\Users\Usuario\.gemini\antigravity\brain\da3a8452-de3d-4b1f-bafb-e3171ff5b6b9\scratch\AutoGraphForge"
    )
    raw = subprocess.check_output(
        ["git", "-C", str(agf_dir), "show", "HEAD:results/cegis_results.json"],
        text=True,
        encoding="utf-8",
    )
    data = json.loads(raw)
    # Also load cegis_refuted + conjecturing_refuted statements to exclude anything already flagged
    already_refuted: set[str] = set()
    for rname in ("results/cegis_refuted.json", "results/conjecturing_refuted.json"):
        rraw = subprocess.check_output(
            ["git", "-C", str(agf_dir), "show", f"HEAD:{rname}"],
            text=True,
            encoding="utf-8",
        )
        try:
            rdata = json.loads(rraw)
            items = rdata if isinstance(rdata, list) else rdata.get("results", rdata.get("refuted", []))
            for it in items:
                if isinstance(it, dict) and "statement" in it:
                    already_refuted.add(it["statement"])
        except Exception:
            pass

    entries = data if isinstance(data, list) else data.get("conjectures", data.get("results", []))
    proposed = [e for e in entries if isinstance(e, dict) and e.get("status") == "proposed"]
    print(f"Total entries in cegis_results.json: {len(entries)}, status=='proposed': {len(proposed)}")

    supported_vals = {
        "order", "size", "maximum_degree", "minimum_degree", "average_degree",
        "clique_number", "chromatic_number", "matching_number", "min_maximal_matching_number",
        "independence_number", "domination_number", "total_domination_number",
        "independent_domination_number", "annihilation_number", "residue",
        "harmonic_index", "randic_index", "algebraic_connectivity", "spectral_radius",
        "largest_laplacian_eigenvalue", "diameter", "radius", "average_eccentricity",
        "average_distance", "wiener_index",
    }
    supported_props = {
        "nontrivial", "connected", "regular", "cubic", "subcubic", "bipartite",
        "eulerian", "tree", "planar", "triangle_free", "K_4_free", "claw_free",
        "chordal", "cograph",
    }

    gallery = [(name, G, compute_all_fast(G, ov)) for name, G, ov in build_expanded_gallery()]

    refuted = []
    seen_stmts: set[str] = set()
    checked = 0
    for e in proposed:
        stmt = e.get("statement", "")
        if not stmt or stmt in seen_stmts or stmt in already_refuted or "⇒" not in stmt:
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

        seen_stmts.add(stmt)
        checked += 1
        for gname, G, info in gallery:
            if not all(info["props"][h] for h in hyps):
                continue
            try:
                lv = eval_expr(lhs, info["vals"])
                rv = eval_expr(rhs, info["vals"])
            except Exception:
                continue
            if math.isinf(lv) or math.isinf(rv):
                continue
            violated = (lv > rv + 1e-7) if op == "<=" else (abs(lv - rv) > 1e-7)
            if violated:
                refuted.append({
                    "id": e.get("id"),
                    "score": e.get("score"),
                    "statement": stmt,
                    "witness": gname,
                    "n": G.number_of_nodes(),
                    "m": G.number_of_edges(),
                    "lhs": round(lv, 6),
                    "rhs": round(rv, 6),
                    "gap": round(lv - rv, 6),
                })
                break

    print(f"Checked {checked} unique proposed conjectures -> REFUTED: {len(refuted)}")
    for r in refuted:
        print(f"  [{r['id']}] {r['statement']}")
        print(f"     -> {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")

    out = Path("candidates") / "agf_proposed_refuted.json"
    out.write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"Saved to {out}")


if __name__ == "__main__":
    main()
