"""Sweep AutoGraphForge surviving conjectures against a parametric graph gallery."""

from __future__ import annotations

import fractions
import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Glucose4

from graph_invariants import (
    annihilation_number,
    domination_number,
    havel_hakimi_residue,
    independence_number,
    matching_number,
    randic_index,
    spectral_invariants,
)
from txg2020_search import (
    flower_snark,
    generalized_petersen,
    independent_domination_number,
    min_maximal_matching_number,
    mobius_ladder,
)
from txg2023_search import harmonic_index


def is_claw_free(G: nx.Graph) -> bool:
    for u in G.nodes():
        nbs = list(G.neighbors(u))
        if len(nbs) < 3:
            continue
        sub = G.subgraph(nbs)
        # Claw iff complement of neighborhood has a triangle
        comp = nx.complement(sub)
        if any(len(c) >= 3 for c in nx.find_cliques(comp)):
            return False
    return True


def is_cograph(G: nx.Graph) -> bool:
    """True iff G is P_4-free."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n < 4:
        return True
    adj = {u: set(G.neighbors(u)) for u in nodes}
    for a in nodes:
        for b in adj[a]:
            if b <= a:
                continue
            for c in adj[b]:
                if c == a or c in adj[a]:
                    continue
                for d in adj[c]:
                    if d != a and d != b and d not in adj[a] and d not in adj[b]:
                        return False
    return True


def total_domination_number(G: nx.Graph) -> int:
    """Exact total domination number gamma_t(G) via SAT (every vertex has a neighbor in S)."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    if any(G.degree(u) == 0 for u in nodes):
        return n + 1
    idx = {u: i + 1 for i, u in enumerate(nodes)}
    clauses = [[idx[v] for v in G.neighbors(u)] for u in nodes]
    lo, hi, best = 1, n, n
    while lo <= hi:
        mid = (lo + hi) // 2
        with Glucose4(bootstrap_with=clauses) as solver:
            cnf = CardEnc.atmost(lits=list(range(1, n + 1)), bound=mid, top_id=n)
            for cl in cnf.clauses:
                solver.add_clause(cl)
            if solver.solve():
                best = mid
                hi = mid - 1
            else:
                lo = mid + 1
    return best


def chromatic_number_sat(G: nx.Graph) -> int:
    """Exact chromatic number chi(G) via SAT for small/medium graphs."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    if G.number_of_edges() == 0:
        return 1
    if nx.is_bipartite(G):
        return 2
    idx = {u: i for i, u in enumerate(nodes)}
    hi = max(nx.coloring.greedy_color(G, strategy="largest_first").values()) + 1
    lo = max((len(c) for c in nx.find_cliques(G)), default=1)
    best = hi
    while lo <= hi:
        k = (lo + hi) // 2
        # var(u, c) = u*k + c + 1
        clauses = []
        for u in range(n):
            clauses.append([u * k + c + 1 for c in range(k)])
            for c1 in range(k):
                for c2 in range(c1 + 1, k):
                    clauses.append([-(u * k + c1 + 1), -(u * k + c2 + 1)])
        for u, v in G.edges():
            iu, iv = idx[u], idx[v]
            for c in range(k):
                clauses.append([-(iu * k + c + 1), -(iv * k + c + 1)])
        with Glucose4(bootstrap_with=clauses) as solver:
            if solver.solve():
                best = k
                hi = k - 1
            else:
                lo = k + 1
    return best


def compute_all_fast(G: nx.Graph, overrides: dict[str, float] | None = None) -> dict:
    overrides = overrides or {}
    n = G.number_of_nodes()
    m = G.number_of_edges()
    degs = [d for _, d in G.degree()]
    conn = nx.is_connected(G)
    spec = spectral_invariants(G)
    planar, _ = nx.check_planarity(G)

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
        "K_4_free": max((len(c) for c in nx.find_cliques(G)), default=0) <= 3,
        "claw_free": is_claw_free(G),
        "chordal": nx.is_chordal(G) if conn else all(nx.is_chordal(G.subgraph(c)) for c in nx.connected_components(G)),
        "cograph": is_cograph(G),
    }

    clique_num = max((len(c) for c in nx.find_cliques(G)), default=0)
    A = nx.to_numpy_array(G, dtype=float) if n > 0 else np.zeros((0, 0))
    L = np.diag(A.sum(axis=1)) - A if n > 0 else np.zeros((0, 0))
    levals = np.linalg.eigvalsh(L) if n > 0 else np.array([0.0])
    ecc_vals = list(nx.eccentricity(G).values()) if conn and n > 0 else []
    vals = {
        "order": float(n),
        "size": float(m),
        "maximum_degree": float(max(degs, default=0)),
        "minimum_degree": float(min(degs, default=0)),
        "average_degree": float(2 * m / n) if n else 0.0,
        "clique_number": float(clique_num),
        "chromatic_number": overrides["chromatic_number"] if "chromatic_number" in overrides else float(chromatic_number_sat(G)),
        "matching_number": overrides["matching_number"] if "matching_number" in overrides else float(matching_number(G)),
        "min_maximal_matching_number": overrides["min_maximal_matching_number"] if "min_maximal_matching_number" in overrides else float(min_maximal_matching_number(G)),
        "independence_number": overrides["independence_number"] if "independence_number" in overrides else float(independence_number(G)),
        "domination_number": overrides["domination_number"] if "domination_number" in overrides else float(domination_number(G)),
        "total_domination_number": overrides["total_domination_number"] if "total_domination_number" in overrides else float(total_domination_number(G)),
        "independent_domination_number": overrides["independent_domination_number"] if "independent_domination_number" in overrides else float(independent_domination_number(G)),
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
    return {"props": props, "vals": vals}


def build_gallery() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    """Build gallery with optional exact analytic overrides for slow SAT invariants."""
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []
    for k in (5, 7, 9, 11, 13, 15, 17):
        gal.append((f"K_{k}", nx.complete_graph(k), {
            "min_maximal_matching_number": float(k // 2),
            "matching_number": float(k // 2),
            "independence_number": 1.0,
            "domination_number": 1.0,
            "independent_domination_number": 1.0,
        }))
    for a, b in ((4, 4), (6, 6), (8, 8), (10, 10), (16, 16), (23, 23), (3, 12), (4, 16)):
        gal.append((f"K_{a}_{b}", nx.complete_bipartite_graph(a, b), {
            "min_maximal_matching_number": float(min(a, b)),
            "matching_number": float(min(a, b)),
            "independence_number": float(max(a, b)),
            "domination_number": 2.0 if min(a, b) >= 2 else 1.0,
            "independent_domination_number": float(min(a, b)),
        }))
    # Friendship graphs F_m = mK_2 join K_1
    for m in (3, 4, 5, 6):
        G = nx.Graph()
        for i in range(m):
            u, v = 1 + 2 * i, 2 + 2 * i
            G.add_edge(0, u)
            G.add_edge(0, v)
            G.add_edge(u, v)
        gal.append((f"F_{m}", G, {}))
    # Parametric regular/cubic
    gal.append(("Petersen", nx.petersen_graph(), {}))
    gal.append(("GP(15,2)", generalized_petersen(15, 2), {}))
    gal.append(("J_5", flower_snark(5), {}))
    gal.append(("M_14", mobius_ladder(7), {}))
    gal.append(("Icosahedron", nx.icosahedral_graph(), {}))
    gal.append(("Dodecahedron", nx.dodecahedral_graph(), {}))
    # Lollipop and barbell
    gal.append(("Lollipop(6,6)", nx.lollipop_graph(6, 6), {}))
    gal.append(("Barbell(6,4)", nx.barbell_graph(6, 4), {}))
    # 4-regular K_4-free Cayley / circulant
    gal.append(("Circulant(13,[1,5])", nx.circulant_graph(13, [1, 5]), {}))
    gal.append(("Circulant(17,[1,4])", nx.circulant_graph(17, [1, 4]), {}))
    return gal


def eval_expr(expr: str, vals: dict[str, float]) -> float:
    s = expr.replace("·", "*")
    # Replace fraction literals like (11/18)
    for k, v in vals.items():
        s = re.sub(rf"\b{k}\b", repr(v), s)
    return float(eval(s, {"__builtins__": {}}, {}))


def main() -> None:
    agf_dir = Path(
        r"C:\Users\Usuario\.gemini\antigravity\brain\da3a8452-de3d-4b1f-bafb-e3171ff5b6b9\scratch\AutoGraphForge"
    )
    txt = subprocess.check_output(
        ["git", "-C", str(agf_dir), "show", "HEAD:results/survivors_by_touch_normalised.txt"],
        text=True,
        encoding="utf-8",
    )

    supported_vals = {
        "order", "size", "maximum_degree", "minimum_degree", "average_degree",
        "clique_number", "matching_number", "min_maximal_matching_number",
        "independence_number", "domination_number", "independent_domination_number",
        "annihilation_number", "residue", "harmonic_index", "randic_index",
        "algebraic_connectivity", "spectral_radius", "diameter", "radius", "average_distance",
    }
    supported_props = {
        "nontrivial", "connected", "regular", "cubic", "subcubic", "bipartite",
        "eulerian", "tree", "planar", "triangle_free", "K_4_free", "claw_free",
        "chordal", "cograph",
    }

    gallery = [(name, G, compute_all_fast(G, ov)) for name, G, ov in build_gallery()]

    refuted = []
    checked = 0
    for line in txt.splitlines():
        if "-- promising" not in line or "⇒" not in line:
            continue
        touch_m = re.match(r"^\[\s*(\d+)\]\s*(.+?)\s*--\s*(promising:\S+)", line)
        if not touch_m:
            continue
        touch = int(touch_m.group(1))
        body = touch_m.group(2)
        verdict = touch_m.group(3)
        hyp_str, concl_str = [x.strip() for x in body.split("⇒", 1)]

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
                    "touch": touch,
                    "verdict": verdict,
                    "statement": body,
                    "witness": gname,
                    "n": G.number_of_nodes(),
                    "m": G.number_of_edges(),
                    "lhs": round(lv, 6),
                    "rhs": round(rv, 6),
                    "gap": round(lv - rv, 6),
                })
                break

    print(f"Checked {checked} promising AutoGraphForge conjectures against {len(gallery)} gallery graphs.")
    print(f"REFUTED: {len(refuted)}")
    for r in refuted:
        print(f"  [{r['touch']}] {r['statement']}")
        print(f"     -> Witness: {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")


if __name__ == "__main__":
    main()
