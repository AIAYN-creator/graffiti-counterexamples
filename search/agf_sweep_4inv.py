"""Sweep AutoGraphForge proposed conjectures with edge_cover, vertex_clique_cover, restrained_domination, burning."""

from __future__ import annotations

import json
import math
import re
import subprocess
from pathlib import Path

import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Glucose4

from agf_sweep import chromatic_number_sat, eval_expr
from agf_sweep_neon import compute_neon_invariants


def edge_cover_number(G: nx.Graph) -> int:
    """Exact edge cover number beta'(G) = n - nu(G) for graphs with delta >= 1."""
    if any(d == 0 for _, d in G.degree()):
        return G.number_of_nodes() + 1
    return G.number_of_nodes() - len(nx.max_weight_matching(G, maxcardinality=True))


def vertex_clique_cover_number(G: nx.Graph) -> int:
    """Exact theta(G) = chi(complement(G))."""
    return chromatic_number_sat(nx.complement(G))


def restrained_domination_number(G: nx.Graph) -> int:
    """Exact gamma_r(G) via SAT: dominating set S such that G[V\\S] has no isolated vertices."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n == 0:
        return 0
    idx = {u: i + 1 for i, u in enumerate(nodes)}
    clauses: list[list[int]] = []
    # Domination: u in S or some neighbor of u in S
    for u in nodes:
        clauses.append([idx[u]] + [idx[v] for v in G.neighbors(u)])
        # Restrained: if u not in S, at least one neighbor v of u is NOT in S
        nbs = list(G.neighbors(u))
        if not nbs:
            clauses.append([idx[u]])
        else:
            clauses.append([idx[u]] + [-idx[v] for v in nbs])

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


def gen_4inv_gallery() -> list[tuple[str, nx.Graph, dict[str, float]]]:
    gal: list[tuple[str, nx.Graph, dict[str, float]]] = []

    # 1. Complement of Mycielski M_4 (n=11) and M_5 (n=23)
    for k, th in ((4, 4.0), (5, 5.0)):
        G = nx.complement(nx.mycielski_graph(k))
        gal.append((f"comp_mycielski_{k}", G, {
            "independence_number": 2.0,
            "vertex_clique_cover_number": th,
            "min_maximal_matching_number": math.nan,
            "chromatic_number": math.nan,
        }))

    # 2. Line graphs L(K_m) = Kneser complement
    for m in (7, 8):
        G = nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_graph(m)))
        gal.append((f"line_K_{m}", G, {
            "independence_number": float(m // 2),
            "vertex_clique_cover_number": float(m - 2 if m % 2 == 1 else m - 1),
            "min_maximal_matching_number": math.nan,
            "chromatic_number": math.nan,
            "independent_domination_number": math.nan,
        }))

    # 3. Subdivisions of K_a (2-connected bipartite)
    for a in (5, 6, 7):
        G = nx.Graph()
        nxt = a
        for u in range(a):
            for v in range(u + 1, a):
                G.add_edges_from([(u, nxt), (nxt, v)])
                nxt += 1
        gal.append((f"subdiv_K_{a}", G, {
            "chromatic_number": 2.0,
            "matching_number": float(a),
            "edge_cover_number": float(G.number_of_nodes() - a),
            "vertex_clique_cover_number": float(G.number_of_nodes() - a),
            "min_maximal_matching_number": math.nan,
        }))

    # 4. Double stars DS(a, b)
    for a, b in ((5, 5), (8, 8), (12, 12)):
        G = nx.Graph([(0, 1)])
        nxt = 2
        for _ in range(a):
            G.add_edge(0, nxt); nxt += 1
        for _ in range(b):
            G.add_edge(1, nxt); nxt += 1
        gal.append((f"DS_{a}_{b}", G, {
            "chromatic_number": 2.0,
            "domination_number": 2.0,
            "total_domination_number": 2.0,
            "min_maximal_matching_number": 1.0,
            "restrained_domination_number": float(a + b),
        }))

    # 5. Unbalanced K_{a, b}
    for a, b in ((2, 14), (3, 18), (4, 20)):
        G = nx.complete_bipartite_graph(a, b)
        gal.append((f"K_{a}_{b}", G, {
            "chromatic_number": 2.0,
            "matching_number": float(a),
            "min_maximal_matching_number": float(a),
            "edge_cover_number": float(b),
            "vertex_clique_cover_number": float(b),
            "domination_number": 2.0,
            "independent_domination_number": float(a),
        }))

    # 6. Paths P_n for burning_number = ceil(sqrt(n))
    for n in (17, 26, 37):
        G = nx.path_graph(n)
        gal.append((f"P_{n}", G, {
            "chromatic_number": 2.0,
            "burning_number": float(math.ceil(math.sqrt(n))),
            "edge_cover_number": float((n + 1) // 2),
            "vertex_clique_cover_number": float((n + 1) // 2),
        }))

    # 7. Grids m x m (burning_number <= ceil((3m)^?) - skip exact burning on grids if uncertain, keep exact for P_n!)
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

    gal_raw = gen_4inv_gallery()
    print(f"Computing invariants for {len(gal_raw)} 4-inv killer graphs...")
    gallery = []
    for name, G, ov in gal_raw:
        info = compute_neon_invariants(G, ov)
        n = G.number_of_nodes()
        info["vals"]["edge_cover_number"] = ov["edge_cover_number"] if "edge_cover_number" in ov else float(edge_cover_number(G))
        info["vals"]["vertex_clique_cover_number"] = ov["vertex_clique_cover_number"] if "vertex_clique_cover_number" in ov else (float(vertex_clique_cover_number(G)) if n <= 20 else math.nan)
        info["vals"]["restrained_domination_number"] = ov["restrained_domination_number"] if "restrained_domination_number" in ov else (float(restrained_domination_number(G)) if n <= 24 else math.nan)
        info["vals"]["burning_number"] = ov.get("burning_number", math.nan)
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
    for r in clean:
        print(f"  [CLEAN {r['id']}] {r['statement']}")
        print(f"     -> {r['witness']} (n={r['n']}, m={r['m']}): LHS={r['lhs']} vs RHS={r['rhs']}")

    Path("candidates/agf_4inv_refuted.json").write_text(json.dumps(refuted, indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
