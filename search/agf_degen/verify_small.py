"""verify_small.py - independent re-check of the refutations found by sweep_small.py.

Every invariant of the hypothesis is recomputed with gc_brute.py (plain subset enumeration / MaxSAT, no lazy cuts,
no code shared with fast.py) plus degenerate.deg_invariants for the degree-sequence invariants; the conclusion's
class literal with networkx (verify_rev.cls).  The margin is evaluated with Fractions wherever the invariants are
rational; eigenvalue-based hypotheses are reported with their float margin, and |margin| < 1e-6 is flagged as a tie.

  python verify_small.py small_tree.json [small_cubic.json ...]  ->  small_verified.json
"""
import sys, json, re
import networkx as nx, numpy as np
import gc_brute as B, degenerate as D
from verify_rev import cls
from rev import parse_rev

import gc_brute_lazy as BL
def all_inv(G):
    """only the invariants a statement mentions are computed (same gc_brute code, see gc_brute_lazy)."""
    extra = D.deg_invariants([d for _, d in G.degree()])
    extra["algebraic_connectivity"] = sorted(np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray().astype(float)))[1]
    return BL.Lazy(G, extra)

OUT = "small_verified.json"
def main():
    out = []; ok = 0
    for path in sys.argv[1:]:
        for x in json.load(open(path, encoding="utf-8")):
            G = nx.from_graph6_bytes(x["witness_g6"].encode())
            lhs, r, rhs, lits = parse_rev(x["statement"])
            vals = all_inv(G); m = D.margin(vals, lhs, r, rhs)
            concl = all((not cls(G, t)) if neg else cls(G, t) for t, neg in lits)
            names = set(re.findall(r"[a-z_][a-z_0-9]+", x["statement"].split("⇒")[0]))
            good = m is not None and m >= 0 and not concl; ok += good
            out.append(dict(x, verified_independently=bool(good), brute_values={k: str(vals[k]) for k in sorted(names)},
                            hyp_margin=float(m), hypothesis_tight=bool(abs(m) < 1e-6),
                            edges=sorted([sorted(e) for e in G.edges()])))
            print("OK  " if good else "FAIL", x["id"], "n=%d" % len(G), x["witness_g6"], "margin=%.6g" % m, flush=True)
    print(f"verified {ok}/{len(out)}")
    json.dump(out, open(OUT, "w", encoding="utf-8"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    if sys.argv[1].startswith("--out="): OUT = sys.argv.pop(1)[6:]
    main()
