"""Exact symmetry-broken SAT proof that every connected graph on n=10 vertices
with diameter D <= 3 and delta >= 2 satisfies e(G^{[3]}) <= 20 (UNSAT for >= 21).
"""
from __future__ import annotations

import itertools
from pysat.card import CardEnc
from pysat.solvers import Cadical153


def main() -> None:
    n = 10
    pairs = list(itertools.combinations(range(n), 2))
    e_var = {p: i + 1 for i, p in enumerate(pairs)}

    def var_e(u: int, v: int) -> int:
        return e_var[(u, v) if u < v else (v, u)]

    # If e(G^[3]) >= 21, sum d_3(v) >= 42 => some vertex 0 has d_3(0) >= 5.
    # Partition {1..9} into N_1(0) (size a >= 2), N_2(0) (size b >= 1), W = N_3(0) (size c >= 5).
    cases = [(a, b, 9 - a - b) for a in range(2, 9) for b in range(1, 9 - a + 1) if 9 - a - b >= 5]
    print("Partition cases:", cases, flush=True)

    for a, b, c in cases:
        N1 = list(range(1, 1 + a))
        N2 = list(range(1 + a, 1 + a + b))
        W = list(range(1 + a + b, 10))
        top = len(pairs)
        d2_var = {}
        for p in pairs:
            top += 1
            d2_var[p] = top

        clauses: list[list[int]] = []
        for v in N1:
            clauses.append([var_e(0, v)])
        for v in N2 + W:
            clauses.append([-var_e(0, v)])
        for u in N1:
            for w in W:
                clauses.append([-var_e(u, w)])
        for u in N2:
            clauses.append([var_e(x, u) for x in N1])
        for w in W:
            clauses.append([var_e(x, w) for x in N2])

        for u, v in pairs:
            d2 = d2_var[(u, v)]
            ev = var_e(u, v)
            cws = []
            for w in range(n):
                if w == u or w == v:
                    continue
                top += 1
                cw = top
                eu, ew = var_e(u, w), var_e(w, v)
                clauses.extend([[-cw, eu], [-cw, ew], [-eu, -ew, cw]])
                cws.append(cw)
            clauses.append([-ev, d2])
            for cw in cws:
                clauses.append([-cw, d2])
            clauses.append([-d2, ev] + cws)

        for u in range(n):
            cnf = CardEnc.atleast(lits=[var_e(u, v) for v in range(n) if v != u], bound=2, top_id=top)
            top = max(top, cnf.nv)
            clauses.extend(cnf.clauses)

        for u, v in pairs:
            d2 = d2_var[(u, v)]
            sws = []
            for w in range(n):
                if w == u or w == v:
                    continue
                top += 1
                sw = top
                eu = var_e(u, w)
                dw = d2_var[(min(w, v), max(w, v))]
                clauses.extend([[-sw, eu], [-sw, dw], [-eu, -dw, sw]])
                sws.append(sw)
            clauses.append([d2] + sws)

        cnf2 = CardEnc.atmost(lits=[d2_var[p] for p in pairs], bound=24, top_id=top)
        top = max(top, cnf2.nv)
        clauses.extend(cnf2.clauses)

        with Cadical153(bootstrap_with=clauses) as solver:
            res = solver.solve()
            print(f"Case ({a},{b},{c}): SAT={res}", flush=True)
            assert not res, "Unexpected counterexample!"


if __name__ == "__main__":
    main()
