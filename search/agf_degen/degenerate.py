"""degenerate.py - closed-form evaluation of the 664 AutoGraphForge conjectures (arXiv:2609.03478) whose hypothesis
collapses to a one-parameter family (GraphCalc definitions):

    nontrivial ∧ cograph   ∧ tree      ->  stars  K_{1,n-1}, n >= 2   (P4-free trees)
    nontrivial ∧ claw_free ∧ tree      ->  paths  P_n,       n >= 2   (claw-free trees)
    nontrivial ∧ eulerian  ∧ subcubic  ->  cycles C_n,       n >= 3   (nx.is_eulerian needs connectivity; all degrees 2)
    nontrivial ∧ cograph   ∧ cubic     ->  K_4, K_{3,3} (connected); disjoint unions aK_4 + bK_{3,3} (disconnected)

Every invariant is a closed formula in n (validated against exact brute force for small n by --validate).
  python degenerate.py [--validate] [--nmax N] [--json out.json]
"""
import sys, re, json, math, argparse, collections
from fractions import Fraction as Fr

C = lambda a, b: -(-a // b)            # ceil(a/b)
cos, pi, sqrt = math.cos, math.pi, math.sqrt

def isqrt_ceil(n): r = math.isqrt(n); return r if r * r == n else r + 1

# ---------- degree-sequence invariants, exactly as GraphCalc's degree.py ----------
def deg_invariants(D):
    n, m = len(D), sum(D) // 2; d = sorted(D, reverse=True); a = sorted(D)
    slater = next(i for i in range(n + 1) if i + sum(d[:i]) >= n)
    subt = next((i for i in range(n + 1) if sum(d[:i]) >= n), None)
    ann = next(i for i in range(n, -1, -1) if sum(a[:i]) <= m)
    s = sorted(D, reverse=True)
    while s[0] > 0:
        k = s.pop(0); s = sorted([x - 1 for x in s[:k]] + s[k:], reverse=True)
    return {"slater": slater, "sub_total_domination_number": subt, "annihilation_number": ann, "residue": len(s)}

def star(n):
    assert n >= 2; m = n - 1
    v = dict(order=n, size=m, maximum_degree=m, minimum_degree=1, average_degree=Fr(2 * m, n),
        clique_number=2, chromatic_number=2, independence_number=m, vertex_cover_number=1, matching_number=1,
        edge_cover_number=m, min_maximal_matching_number=1, domination_number=1, total_domination_number=2,
        independent_domination_number=1, restrained_domination_number=n, roman_domination_number=2,
        double_roman_domination_number=3,
        two_rainbow_domination_number=m if n >= 3 else 2, three_rainbow_domination_number=m if n >= 4 else n,
        outer_connected_domination_number=m, zero_forcing_number=max(1, n - 2), two_forcing_number=max(1, n - 3),
        connected_zero_forcing_number=m if n >= 4 else 1, total_zero_forcing_number=m if n >= 3 else 2,
        positive_semidefinite_zero_forcing_number=1, power_domination_number=1, well_splitting_number=1,
        burning_number=2, vertex_clique_cover_number=m, radius=1, diameter=2 if n >= 3 else 1,
        triameter=0 if n == 2 else (4 if n == 3 else 6), average_shortest_path_length=Fr(2 * m, n),
        harmonic_index=Fr(2 * m, n), spectral_radius=sqrt(m), second_largest_adjacency_eigenvalue=0.0 if n >= 3 else -1.0,
        smallest_adjacency_eigenvalue=-sqrt(m), largest_laplacian_eigenvalue=float(n), zero_adjacency_eigenvalues_count=n - 2)
    v.update(slater=1, sub_total_domination_number=2, annihilation_number=m, residue=m); return v   # = deg_invariants(...) (validated n<=600)

def path(n):
    assert n >= 2
    v = dict(order=n, size=n - 1, maximum_degree=2 if n >= 3 else 1, minimum_degree=1, average_degree=Fr(2 * (n - 1), n),
        clique_number=2, chromatic_number=2, independence_number=C(n, 2), vertex_cover_number=n // 2, matching_number=n // 2,
        edge_cover_number=C(n, 2), min_maximal_matching_number=C(n - 1, 3), domination_number=C(n, 3),
        total_domination_number=n // 2 + C(n, 4) - n // 4, independent_domination_number=C(n, 3),
        restrained_domination_number=n - 2 * ((n - 1) // 3), roman_domination_number=C(2 * n, 3),
        double_roman_domination_number=n if n % 3 == 0 else n + 1,
        two_rainbow_domination_number=C(n + 1, 2), three_rainbow_domination_number=n,
        outer_connected_domination_number=n - 2 if n >= 4 else n - 1, zero_forcing_number=1, two_forcing_number=1,
        connected_zero_forcing_number=1, total_zero_forcing_number=2, positive_semidefinite_zero_forcing_number=1,
        power_domination_number=1, well_splitting_number=1, burning_number=isqrt_ceil(n), vertex_clique_cover_number=C(n, 2),
        radius=n // 2, diameter=n - 1, triameter=2 * (n - 1) if n >= 3 else 0, average_shortest_path_length=Fr(n + 1, 3),
        harmonic_index=Fr(4, 3) + Fr(n - 3, 2) if n >= 3 else Fr(1),
        spectral_radius=2 * cos(pi / (n + 1)), second_largest_adjacency_eigenvalue=2 * cos(2 * pi / (n + 1)),
        smallest_adjacency_eigenvalue=-2 * cos(pi / (n + 1)), largest_laplacian_eigenvalue=2 + 2 * cos(pi / n),
        zero_adjacency_eigenvalues_count=n % 2)
    v.update(slater=C(n, 3), sub_total_domination_number=2 if n == 2 else C(n, 2), annihilation_number=(n + 1) // 2,
             residue=n // 3 + 1); return v   # = deg_invariants(...) (validated n<=600)

def cycle(n):
    assert n >= 3
    v = dict(order=n, size=n, maximum_degree=2, minimum_degree=2, average_degree=Fr(2),
        clique_number=3 if n == 3 else 2, chromatic_number=2 if n % 2 == 0 else 3, independence_number=n // 2,
        vertex_cover_number=C(n, 2), matching_number=n // 2, edge_cover_number=C(n, 2), min_maximal_matching_number=C(n, 3),
        domination_number=C(n, 3), total_domination_number=n // 2 + C(n, 4) - n // 4, independent_domination_number=C(n, 3),
        restrained_domination_number=n - 2 * (n // 3), roman_domination_number=C(2 * n, 3),
        double_roman_domination_number=n + 1 if n % 6 in (1, 5) else n,
        two_rainbow_domination_number=n // 2 if n % 4 == 0 else (n // 2 + 1 if n % 2 == 0 else (n + 1) // 2),
        three_rainbow_domination_number=n, outer_connected_domination_number=n - 2, zero_forcing_number=2,
        two_forcing_number=1, connected_zero_forcing_number=2, total_zero_forcing_number=2,
        positive_semidefinite_zero_forcing_number=2, power_domination_number=1, well_splitting_number=2,
        burning_number=isqrt_ceil(n), vertex_clique_cover_number=1 if n == 3 else C(n, 2), radius=n // 2, diameter=n // 2,
        triameter=n, average_shortest_path_length=Fr(n * n // 4, n - 1) if n % 2 == 0 else Fr(n + 1, 4),
        harmonic_index=Fr(n, 2), spectral_radius=2.0, second_largest_adjacency_eigenvalue=2 * cos(2 * pi / n),
        smallest_adjacency_eigenvalue=-2.0 if n % 2 == 0 else -2 * cos(pi / n),
        largest_laplacian_eigenvalue=4.0 if n % 2 == 0 else 2 + 2 * cos(pi / n),
        zero_adjacency_eigenvalues_count=2 if n % 4 == 0 else 0)
    v.update(slater=C(n, 3), sub_total_domination_number=C(n, 2), annihilation_number=n // 2, residue=C(n, 3)); return v

FAMILIES = {   # block -> (family name, n range start, closed-form function)
    "cograph∧tree": ("K_{1,n-1}", 2, star), "claw_free∧tree": ("P_n", 2, path), "eulerian∧subcubic": ("C_n", 3, cycle)}
BLOCK_KEYS = {"cograph∧tree": ("cograph", "tree"), "claw_free∧tree": ("claw_free", "tree"),
              "eulerian∧subcubic": ("eulerian", "subcubic"), "cograph∧cubic": ("cograph", "cubic")}

# ---------- conjecture parsing ----------
REL = [(" ≤ ", "le"), (" ≥ ", "ge"), (" < ", "lt"), (" > ", "gt"), (" = ", "eq")]
def parse(stmt):
    hyp, concl = stmt.split("⇒"); concl = concl.strip()
    for sym, r in REL:
        if sym in concl:
            lhs, rhs = concl.split(sym, 1); break
    else: raise ValueError(stmt)
    py = lambda e: re.sub(r"(\d+)/(\d+)", r"Fr(\1,\2)", e.replace("·", "*"))
    return set(re.findall(r"\(([a-zA-Z_0-9]+)\)", hyp)), py(lhs), r, py(rhs)
EPS = 1e-9
def margin(v, lhs, r, rhs):
    """>= 0 iff the conjecture holds at v (for 'eq', minus the absolute deviation)."""
    L, R = eval(lhs, {"Fr": Fr}, v), eval(rhs, {"Fr": Fr}, v)
    if L is None or R is None: return None
    d = {"le": R - L, "ge": L - R, "lt": R - L, "gt": L - R, "eq": -abs(L - R)}[r]
    d = float(d)
    if r in ("lt", "gt"): return d if d > EPS else min(d, -EPS)    # strict
    return d if d > -EPS else d

def classify_family(conjs, fn, n0, nmax):
    out = []
    for c in conjs:
        _, lhs, r, rhs = parse(c["statement"])
        first = None; tail = []
        for n in range(n0, nmax + 1):
            m = margin(fn(n), lhs, r, rhs)
            if m is not None and m < -EPS: first = (n, m); break
            if n > nmax - 48: tail.append(m)
        if first: out.append((c, "refuted", first[0]))
        else:
            # trend of the margin over the last 48 values (4 periods of 12): growing / bounded
            slope = (sum(tail[-12:]) - sum(tail[:12])) / 36 / 12
            out.append((c, "true" if slope >= -1e-12 else "true_up_to_nmax_but_decreasing", slope))
    return out

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--validate", action="store_true"); ap.add_argument("--nmax", type=int, default=5000)
    ap.add_argument("--json", default="degenerate_result.json"); ap.add_argument("--conj", default="../agf_alive.json")
    a = ap.parse_args()
    if a.validate:
        T = json.load(open("brute_tab.json")); bad = 0
        fmap = {"star": star, "path": path, "cycle": cycle}
        for f, rows in T.items():
            for n, b in rows.items():
                cf = fmap[f](int(n))
                for k, bv in b.items():
                    if bv is None or abs(float(cf[k]) - bv) > 1e-7: bad += 1; print("MISMATCH", f, n, k, "closed", float(cf[k]), "brute", bv)
        print("validation mismatches:", bad); return
    D = json.load(open(a.conj, encoding="utf-8"))
    blocks = collections.defaultdict(list)
    for c in D:
        try: h = parse(c["statement"])[0]
        except ValueError: continue
        for b, (p, q) in BLOCK_KEYS.items():
            if h == {"nontrivial", p, q}: blocks[b].append(c)
    res = {}
    for b, conjs in blocks.items():
        if b in FAMILIES:
            fam, n0, fn = FAMILIES[b]; R = classify_family(conjs, fn, n0, a.nmax)
        else:
            K = {g: {k: (Fr(x) if isinstance(x, str) else x) for k, x in row.items()} for g, row in json.load(open("cubic_cographs_raw.json")).items()}      # exact invariant values of K4, K33 and unions (from brute force)
            R = []
            for c in conjs:
                _, lhs, r, rhs = parse(c["statement"]); bad = None; badu = None
                for name in ("K4", "K33"):
                    m = margin(K[name], lhs, r, rhs)
                    if m is not None and m < -EPS: bad = name; break
                if not bad:
                    for name, v in K.items():
                        if name in ("K4", "K33"): continue
                        try: m = margin(v, lhs, r, rhs)
                        except TypeError: m = None
                        if m is not None and m < -EPS: badu = name; break
                R.append((c, "refuted" if bad else ("true_connected_refuted_by_union" if badu else "true"), bad or badu))
        res[b] = R
        cnt = collections.Counter(x[1] for x in R)
        print(f"== {b}: {len(R)} conjectures -> {dict(cnt)}")
    json.dump({b: [{"id": c["id"], "statement": c["statement"], "verdict": v, "info": i} for c, v, i in R] for b, R in res.items()},
              open(a.json, "w", encoding="utf-8"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main()
