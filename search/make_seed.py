"""make_seed.py - structured near-UNSAT seed for yblock_anneal --init FILE (mixed class F, r = 4, k = 20..26)."""
import argparse, json, math, random, itertools
import numpy as np

NEW_CUBIC = [(-6,-2,14),(-9,-4,-7),(-5,-12,10),(1,9,13),(8,5,-14),(15,-10,-8),(15,-14,-5),(-15,-12,-10),(11,2,12),
             (4,13,-1),(-13,-11,2),(-15,12,-6),(-2,-3,6),(7,-3,-11),(8,14,11),(-8,10,5),(9,-1,-7),(-9,1,4),(3,6,-13),(3,7,-4)]
AFRASYAB = [(1,9,-11),(-4,-10,-13),(1,-9,-14),(2,6,14),(-5,-6,15),(2,-3,15),(3,5,-9),(-6,-12,-15),(-1,5,-11),(4,-7,-15),
            (-2,8,-12),(3,9,11),(-4,-8,10),(7,-8,13),(4,7,-13),(-2,-7,14),(-3,11,-14),(8,10,12),(-10,12,13),(-1,-5,6)]


def base_formula(name):
    return [list(c) for c in (NEW_CUBIC if name == "new" else AFRASYAB)]


def packings(B, c):
    return [S for S in itertools.combinations(range(len(B)), c)
            if len({l for i in S for l in B[i]}) == 3 * c]


NV = 15
XS = np.arange(1 << NV, dtype=np.int64)


def lsat(l, X, off):
    b = ((X >> (abs(l) - 1 - off)) & 1).astype(bool)
    return b if l > 0 else ~b


class Model:
    def __init__(self, B, kept, k, zA, rng):
        self.k, self.z, self.rng = k, k - 15, rng
        self.Z = np.arange(1 << self.z, dtype=np.int64)
        self.kept = [B[i] for i in kept]
        self.weak = [list(B[i]) for i in range(len(B)) if i not in kept]
        covered = {l for c in self.kept for l in c}
        unc = [l for l in range(-15, 16) if l and l not in covered]
        zl = [s * v for v in range(16, k + 1) for s in (1, -1)]
        rng.shuffle(zl)
        A, Bt = zl[:zA], zl[zA:]
        self.s3 = list(A)
        pool = unc + list(A) + [l for l in Bt for _ in range(3)]
        rng.shuffle(pool)
        nw = len(self.weak)
        assert (len(pool) - nw) % 4 == 0 and len(self.s3) % 3 == 0, "slot arithmetic"
        self.pads, self.s4 = pool[:nw], pool[nw:]
        okk = np.ones(1 << NV, bool)
        for c in self.kept:
            s = np.zeros(1 << NV, bool)
            for l in c:
                s |= lsat(l, XS, 0)
            okk &= s
        self.okk = okk
        self.gcache = {}
        self.zlit = {l: lsat(l, self.Z, 15) for l in zl}

    def clauses4(self):
        return [self.weak[t] + [self.pads[t]] for t in range(len(self.weak))] + \
               [self.s4[i:i + 4] for i in range(0, len(self.s4), 4)]

    def valid(self):
        for c in self.clauses4() + [self.s3[i:i + 3] for i in range(0, len(self.s3), 3)]:
            if len({abs(l) for l in c}) < len(c):
                return False
        return True

    def g(self, xparts):
        key = tuple(tuple(sorted(x)) for x in xparts)
        if key in self.gcache:
            return self.gcache[key]
        V = np.zeros(1 << NV, np.int64)
        for t, X in enumerate(xparts):
            s = np.zeros(1 << NV, bool)
            for l in X:
                s |= lsat(l, XS, 0)
            V |= (~s).astype(np.int64) << t
        h = np.bincount(V[self.okk], minlength=1 << len(xparts)).astype(np.int64)
        idx = np.arange(1 << len(xparts))
        for t in range(len(xparts)):
            m = (idx >> t) & 1 == 1
            h[m] += h[idx[m] ^ (1 << t)]
        if len(self.gcache) > 64:
            self.gcache.clear()
        self.gcache[key] = h
        return h

    def count(self):
        ok = np.ones(1 << self.z, bool)
        xparts = []
        P = np.zeros(1 << self.z, np.int64)
        for c in self.clauses4():
            X = [l for l in c if abs(l) <= 15]
            Zp = [l for l in c if abs(l) > 15]
            zs = np.zeros(1 << self.z, bool)
            for l in Zp:
                zs |= self.zlit[l]
            if X:
                P |= zs.astype(np.int64) << len(xparts)
                xparts.append(X)
            else:
                ok &= zs
        for i in range(0, len(self.s3), 3):
            zs = np.zeros(1 << self.z, bool)
            for l in self.s3[i:i + 3]:
                zs |= self.zlit[l]
            ok &= zs
        return int(self.g(xparts)[P[ok]].sum())

    def F(self):
        return [list(c) for c in self.kept] + [self.s3[i:i + 3] for i in range(0, len(self.s3), 3)] + self.clauses4()


def anneal(m, iters):
    rng = m.rng
    for _ in range(50000):
        if m.valid():
            break
        arr = m.s4 if (rng.random() < 0.7 or not m.s3) else m.s3
        if rng.random() < 0.5 and arr is m.s4:
            i, j = rng.randrange(len(m.pads)), rng.randrange(len(m.s4))
            m.pads[i], m.s4[j] = m.s4[j], m.pads[i]
        else:
            i, j = rng.randrange(len(arr)), rng.randrange(len(arr))
            arr[i], arr[j] = arr[j], arr[i]
    if not m.valid():
        return None
    cur = m.count()
    best = (cur, m.pads[:], m.s4[:], m.s3[:])
    T0, T1 = 1.0, 0.01
    nw = len(m.pads)
    for it in range(iters):
        T = T0 * (T1 / T0) ** (it / max(1, iters - 1))
        if m.s3 and rng.random() < 0.15:
            A = Bq = m.s3
            i, j = rng.randrange(len(A)), rng.randrange(len(A))
        else:
            n4 = nw + len(m.s4)
            i, j = rng.randrange(n4), rng.randrange(n4)
            A = m.pads if i < nw else m.s4
            Bq = m.pads if j < nw else m.s4
            i = i if i < nw else i - nw
            j = j if j < nw else j - nw
        if A[i] == Bq[j]:
            continue
        A[i], Bq[j] = Bq[j], A[i]
        if not m.valid():
            A[i], Bq[j] = Bq[j], A[i]
            continue
        new = m.count()
        if new <= cur or rng.random() < math.exp((math.log2(1 + cur) - math.log2(1 + new)) / T):
            cur = new
            if cur < best[0]:
                best = (cur, m.pads[:], m.s4[:], m.s3[:])
        else:
            A[i], Bq[j] = Bq[j], A[i]
    m.pads, m.s4, m.s3 = best[1][:], best[2][:], best[3][:]
    return best[0]


def brute(F, k):
    X = np.arange(1 << k, dtype=np.int64)
    ok = np.ones(1 << k, bool)
    for c in F:
        s = np.zeros(1 << k, bool)
        for l in c:
            s |= lsat(l, X, 0)
        ok &= s
    return int(ok.sum())


def check_types(F, k):
    from collections import Counter
    n3 = Counter(l for c in F if len(c) == 3 for l in c)
    n4 = Counter(l for c in F if len(c) == 4 for l in c)
    a = 0
    for v in range(1, k + 1):
        for l in (v, -v):
            t = (n3[l], n4[l])
            assert t in ((1, 1), (0, 3)), (l, t)
            a += t == (1, 1)
    assert a % 9 == 0 and a % 2 == k % 2 and all(len({abs(l) for l in c}) == len(c) for c in F)
    return a


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--base", default="afrasyab")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--iters", type=int, default=20000)
    ap.add_argument("--restarts", type=int, default=10)
    ap.add_argument("--c", type=int, default=9)
    ap.add_argument("--zA", type=int, default=-1)
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    k, c = a.k, a.c
    z = k - 15
    rng = random.Random(a.seed)
    opts = [zA for zA in range(0, 2 * z + 1) if (3 * c + zA) % 9 == 0 and (3 * c + zA - k) % 2 == 0
            and (a.zA < 0 or zA == a.zA)]
    if not opts:
        raise SystemExit(f"no valid z_A for k={k}, c={c}")
    zA = min(opts, key=lambda x: abs(x - 9))
    aA = 3 * c + zA
    KG = k + aA // 9
    B = base_formula(a.base)
    packs = packings(B, c)
    print(f"k={k} z={z} c={c} z_A={zA} a={aA} -> K_G={KG}, n={7 * KG // 2}; base={a.base}: {len(packs)} packings of size {c}")
    best = None
    for r in range(a.restarts):
        m = Model(B, rng.choice(packs), k, zA, rng)
        val = anneal(m, a.iters)
        if val is None:
            print(f"  restart {r}: no valid start")
            continue
        print(f"  restart {r}: #SAT(F)={val} ({100 * val / 2 ** k:.5f}%)", flush=True)
        if best is None or val < best[0]:
            best = (val, m.F())
    val, F = best
    aa = check_types(F, k)
    if a.verify and k <= 26:
        bv = brute(F, k)
        assert bv == val, (bv, val)
        print(f"  brute-force recount OK: {bv}")
    out = a.out or f"seed_k{k}_{a.base}_s{a.seed}.json"
    with open(out, "w", encoding="utf-8") as fh:
        json.dump({"r": 4, "k_F": k, "a_typeA": aa, "sat_count_F": val, "base": a.base, "F_clauses": F}, fh)
    print(f"BEST seed #SAT(F)={val} ({100 * val / 2 ** k:.5f}% of 2^{k}) -> {out}")


if __name__ == "__main__":
    main()
