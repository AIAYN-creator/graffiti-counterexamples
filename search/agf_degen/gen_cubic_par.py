"""gen_cubic_par.py - parallel version of gen_cubic.py (same operations, keys and exact VF2 deduplication).

Each level: parents are split into chunks; every worker generates the children of its chunk and deduplicates
them locally (spectral key + VF2 inside a bucket).  The local representatives are then merged bucket by bucket,
again in parallel, with the same exact isomorphism test.  Counts are checked against OEIS A002851.

  python gen_cubic_par.py NMAX PROCS
"""
import sys, os, time
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from multiprocessing import Pool
from gen_cubic import key, children, iso, save, A002851

def dedupe(mats):
    seen = {}
    for N in mats:
        bucket = seen.setdefault(key(N), [])
        if not any(iso(N, P) for P in bucket): bucket.append(N)
    return seen

def work(args):
    chunk, last = args
    def gen():
        for M in chunk:
            for N in children(M):
                if last and (N.max() > 1 or np.diag(N).any()): continue
                yield N.astype(np.int8)
    return dedupe(gen())

def merge(bucket):
    out = []
    for N in bucket:
        if not any(iso(N, P) for P in out): out.append(N)
    return out

def main():
    nmax, procs = int(sys.argv[1]), int(sys.argv[2])
    level = [np.array([[0, 3], [3, 0]], dtype=np.int8), np.array([[1, 1], [1, 1]], dtype=np.int8)]
    with Pool(procs) as pool:
        for n in range(4, nmax + 1, 2):
            t = time.time(); last = n == nmax
            k = max(1, len(level) // (procs * 8))
            chunks = [(level[i:i + k], last) for i in range(0, len(level), k)]
            allb = {}
            for seen in pool.imap_unordered(work, chunks):
                for kk, b in seen.items(): allb.setdefault(kk, []).extend(b)
            multi = [b for b in allb.values() if len(b) > 1]
            single = [b[0] for b in allb.values() if len(b) == 1]
            level = single + [P for r in pool.imap_unordered(merge, multi, chunksize=16) for P in r]
            simple = [M for M in level if M.max() <= 1 and not np.diag(M).any()]
            print(n, "multigraphs", len(level), "simple", len(simple), "expected", A002851[n],
                  "OK" if len(simple) == A002851[n] else "MISMATCH", f"{time.time() - t:.0f}s", flush=True)
            save(simple, f"cubic_conn_{n}.g6")

if __name__ == "__main__":
    main()
