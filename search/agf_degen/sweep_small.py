"""sweep_small.py - attack the surviving  (inequality) ⇒ ¬cubic  /  ⇒ ¬tree  conjectures with exhaustive lists of
connected cubic graphs (gen_cubic.py, counts = OEIS A002851) or of all trees (networkx.nonisomorphic_trees).

Every member of the family falsifies the conclusion, so a conjecture is refuted by the first member (smallest order,
then file order) whose hypothesis holds.  Invariants are computed lazily by fast.Inv (validated against gc_brute).
Orders are processed increasingly and conjectures refuted at a smaller order are dropped.

  python sweep_small.py cubic 4 16 [--json out.json] [--procs 12]
  python sweep_small.py tree 4 16
"""
import sys, json, re, time, argparse
from multiprocessing import Pool
import networkx as nx
import degenerate as D, fast as F
from rev import parse_rev

def load_conj(target):
    R = json.load(open("rev_20000.json", encoding="utf-8"))
    out = []
    for x in R:
        if x["verdict"] != "survives" or x["statement"].split("⇒")[1].strip() != target: continue
        lhs, r, rhs, lits = parse_rev(x["statement"]); out.append((x["id"], x["statement"], lhs, r, rhs))
    return out

CONJ = None
def init(conj):
    global CONJ; CONJ = conj

def work(g6):
    G = nx.from_graph6_bytes(g6.encode()); I = F.Inv(G); hits = []
    for cid, _, lhs, r, rhs in CONJ:
        m = D.margin(I, lhs, r, rhs)
        if m is not None and m >= 0: hits.append((cid, m))
    return g6, hits

def graphs(fam, n):
    if fam == "cubic":
        return [l.strip() for l in open(f"cubic_conn_{n}.g6") if l.strip()]
    return [nx.to_graph6_bytes(T, header=False).decode().strip() for T in nx.nonisomorphic_trees(n)]

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("fam"); ap.add_argument("nmin", type=int); ap.add_argument("nmax", type=int)
    ap.add_argument("--json"); ap.add_argument("--procs", type=int, default=12); a = ap.parse_args()
    target = "¬cubic" if a.fam == "cubic" else "¬tree"
    conj = load_conj(target); alive = {c[0]: c for c in conj}; found = {}
    print(a.fam, "conjectures:", len(conj), flush=True)
    step = 2 if a.fam == "cubic" else 1
    for n in range(a.nmin + (a.nmin % 2 if a.fam == "cubic" else 0), a.nmax + 1, step):
        L = graphs(a.fam, n); t = time.time(); new = 0
        with Pool(a.procs, initializer=init, initargs=(list(alive.values()),)) as P:
            for g6, hits in P.imap(work, L, chunksize=4):
                for cid, m in hits:
                    if cid in alive:
                        found[cid] = dict(id=cid, statement=alive[cid][1], witness_g6=g6, n=n, hyp_margin=m); del alive[cid]; new += 1
        print(f"n={n}: {len(L)} graphs, {new} new refutations, alive {len(alive)}, {time.time() - t:.0f}s", flush=True)
        json.dump(list(found.values()), open(a.json or f"small_{a.fam}.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)

if __name__ == "__main__":
    main()
