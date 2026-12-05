"""gen_cubic.py - connected simple cubic graphs on n <= NMAX vertices.

Generation: connected cubic *pseudographs* (loops allowed) are grown from the theta and dumbbell graphs by
edge insertion (subdivide two edge instances - possibly the same edge, possibly parallel copies - and join the two
new vertices), plus loop pendants (subdivide an edge instance and hang a new vertex carrying a loop,
needed for the tree-like pseudographs in which every non-loop edge is a bridge); simple graphs are filtered at every level.  Deduplication uses a spectral key of the multiplicity
matrix and of the distance matrix (isomorphic multigraphs always get equal keys); inside a key bucket the
duplicates are removed by an exact (VF2) isomorphism test, so cospectral non-isomorphic graphs are kept apart.  Reproducing the published counts of connected cubic graphs (OEIS A002851) at every
order certifies that the simple lists are complete and duplicate-free.

  python gen_cubic.py [NMAX=18]   ->  cubic_conn_<n>.g6
"""
import sys
import numpy as np, networkx as nx
from scipy.sparse.csgraph import shortest_path

A002851 = {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509, 16: 4060, 18: 41301, 20: 510489}

def key(M):
    M2 = M + np.diag(np.diag(M))                      # loops counted twice in the "adjacency" spectrum
    ea = np.round(np.linalg.eigvalsh(M2), 7) + 0.0
    S = (M > 0).astype(float); np.fill_diagonal(S, 0)
    D = shortest_path(S, unweighted=True, directed=False)
    ed = np.round(np.linalg.eigvalsh(D), 6) + 0.0
    return ea.tobytes() + ed.tobytes()

def edges(M):
    """edge instances; M[i, i] = number of loops at i (a loop adds 2 to the degree)"""
    n = len(M); return [(i, j) for i in range(n) for j in range(i, n) for _ in range(int(M[i, j]))]

def add(N, u, v, k=1):
    if u == v: N[u, u] += k
    else: N[u, v] += k; N[v, u] += k

def children(M):
    n = len(M); E = edges(M)
    for p in range(len(E)):
        for q in range(p, len(E)):
            N = np.zeros((n + 2, n + 2), dtype=np.int64); N[:n, :n] = M
            x, y = n, n + 1
            if p == q:                                   # subdivide the same edge twice: a - x = y - b
                a, b = E[p]; add(N, a, b, -1)
                for u, v in ((a, x), (x, y), (y, b), (x, y)): add(N, u, v)
            else:
                (a, b), (c, d) = E[p], E[q]
                add(N, a, b, -1); add(N, c, d, -1)
                for u, v in ((a, x), (x, b), (c, y), (y, d), (x, y)): add(N, u, v)
            yield N
    for p in range(len(E)):                              # loop pendant: a - x - b, x - y, loop at y
        N = np.zeros((n + 2, n + 2), dtype=np.int64); N[:n, :n] = M
        x, y = n, n + 1; a, b = E[p]; add(N, a, b, -1)
        for u, v in ((a, x), (x, b), (x, y), (y, y)): add(N, u, v)
        yield N

def to_nx(M):
    """weighted simple graph: edge attr w = multiplicity, node attr l = number of loops"""
    n = len(M); H = nx.Graph()
    for i in range(n): H.add_node(i, l=int(M[i, i]))
    for i in range(n):
        for j in range(i + 1, n):
            if M[i, j]: H.add_edge(i, j, w=int(M[i, j]))
    return H

def iso(A, B):
    return nx.is_isomorphic(to_nx(A), to_nx(B), node_match=lambda a, b: a["l"] == b["l"],
                            edge_match=lambda a, b: a["w"] == b["w"])

def save(mats, path):
    with open(path, "w") as f:
        for M in mats: f.write(nx.to_graph6_bytes(nx.from_numpy_array((M > 0).astype(int)), header=False).decode().strip() + chr(10))

def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    level = [np.array([[0, 3], [3, 0]], dtype=np.int64),       # theta
             np.array([[1, 1], [1, 1]], dtype=np.int64)]       # dumbbell (a loop at each end)
    for n in range(4, nmax + 1, 2):
        seen = {}; last = n == nmax
        for M in level:
            for N in children(M):
                if last and (N.max() > 1 or np.diag(N).any()): continue   # final order: only simple graphs needed
                k = key(N); bucket = seen.setdefault(k, [])
                if not any(iso(N, P) for P in bucket): bucket.append(N)
        level = [P for b in seen.values() for P in b]
        simple = [M for M in level if M.max() <= 1 and not np.diag(M).any()]
        print(n, "multigraphs", len(level), "simple", len(simple), "expected", A002851[n],
              "OK" if len(simple) == A002851[n] else "MISMATCH", flush=True)
        save(simple, f"cubic_conn_{n}.g6")

if __name__ == "__main__":
    main()
