"""Exhaustive D=3 sweep over Brendan McKay's graph8c.g6 (11,117) and graph9c.g6 (261,080) for D^Q and D^L(delta>=2)."""

from __future__ import annotations

import gzip
import math
import urllib.request
from pathlib import Path

import numpy as np

BASE_URL = "https://users.cecs.anu.edu.au/~bdm/data/"
DATA_DIR = Path(
    r"C:\Users\Usuario\.gemini\antigravity\brain\da3a8452-de3d-4b1f-bafb-e3171ff5b6b9\scratch\mckay"
)


def download_mckay(n: int) -> Path:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    for name in (f"graph{n}c.g6", f"graph{n}c.g6.gz"):
        p = DATA_DIR / name
        if p.exists():
            return p
    for name in (f"graph{n}c.g6", f"graph{n}c.g6.gz"):
        p = DATA_DIR / name
        try:
            print(f"Downloading {BASE_URL + name}...")
            urllib.request.urlretrieve(BASE_URL + name, p)
            return p
        except Exception:
            if p.exists():
                p.unlink()
    raise RuntimeError(f"Could not download graph{n}c.g6 from {BASE_URL}")


def decode_g6_batch(lines: list[bytes], n: int) -> np.ndarray:
    B = len(lines)
    raw = np.frombuffer(b"".join(lines), dtype=np.uint8).reshape(B, -1)[:, 1:] - 63
    bits = ((raw[:, :, None] >> np.arange(5, -1, -1, dtype=np.uint8)) & 1).reshape(B, -1)
    bits = bits[:, : n * (n - 1) // 2]
    A = np.zeros((B, n, n), dtype=np.uint8)
    rows, cols = [], []
    for j in range(1, n):
        for i in range(j):
            rows.append(i)
            cols.append(j)
    A[:, rows, cols] = bits
    A[:, cols, rows] = bits
    return A


def sweep_d3_exhaustive(n: int, batch_size: int = 4096) -> None:
    path = download_mckay(n)
    with open(path, "rb") as probe:
        is_gz = probe.read(2) == b"\x1f\x8b"
    opener = gzip.open if is_gz else open

    I = np.eye(n, dtype=np.uint8)
    diag_idx = np.arange(n)
    comb = np.array([math.comb(k + 2, 3) for k in range(1, n + 1)], dtype=np.float64)

    best_dq = (-1e18, -1, "")
    best_dl_d2 = (-1e18, -1, "")
    total, d3_count, dq_hits, dl_hits = 0, 0, [], []

    with opener(path, "rb") as f:
        while True:
            lines = []
            for _ in range(batch_size):
                raw_line = f.readline()
                if not raw_line:
                    break
                s = raw_line.strip()
                if s.startswith(b">>graph6<<"):
                    s = s[10:]
                if s:
                    lines.append(s)
            if not lines:
                break

            total += len(lines)
            A = decode_g6_batch(lines, n)
            R1 = A | I
            R2 = ((R1 @ R1) > 0).astype(np.uint8)

            not_d2 = ~R2.all(axis=(1, 2))
            if not not_d2.any():
                continue
            idx_nd2 = np.flatnonzero(not_d2)
            R1_s, R2_s = R1[idx_nd2], R2[idx_nd2]
            is_d3 = ((R2_s @ R1_s) > 0).all(axis=(1, 2))
            if not is_d3.any():
                continue

            idx_d3 = np.flatnonzero(is_d3)
            d3_count += len(idx_d3)
            R1_3, R2_3 = R1_s[idx_d3], R2_s[idx_d3]
            A_3 = A[idx_nd2][idx_d3]
            lines_3 = [lines[idx_nd2[j]] for j in idx_d3]

            D = (3 - I - R1_3 - R2_3).astype(np.float64)
            Tr = D.sum(axis=2)
            W = 0.5 * Tr.sum(axis=1)

            # D^Q check (all D=3 on n=8,9 are non-paths)
            DQ = D.copy()
            DQ[:, diag_idx, diag_idx] = Tr
            eigs_q = np.linalg.eigvalsh(DQ)[:, ::-1]
            gaps_q = np.cumsum(eigs_q, axis=1) - W[:, None] - comb[None, :]
            bi, ki = divmod(int(np.argmax(gaps_q)), n)
            if gaps_q[bi, ki] > best_dq[0]:
                best_dq = (float(gaps_q[bi, ki]), ki + 1, lines_3[bi].decode())
            for r_i, k_i in np.argwhere(gaps_q > 1e-7):
                dq_hits.append((float(gaps_q[r_i, k_i]), int(k_i + 1), lines_3[r_i].decode()))

            # D^L check for delta >= 2
            degs = A_3.sum(axis=2)
            mask_d2 = degs.min(axis=1) >= 2
            if mask_d2.any():
                DL = -D[mask_d2].copy()
                DL[:, diag_idx, diag_idx] = Tr[mask_d2]
                W2 = W[mask_d2]
                lines_d2 = [lines_3[j] for j in np.flatnonzero(mask_d2)]
                eigs_l = np.linalg.eigvalsh(DL)[:, ::-1]
                gaps_l = np.cumsum(eigs_l, axis=1) - W2[:, None] - comb[None, :]
                bi2, ki2 = divmod(int(np.argmax(gaps_l)), n)
                if gaps_l[bi2, ki2] > best_dl_d2[0]:
                    best_dl_d2 = (float(gaps_l[bi2, ki2]), ki2 + 1, lines_d2[bi2].decode())
                for r_i, k_i in np.argwhere(gaps_l > 1e-7):
                    dl_hits.append((float(gaps_l[r_i, k_i]), int(k_i + 1), lines_d2[r_i].decode()))

    print(f"n={n}: total={total}, D=3={d3_count}")
    print(f"  DQ (D=3)         : best_gap={best_dq[0]:+.6f} (k={best_dq[1]}, g6={best_dq[2]}), hits={len(dq_hits)}")
    print(f"  DL (D=3, d>=2)   : best_gap={best_dl_d2[0]:+.6f} (r={best_dl_d2[1]}, g6={best_dl_d2[2]}), hits={len(dl_hits)}")


if __name__ == "__main__":
    sweep_d3_exhaustive(8)
    sweep_d3_exhaustive(9)
