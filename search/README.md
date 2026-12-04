# Search & Verification Scripts (`search/`)

Reproducibility notes and environment versions for the computational closures and conjecture sweeps.

## Environment

- **Python:** `3.12+`
- **SciPy / HiGHS MILP:** `scipy 1.18.1` (`scipy.optimize.milp`), `numpy 2.5.2`
- **C++ Compiler:** `g++ 13.2.0` (`-O3 -std=c++17`, MinGW-W64 x86_64)
- **SAT / MaxSAT:** `python-sat` (CaDiCaL / RC2), see [`../requirements.txt`](../requirements.txt)
- **Lean 4:** pinned via `lean/lean-toolchain` and `lean_spectral/lean-toolchain` (`lake build`)

## Key Scripts & Reproducibility

| Script | Purpose | Typical Runtime |
| --- | --- | --- |
| [`brouwer_n10_d3_sat.py`](brouwer_n10_d3_sat.py) | CaDiCaL SAT proof that $e(G^{[3]}) \ge 21$ is UNSAT for $n = 10, D = 3, \delta \ge 2$. | `< 5s` |
| [`txg2020_r4_cegar.py`](txg2020_r4_cegar.py) | Exact $U$-blocking SAT/CEGAR search for TXG-2020 ($r = 4$, $i(G) \le \mu^*(G)$). | `~30s` (`38,400` CNFs) |
| [`agf_degen/`](agf_degen/) | Exact `Fraction` closed-form evaluator (`degenerate.py`), narrow/reverse sweepers (`narrow.py`, `rev.py`, `verify_rev.py`), and Roman domination audit (`audit_roman.py`). | `< 10s` |
| [`agf_sweep_roman.py`](agf_sweep_roman.py), [`agf_sweep_proposed.py`](agf_sweep_proposed.py) | Parameterized & heuristic sweeps over surviving `status: "proposed"` AGF conjectures. | `1–5 min` |

## Note on Brouwer $D = 4, 5$ Exhaustive & MILP Closures

- Exhaustive C++ enumerations for $D = 4$ ($n \le 12$, `>1.59B` realizations, `~304s` at `n = 12`) and $D = 5$ ($n \le 12$, `~359.8M` realizations, `~300–388s` at `n = 12`) use exact bitmask BFS (`is_2connected`) and 64-bit integer transmission/Wiener arithmetic (`cs_pass = 0`).
- Exact `Fraction` verification of Theorem E for $D = 4$ ($n \in \{13, 14\}$) runs in `< 5s`.
