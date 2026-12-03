# Graveyard — False Positives & Caught Bugs

Documenting rejected candidates, mis-formalizations, and bugs caught during CPU search and Lean 4 verification. Keeping this log prevents repeating dead ends.

## 1. Caught by Lean 4 Verification
- **`AGF 7887ba10` & `AGF f44fa1bf` on Double Stars $DS(a,b)$:**
  - *Claimed in Python:* $\mu^*(DS(5,5)) = 2$, violating $\mu^* + 1 \le \gamma_t$.
  - *Caught by Lean 4 (`decide`):* In `AGF_DS22.lean`, Lean 4 immediately proved `isMaximalMatchingMask` had a valid maximal matching of size **1** — the central bridge edge `(0,1)` alone touches every edge of $DS(a,b)$, so $\mu^*(DS(a,b)) = 1$ always! The bug was a hardcoded manual override `"min_maximal_matching_number": 2.0` in `agf_sweep_4inv.py`.

## 2. Caught by Structural / Manual Audit
- **`is_cograph` $P_4$-detection bug (`search/agf_sweep.py`):**
  - *Symptom:* Flagged ~80 `AutoGraphForge` conjectures with `(cograph ∧ tree)` as refuted by $DS(5,5)$.
  - *Cause:* `if b <= a: continue` in the 4-vertex path loop skipped asymmetric induced $P_4$ paths (`leaf - hub0 - hub1 - leaf`). Fixed by removing `b <= a` and deduplicating only with `d > a`.
- **Double Star $DS(4,2)$ vs. Triangle + 5 Leaves (`Brouwer D^L, n=8, D=3`):**
  - *Clarification:* $DS(4,2)$ has $W=57$ and top-4 $D^L$ eigenvalue sum $\approx 74.26 \le 77$ (does NOT violate). The actual $n=8, D=3$ witness found by SA (`gap = +0.3594`) is the triangle + 5 leaves graph certified in [`Brouwer_DL_D3N8.lean`](../lean/GraffitiLean/Brouwer_DL_D3N8.lean).
- **`AGF 08b5d6b0` on $L(K_8)$ (`search/agf_sweep_4inv.py`):**
  - *Claimed in Python:* $\theta(L(K_8)) = 7 > 3 \cdot \mathrm{rad}(L(K_8)) = 6$.
  - *Caught during Lean 4 prep:* A hardcoded parity formula `m - 2 if m % 2 == 1 else m - 1` overestimated $\theta(L(K_8))$ as $7$. In fact $5$ stars plus $1$ triangle ($K_3$) cover all $28$ edges of $K_8$, so $\theta(L(K_8)) = 6$. Fixed the formula to `m - 2` ($m \ge 3$) and upgraded the witness to $L(K_9)$ ($\theta = 7 > 6$).
- **`two_forcing_number` of Triangular Books $B_t$ (`search/agf_sweep_forcing.py:51`):**
  - *Caught by Claude + `zf/kforce.cpp`:* `agf_sweep_forcing.py` hardcoded `"two_forcing_number": t - 1` for $B_t$, whereas under GraphCalc's `k_forcing_number(G, 2)` rule the two spine vertices of degree $t+1$ force the remaining $t-2$ leaves only after $t-2$ vertices are filled ($F_2(B_t) = t - 2$ for $t \ge 3$, e.g. $F_2(B_4) = 2$, $F_2(B_6) = 4$, $F_2(B_8) = 6$). Fixed to `max(1, t - 2)`. (No Lean 4 certificate was affected: `AGF_Book12.lean` uses $Z$ vs. $a$, not $F_2$.)

## 3. Filtered Out via 2026 Literature Check (avoided duplicate claims)
- **`TXG-2023` ($\mu^* \le H$):** Refuted by $F_4$ ($n=9$), already published by Bıyıkoğlu (*MATCH* 2026) and `arXiv:2606.15761`. Kept only as Lean 4 baseline.
- **`TXG-2020` ($r=3$):** Refuted by Afrasyab (`arXiv:2609.10783`, Sept 2026, $n=50$). Only $r \ge 4$ remains open.
- **`TXG-2016` ($\alpha \ge (a+R)/\Delta$):** Fails on $K_2$; proved for $\Delta \ge 2$ in `arXiv:2606.29553` & `arXiv:2607.01438` (2026).
- **TxGraffiti Conj. 2 ($Z \le \alpha + 1$):** Refuted in `arXiv:2607.23664` (Fischer, July 2026, $n=24$ subcubic and $n=36$ cubic).
- **`AutoGraphiX A.566, A.567`:** Refuted in Sept 2026.
