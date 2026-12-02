# Complete Classification of Distance-Laplacian Brouwer Conjectures in Diameter $D = 3$

Combining our exhaustive computer checks ($n \le 9$), Neon's Ky Fan + $(n=10, r=6)$ lemma, our Lean 4 certificates, and the 2026 proofs of classical Brouwer for $L(G)$ (`arXiv:2606.12197`) and $Q(G)$ (`arXiv:2609.31355`):

## 1. Signless Distance-Laplacian $D^Q(G)$ ($D = 3$, $G \not\cong P_n$)
- **$n \le 7$:** 0 violations (exhaustive `nx.graph_atlas_g()`).
- **$n = 8, 9$:** 0 violations across all 5,797 ($n=8$) and 148,229 ($n=9$) diameter-3 connected graphs (`search/brouwer_dq_d3_mckay.py` on McKay's `graph8c.g6` / `graph9c.g6`).
- **$n \ge 10$:** Ky Fan decomposition $D^Q(G) = ((n-2)I + J) + Q(\overline{G}) + Q(G^{[3]})$ together with classical Brouwer for $Q(G)$ (`arXiv:2609.31355`) yields $\mathrm{gap}_k(D^Q) \le P_Q(n,k) \le 0$ for all $n \ge 10, 1 \le k \le n$.
- **Conclusion:** $D^Q(G)$ holds unconditionally for **all** connected graphs of diameter $D = 3$ ($n \ge 4$). (Meanwhile, in $D = 4$, `Tadpole(3,3)` at $n=6, k=3$ refutes the general conjecture — certified in [`lean/GraffitiLean/Brouwer_DQ_Tadpole33.lean`](../lean/GraffitiLean/Brouwer_DQ_Tadpole33.lean).)

## 2. Distance-Laplacian $D^L(G)$ ($D = 3$, $\delta(G) \ge 2$)
- **$n = 6, r = 3$:** **Violated** by $\mathrm{Barbell}(K_3, K_3)$ ($W=27$, top-3 sum $\ge 37.263 > 37$) — certified in [`lean/GraffitiLean/Brouwer_DL_Barbell33.lean`](../lean/GraffitiLean/Brouwer_DL_Barbell33.lean).
- **$n \le 9$ (all other $D=3, \delta \ge 2$):** 0 other violations (`graph_atlas` for $n \le 7$; McKay `graph8c.g6` / `graph9c.g6` for $n=8,9$).
- **$n = 10, r = 6$:** Closed analytically via $e(G^{[3]}) \le 20$ for all $n=10, D=3, \delta \ge 2$ graphs, giving $S_6(D^L(G)) \le W(G) + \binom{8}{3}$.
- **$n \ge 11$:** Ky Fan + classical Brouwer for $L(G)$ (`arXiv:2606.12197`) gives $P_L(n, r) \le -3 < 0$ for all $r$.
- **Conclusion:** $\mathrm{Barbell}(K_3, K_3)$ ($n=6, r=3$) is the **unique** counterexample to $D^L(G)$ in the $D = 3, \delta(G) \ge 2$ regime across all $n \ge 4$.
