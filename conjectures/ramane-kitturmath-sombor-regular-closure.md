# Analytic Closure of Ramane–Kitturmath (2023) & Regular Ghanbari Sombor Conjecture (2022)

Both conjectures are unconditionally **true** for all regular graphs (connected or disconnected, bipartite or non-bipartite) via a short Galois theory argument.

## Statements

1. **Ramane–Kitturmath Conjecture 3.11** (*Examples and Counterexamples* 3 (2023), 100115):
   No regular graph $G$ has adjacency energy $E(G) = 2k\sqrt{2}$ for any positive integer $k \in \mathbb{Z}_{>0}$.

2. **Ghanbari Sombor Energy Conjecture (2022) on Regular Graphs:**
   No $d$-regular graph ($d \ge 1$) has integer Sombor energy $E_{SO}(G) \in \mathbb{Z}_{>0}$.

## Theorem & Proof (Galois Theory)

**Theorem.** Let $G$ be a $d$-regular graph with $d \ge 1$. Then $E(G) \neq 2q\sqrt{m}$ for every $q \in \mathbb{Q}_{>0}$ and every square-free integer $m \ge 2$.

*Proof.*
Since $G$ is $d$-regular ($d \ge 1$), $\lambda_1 = d \in \mathbb{Z}_{>0}$ is an eigenvalue of the adjacency matrix $A(G)$. Let $\lambda_1, \dots, \lambda_n \in \mathbb{R}$ be the roots of the monic characteristic polynomial $\chi_A(x) \in \mathbb{Z}[x]$, and let $P = \{i : \lambda_i > 0\}$ and $N = \{i : \lambda_i < 0\}$. Since $\operatorname{tr}(A) = \sum_{i=1}^n \lambda_i = 0$, we have
$$\sum_{i \in P} \lambda_i = -\sum_{i \in N} \lambda_i = \frac{1}{2} E(G).$$

Suppose for contradiction that $E(G) = 2q\sqrt{m}$ with $q \in \mathbb{Q}_{>0}$ and square-free $m \ge 2$, so $\sum_{i \in P} \lambda_i = q\sqrt{m}$ and $\sum_{i \in N} \lambda_i = -q\sqrt{m}$. Let $K/\mathbb{Q}$ be the splitting field of $\chi_A(x)$. Since $q\sqrt{m} \in K$ and $q \neq 0$, we have $\sqrt{m} \in K \setminus \mathbb{Q}$. Because $K/\mathbb{Q}$ is Galois, there exists $\sigma \in \operatorname{Gal}(K/\mathbb{Q})$ such that $\sigma(\sqrt{m}) = -\sqrt{m}$.

Since $\chi_A(x) \in \mathbb{Q}[x]$, $\sigma$ permutes the multiset of eigenvalues via some bijection $\pi \in S_n$ ($\sigma(\lambda_i) = \lambda_{\pi(i)}$). Moreover, $\sigma$ fixes $\mathbb{Q}$, so $\lambda_{\pi(1)} = \sigma(d) = d > 0$, meaning $\pi(1) \in \pi(P) \cap P$ and $\pi(1) \notin N$. Every remaining index $j \in \pi(P) \setminus \{\pi(1)\}$ satisfies either $\lambda_j \ge 0$ or $j \in N$ (distinct indices), hence $\sum_{j \in \pi(P) \setminus \{\pi(1)\}} \lambda_j \ge \sum_{j \in N} \lambda_j$. Applying $\sigma$ yields:
$$-q\sqrt{m} = \sigma(q\sqrt{m}) = \sum_{j \in \pi(P)} \lambda_j = \lambda_{\pi(1)} + \sum_{j \in \pi(P) \setminus \{\pi(1)\}} \lambda_j \ge d + \sum_{j \in N} \lambda_j = d - q\sqrt{m} > -q\sqrt{m},$$
a contradiction. $\blacksquare$

**Corollary (Ghanbari 2022, regular case).** For any $d$-regular graph ($d \ge 1$), $A_{SO}(G) = d\sqrt{2}\,A(G)$, so $E_{SO}(G) = d\sqrt{2}\,E(G)$. If $E_{SO}(G) = t \in \mathbb{Z}_{>0}$, then $E(G) = 2\bigl(\frac{t}{4d}\bigr)\sqrt{2}$, contradicting the theorem with $q = \frac{t}{4d}$ and $m = 2$.
