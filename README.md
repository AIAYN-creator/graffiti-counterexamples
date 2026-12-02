# graffiti-counterexamples

Systematic counterexample hunting for open automated-conjecture inequalities (**TxGraffiti**, **AutoGraphiX**, **Graffiti**) — pairing **local CPU search** (heuristics, SAT/SMT, VNS, simulated annealing) with **formal verification in Lean 4**.

## Philosophy

1. **Compute first, prove second:** Burning LLM tokens to guess random graphs is slow and expensive. We use Python/C++/SAT/ILP on local CPU to search millions of graphs and surface tight near-misses or counterexamples.
2. **Formal certification:** Every candidate counterexample is translated into **Lean 4** so that both the graph properties (connectivity, regularity, invariants) and the inequality violation are machine-checked without `sorry`.
3. **Human + AI collaboration:** Human mathematical intuition (parametric graph families, structural obstructions, chemical/spectral graph theory) guides the search space; agents write, run, and verify the search and Lean proofs.

## Repository Structure

```text
graffiti-counterexamples/
├── conjectures/     # Tracked open conjectures (statement, status, literature links)
├── search/          # CPU search scripts (VNS, simulated annealing, SAT/SMT, NetworkX)
├── candidates/      # Near-misses & candidate counterexamples (graph6 / edge lists)
├── lean/            # Lean 4 project for formal verification of counterexamples
├── CONTRIBUTING.md  # Guide for human mathematicians and AI agents
└── LICENSE          # MIT License
```

## Requirements

- **Lean 4** (via `elan` + `lake`)
- **Python 3.12+** (`numpy`, `scipy`, `networkx`, `python-sat`, `z3-solver` as needed per conjecture)

## Quick Start

```bash
# Check Lean toolchain
lean --version
lake --version
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow to propose a conjecture, run a search, or submit a formally verified counterexample.
