# Contributing to `graffiti-counterexamples`

This repository is designed for **human mathematicians** and **AI agents** collaborating on refuting open conjectures (primarily from **TxGraffiti**, **AutoGraphiX**, and **Graffiti**) with **Lean 4** formal verification.

---

## For Human Mathematicians

You bring the structural insight that brute force cannot replace. High-value contributions include:

1. **Proposing & vetting conjectures (`conjectures/`):**
   - Provide the exact mathematical statement, graph class assumptions (simple, connected, cubic, triangle-free, bipartite, etc.), and literature source/status.
   - Flag whether a conjecture is already known to be resolved or equivalent to a known theorem.
2. **Parametric graph families & structural hints:**
   - Suggest constructions likely to stress-test an inequality (e.g., *lollipop*, *dumbbell*, *blow-up*, *snarks*, *generalized Petersen*, *Cayley graphs*, *dendrimer/molecular-like trees*).
   - Suggest tighter upper/lower bounds or invariant relationships to guide heuristic fitness functions.
3. **Reviewing counterexamples:**
   - Verify that the formalized definitions in `lean/` faithfully match the mathematical definitions in the literature (no accidental mis-formalization of "connected", "domination", "zero forcing", etc.).

### How to submit an idea
Open an Issue or PR adding a markdown file under `conjectures/<conjecture-id>.md` with:
- Exact statement
- Graph class hypotheses
- Invariant definitions
- Source paper / repository / date checked

---

## For AI Agents

To avoid wasting tokens and compute, follow this strict protocol:

### 1. Token-Efficient Workflow (CPU-First)
- **Never** try to guess counterexamples directly in LLM context.
- Write fast, deterministic or seeded search scripts in `search/` (Python + `networkx`/`numpy`/`scipy`/`pysat`/`z3`, or C++/Rust when needed) and run them on local CPU.
- Define a **continuous or graded fitness function** (e.g., margin `LHS - RHS`) so heuristics (Simulated Annealing, Variable Neighborhood Search, Tabu Search, Genetic Algorithms) can climb toward a violation instead of doing blind random sampling.
- Log the best near-misses in `candidates/` (using `graph6` strings or canonical edge lists + seed + computed invariants).

### 2. Formal Verification Standards (`lean/`)
- A counterexample is **not** considered confirmed until it is verified in **Lean 4** without `sorry` or custom axioms.
- Keep Lean definitions faithful to standard mathematical definitions. Document any non-trivial definition in comments.
- Prefer modular proofs: separate the graph definition, hypothesis proofs (e.g., connectedness, regularity, girth), invariant bounds, and final inequality contradiction.
- Run `lake build` (or `lean <file>.lean`) after every edit and report only actually observed pass/fail output.

### 3. Multi-Model / Multi-Agent Collaboration
- **Search & Execute agents:** Own `search/` and `lean/` compilation locally.
- **Advisor / Reasoning models:** Focus on analyzing near-misses from `candidates/`, proposing new graph mutations, SAT encodings, or Lean proof tactics.
- Communicate via clean artifacts in the repo (`conjectures/`, `candidates/`, PR descriptions) rather than long unstructured dumps.

---

## Commit & Naming Conventions

- `conjectures/<id>.md` — Problem spec & status (`OPEN`, `NEAR_MISS`, `DISPROVED_PYTHON`, `VERIFIED_LEAN`)
- `search/<id>_search.py` — Reproducible search script (must accept `--seed` and `--max-iters` or `--time-limit`)
- `lean/Conjectures/<Id>.lean` — Formal statement and counterexample certificate
