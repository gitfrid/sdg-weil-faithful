# SDG Weil Nilideal Faithfulness

**Repository**: https://github.com/gitfrid/sdg-weil-faithful

---

## Aim of the Project

**Short statement**  
This project formalizes in Lean the exact algebraic condition required to ensure that multiplication by ring elements on infinitesimals is faithful. Concretely, it identifies and proves the equivalence

**mu injective ⇔ Ann(N) = 0**

and provides concrete computations for truncated Weil algebras together with small model counterexamples and CI tests. The goal is to prevent silent, model‑dependent assumptions in Synthetic Differential Geometry formalizations.

---

## Plain English explanation for non‑specialists

- **What are infinitesimals**  
  Infinitesimals are mathematical objects that behave like “very small” numbers. In some formal systems they are treated directly, and many intuitive rules about them are used in proofs.

- **What can go wrong**  
  In some concrete algebraic models a nonzero element can multiply every infinitesimal to zero. That means a proof that assumes “if something kills all infinitesimals then it must be zero” can be false in those models.

- **What this project does**  
  We make that assumption explicit and check it formally. We:
  - define the **annihilator** ideal `ann` of a module,
  - introduce the hypothesis **`faithful_nilideal`** meaning `ann(N) = 0`,
  - prove that the multiplication map \(\mu\) is injective exactly when `ann(N) = 0`,
  - give concrete algebraic checks for truncated polynomial Weil algebras \(W_k = A[X]/(X^{k+1})\) for small \(k\),
  - include a simple counterexample model showing the assumption can fail.

This prevents hidden errors in formal proofs by forcing the hypothesis to be visible and checkable.

---

## Mathematical summary (for readers with background)

- **Main equivalence**  
  Let \(A\) be a commutative ring and \(N\) an \(A\)-module of infinitesimals. Define \(\mu: A \to \operatorname{End}_A(N)\) by \(\mu(a)(n)=a\cdot n\). Then

  **\(\mu\) is injective ⇔ \(\operatorname{Ann}_A(N)=\{0\}\).**

- **Weil algebra computations**  
  For truncated polynomial Weil algebras \(W_k = A[X]/(X^{k+1})\) we formalize:
  - a basis \(\{1,X,\dots,X^k\}\) of \(W_k\),
  - a degree argument showing that if \(a\cdot\varepsilon^i=0\) for generators then \(a\) annihilates \(A\),
  - for \(k \le 3\) we prove `Ann(N) = Ann(A)`, so faithfulness reduces to absence of global annihilators in \(A\).

- **Counterexample**  
  A simple product ring model (e.g. \(A=\mathbb Z\times\mathbb Z\)) exhibits a nonzero element annihilating the nilideal, demonstrating the necessity of the hypothesis.

---

## How to use this repository

1. Clone the repository

    git clone https://github.com/gitfrid/sdg-weil-faithful.git
    cd sdg-weil-faithful

2. Build and test (local)

**Prerequisites**
- Lean 4 and mathlib4 (or your preferred Lean toolchain) installed.
- `lake` or `lean --make` available.

**Build** (example commands — adapt to your setup)

    # with Lake (recommended if the project uses Lake)
    lake build

    # or with plain Lean
    lean --make

**Run the included CI/regression checks**

    # To compile and check all files:
    lean --make

    # To run a single file check:
    lean --make src/mu_and_faithful.lean

The file `src/ci_regressions.lean` contains small sanity checks and the counterexample model; include it in CI to prevent regressions.

---

## Quick usage notes

- **Where to look first**
  - `src/defs.lean` — `ann` and `faithful_nilideal`.
  - `src/mu_and_faithful.lean` — `mu_map` and the equivalence `mu` injective ⇔ `ann = ⊥`.
  - `src/weil_examples_full.lean` — Weil algebra `Wk` basis and degree lemmas.
  - `src/ann_N_eq_ann_A.lean` — `Ann(N) = Ann(A)` for \(k \le 3\).
  - `src/examples_t2.lean` — counterexample model.
  - `src/ci_regressions.lean` — CI tests.

- **Applying the hypothesis in your proofs**
  - If a lemma previously relied implicitly on the separation property, add `[faithful_nilideal A N]` to the lemma signature or restrict to models where `ann A N = ⊥`. This makes assumptions explicit and portable across models.

---

## Example commands for common tasks

- Run a single file check

    lean --make src/mu_and_faithful.lean

- Run the full project build

    lake build
    # or
    lean --make

- Open an interactive Lean session

    # Use your editor's Lean integration (VS Code + Lean extension) or:
    lean --server src/weil_examples_full.lean

---

## Charles S. Peirce (mathematical context)

The study of continua and infinitesimals has a long mathematical and philosophical history. Charles S. Peirce developed influential, non‑Cantorian conceptions of the continuum (often discussed as the *super‑multitudinous* or *topical continuum*). Peirce’s investigations into continuity and infinitesimals form part of the broader intellectual background motivating alternative approaches to continuity.

Peirce's writings inspired me to undertake this project

---

## Contributing, license, contact

- **Contributions**: welcome via issues and pull requests. Please include tests for new lemmas.  
- **License**: MIT (see `LICENSE`).  


---
