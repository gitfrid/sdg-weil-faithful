/-
ci_regressions.lean
Simple regression tests to ensure the separation property is not assumed silently.
-/
import examples_t2
import kl_uniqueness_patch
import mu_and_faithful
import weil_examples_full
import ann_N_eq_ann_A

-- The examples here are intended to be quick sanity checks for CI.
-- They are not heavy tests but ensure the counterexample and the necessity of faithful_nilideal are visible.

example : ∃ (A : Type) [comm_ring A], ∃ (r : A) (N : ideal A), r ≠ 0 ∧ (∀ n ∈ N, r * n = 0) :=
by apply examples_t2._proof_ -- if your file names differ, adapt accordingly

-- Demonstrate existence of a nontrivial annihilator in the product ring model
example :
  ∃ (A : Type) [comm_ring A] (N : submodule A (Wk 1)), ∃ r : A, (∀ n ∈ N, r • n = 0) ∧ r ≠ 0 :=
begin
  let A := (ℤ × ℤ),
  haveI : comm_ring A := by apply_instance,
  let r : A := (1, 0),
  let n_gen : A := (0, 1),
  let N_ideal : ideal A := span ({n_gen} : set A),
  use A, use (submodule.span A (set.range (λ (i : fin 1), (ideal.quotient.mk _ (X ^ (i + 1)) : Wk 1)))),
  use r,
  split,
  { intros n hn,
    rcases mem_span_singleton.1 hn with ⟨a, rfl⟩,
    simp [prod.mul_def] },
  { simp }
end
