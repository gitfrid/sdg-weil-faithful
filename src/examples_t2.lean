/-
examples_t2.lean
Konkretes algebraisches Gegenbeispiel zu T2: existiert r ≠ 0 mit r * N = 0.
-/
import algebra.ring
import ring_theory.ideal.basic
import data.prod

open ideal

example :
  ∃ (A : Type) [comm_ring A],
    ∃ (r : A) (N : ideal A),
      r ≠ 0 ∧ (∀ n ∈ N, r * n = 0) :=
begin
  let A := (ℤ × ℤ),
  haveI : comm_ring A := by apply_instance,

  let r : A := (1, 0),
  let n_gen : A := (0, 1),
  let N : ideal A := span ({n_gen} : set A),

  have r_nonzero : r ≠ 0 := by simp [r],

  have ann_prop : ∀ n ∈ N, r * n = 0,
  { intros n hn,
    rcases mem_span_singleton.1 hn with ⟨a, rfl⟩,
    simp [prod.mul_def], },

  use A, use r, use N,
  exact ⟨r_nonzero, ann_prop⟩
end
