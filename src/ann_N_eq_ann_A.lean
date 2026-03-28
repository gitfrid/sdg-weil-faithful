/-
ann_N_eq_ann_A.lean
Vollständige Idealgleichheit: Ann(N) = Ann(A) für k ≤ 3.
-/
import tactic
import defs
import data.polynomial
import ring_theory.ideal.quotient
import linear_algebra.basis
import weil_examples_full

open polynomial
open ideal

variables {A : Type*} [comm_ring A]

namespace Wk

/-- Nilideal als Submodule (Generatoren X, X^2, ..., X^k in the quotient). -/
def N_submodule (k : ℕ) : submodule A (Wk k) :=
submodule.span A (set.range (λ (i : fin k), (ideal.quotient.mk _ (X ^ (i + 1)) : Wk k)))

/-- Annulator of a submodule M ⊆ V as an ideal of A. -/
def ann_submodule {V : Type*} [add_comm_group V] [module A V] (M : submodule A V) : ideal A :=
{ carrier := { a | ∀ m ∈ M, a • m = 0 },
  zero_mem' := by simp,
  add_mem' := by { intros a b ha hb m hm, simp [ha m hm, hb m hm] },
  smul_mem' := by { intros r a ha m hm, simp [ha m hm] } }

@[simp] lemma mem_ann_submodule_iff {V : Type*} [add_comm_group V] [module A V] (M : submodule A V) (a : A) :
  a ∈ ann_submodule M ↔ ∀ m ∈ M, a • m = 0 := iff.rfl

/-- Hauptsatz: für k ≤ 3 gilt Ann(N) = Ann(A). -/
theorem ann_N_eq_ann_A {k : ℕ} (hk : k ≤ 3) :
  ann_submodule (N_submodule k) = defs.ann A A :=
begin
  ext r,
  split,
  { intro hr,
    have hgen : ∀ (j : fin k) (b : A),
      (r : A) • (ideal.quotient.mk _ (C (b : A) * X ^ (j + 1)) : Wk k) = 0,
    { intros j b,
      apply hr,
      apply submodule.subset_span,
      use j,
      simp },
    have : ∀ b : A, r * b = 0 := Wk.annN_eq_annA_k_le_3 hk r hgen,
    intros b, exact this b },
  { intro hr,
    intros m hm,
    refine submodule.span_induction hm _ _ _ _,
    { rintro _ ⟨j, rfl⟩,
      have : r * (1 : A) = 0 := hr 1,
      simp [this] },
    { simp },
    { intros x y hx hy, simp [hx, hy] },
    { intros a x hx, simp [hx, hr] } }
end

end Wk
