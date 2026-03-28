/-
kl_uniqueness_patch.lean
Eindeutigkeitslemma (KL) mit expliziter Hypothese faithful_nilideal.
-/
import mu_and_faithful

variables {A : Type*} [comm_ring A]
variables {N : Type*} [add_comm_group N] [module A N]

open mu_and_faithful

theorem uniqueness_of_derivative
  [faithful_nilideal A N]
  {r : A}
  (h : ∀ (d : N), r • d = 0) :
  r = 0 :=
begin
  have hr_ann : ∀ n : N, r • n = 0 := h,
  have : ann A N = ⊥ := faithful_nilideal.ann_zero (A := A) (N := N),
  have := (mu_and_faithful.ann_eq_bot_iff.1 this) r hr_ann,
  exact this
end
