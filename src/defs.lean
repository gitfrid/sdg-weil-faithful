/-
defs.lean
Grundlegende Definitionen: ann und faithful_nilideal.
-/
import algebra.ring
import algebra.module.basic
import ring_theory.ideal.basic

universe u

section defs

/-- Ann(N) als Ideal in A: alle a mit a • n = 0 für alle n ∈ N. -/
def ann (A : Type u) [comm_ring A]
  (N : Type u) [add_comm_group N] [module A N] : ideal A :=
{ carrier := { a | ∀ n : N, a • n = 0 },
  zero_mem' := by simp,
  add_mem' := by { intros a b ha hb n, simp [ha n, hb n] },
  smul_mem' := by { intros r a ha n, simp [ha n] } }

/-- Faithfulness des Nilideals: Ann(A,N) = ⊥. -/
class faithful_nilideal
  (A : Type u) [comm_ring A]
  (N : Type u) [add_comm_group N] [module A N] : Prop :=
(ann_zero : ann A N = ⊥)

end defs
