/-
mu_and_faithful.lean
Kernaussagen: mu_map, Kerngleichung, Äquivalenz injektiv(mu) ↔ ann = ⊥,
und Folgerung unter faithful_nilideal.
-/
import algebra.module.basic
import ring_theory.ideal.basic
import linear_algebra.basic
import tactic
import defs

open ideal

variables {A : Type*} [comm_ring A]
variables {N : Type*} [add_comm_group N] [module A N]

/-- Lokale Referenz auf ann aus defs.lean (explizit mit Instanzen). -/
def ann_local : ideal A := @defs.ann A _ N _ _

/-- Multiplikationsabbildung mu : A → End_A(N) als lineare Abbildung. -/
def mu_map (a : A) : (N →ₗ[A] N) :=
{ to_fun := λ n, a • n,
  map_add' := by { intros x y, simp [smul_add] },
  map_smul' := by { intros r x, simp [smul_comm] } }

/-- Kerngleichung: mu a = 0 genau dann, wenn a ∈ Ann(N). -/
lemma ker_mu_eq_ann : { a : A | mu_map (a : A) = 0 } = { a : A | ∀ n, a • n = 0 } :=
begin
  ext a,
  split,
  { intro h,
    have : ∀ n, (mu_map a) n = 0 := by { intro n, congrArg (λ f : N →ₗ[A] N, f n) h },
    exact this },
  { intro h,
    funext n,
    exact h n }
end

/-- Ann(N) = ⊥ ↔ (∀ a, (∀ n, a • n = 0) → a = 0). -/
lemma ann_eq_bot_iff :
  ann_local = ⊥ ↔ (∀ a : A, (∀ n : N, a • n = 0) → a = 0) :=
begin
  split,
  { intro h a ha,
    have : a ∈ ann_local := ha,
    have : a ∈ (⊥ : ideal A) := by { rw ←h, exact this },
    simpa using this },
  { intro h,
    ext a,
    split,
    { intro ha, exact h a ha },
    { intro ha, simp [ha] } }
end

/-- Injektivität von mu ist äquivalent zu Ann(N) = ⊥. -/
theorem mu_injective_iff_ann_zero :
  (function.injective (λ a : A, mu_map (a : A))) ↔ ann_local = ⊥ :=
begin
  split,
  { intro hinj,
    have ker_singleton : { a | mu_map a = 0 } = {0},
    { ext a, split; intro h,
      { have : mu_map a = mu_map 0 := by simpa using h,
        have : a = 0 := by apply hinj; simpa using this,
        exact this },
      { simp [h] } },
    have : ann_local = ⊥,
    { rw ←ker_mu_eq_ann at ker_singleton,
      ext a,
      split; intro ha,
      { have : a ∈ {0} := by { rw ker_singleton, simpa [ker_mu_eq_ann] using ha },
        simp at this, exact this.symm ▸ (by simp : a = 0) },
      { simp [ha] } },
    exact this },
  { intro hann,
    intros a b h,
    have : mu_map (a - b) = 0 := by simpa [sub_eq_add_neg] using h,
    have annih : ∀ n, (a - b) • n = 0,
    { intro n, have : (mu_map (a - b)) n = 0 := by simpa using this, exact this },
    have := (ann_eq_bot_iff.1 hann) (a - b) annih,
    simp at this,
    exact (by simpa using this : a = b) }
end

/-- Folgerung: unter faithful_nilideal ist mu injektiv. -/
theorem mu_injective_of_faithful
  (A' : Type*) [comm_ring A']
  (N' : Type*) [add_comm_group N'] [module A' N']
  [faithful_nilideal A' N'] :
  function.injective (λ a : A', @mu_map A' _ N' _ _ a) :=
begin
  have h := faithful_nilideal.ann_zero (A := A') (N := N'),
  exact (mu_injective_iff_ann_zero (A := A') (N := N')).2 h
end
