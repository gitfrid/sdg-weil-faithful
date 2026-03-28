/-
weil_examples_full.lean
Vollständige Formalisierung: Basis von W_k = A[X]/(X^(k+1)) und Ann(N)=Ann(A) für k ≤ 3.
-/
import data.polynomial
import ring_theory.ideal.quotient
import ring_theory.ideal.operations
import linear_algebra.basis
import linear_algebra.finite_dimensional
import data.fin.basic
import tactic
import defs

open polynomial
open ideal
open_locale classical

universe u

section weil_examples

variables {A : Type u} [comm_ring A]

/-- W_k over a base ring A: polynomial quotient A[X]/(X^(k+1)). -/
def Wk (k : ℕ) : Type u := (polynomial A) ⧸ (ideal.span { X ^ (k + 1) } : ideal (polynomial A))

namespace Wk

instance (k : ℕ) : comm_ring (Wk k) := by apply_instance
instance (k : ℕ) : algebra A (Wk k) := by apply_instance

/-- Representative ε = X mod (X^(k+1)). -/
def eps {k : ℕ} : Wk k := ideal.quotient.mk _ X

/-- Concrete nilideal N ⊂ Wk(k): span of {X, X^2, ..., X^k} in the quotient. -/
def N_submodule (k : ℕ) : submodule A (Wk k) :=
submodule.span A (set.range (λ (i : fin k), (ideal.quotient.mk _ (X ^ (i + 1)) : Wk k)))

/-- Helper: scalar action on quotient corresponds to polynomial C multiplication. -/
lemma smul_mk_C_mul {k : ℕ} (r b : A) (p : polynomial A) :
  (r : A) • (ideal.quotient.mk _ (C (b : A) * p) : Wk k) =
    (ideal.quotient.mk _ (C (r * b : A) * p) : Wk k) :=
begin
  have : (r : A) • (ideal.quotient.mk _ (C (b : A) * p) : Wk k) =
         ideal.quotient.mk _ ((algebra_map A (polynomial A) r) * (C (b : A) * p)),
  { simp only [algebra.smul_def] },
  simp [polynomial.C_eq_algebra_map] at this,
  calc (r : A) • (ideal.quotient.mk _ (C (b : A) * p) : Wk k)
      = ideal.quotient.mk _ (C r * (C b * p)) : by simpa using this
  ... = ideal.quotient.mk _ (C (r * b) * p) : by simp [polynomial.C_mul]
end

/-- Key technical lemma: if mk(C (c) * X^i) = 0 in Wk k (i ≤ k) then c = 0. (degree argument) -/
lemma coeff_const_zero_of_mk_zero {k : ℕ} {i : ℕ} (hi : i ≤ k) (c : A) :
  (ideal.quotient.mk _ (C (c : A) * X ^ i) : Wk k) = 0 → c = 0 :=
begin
  intro h,
  have mem : (C (c : A) * X ^ i) ∈ (ideal.span { X ^ (k + 1) } : ideal (polynomial A)),
  { simpa [ideal.quotient.eq_zero_iff_mem] using h },
  rcases ideal.mem_span_singleton.1 mem with ⟨q, hq⟩,
  by_cases hc : c = 0,
  { exact hc },
  { have degL : degree (C (c : A) * X ^ i) = (i : with_bot ℕ),
    { simp [hc, degree_mul, degree_X_pow] },
    have degR_ge : degree (q * X ^ (k + 1)) ≥ (k + 1 : with_bot ℕ),
    { simp [degree_mul, degree_X_pow], apply with_bot.coe_le_coe.mpr, linarith },
    have : degree (C (c : A) * X ^ i) = degree (q * X ^ (k + 1)) := by simpa [hq] using congr_arg degree hq,
    linarith }
end

/-- Basis theorem: {1, X, ..., X^k} is a basis of Wk k as A-module. -/
theorem basis_Wk (k : ℕ) :
  is_basis A (λ (i : fin (k + 1)), (ideal.quotient.mk _ (X ^ (i : ℕ)) : Wk k)) :=
begin
  let b := λ (i : fin (k + 1)), (ideal.quotient.mk _ (X ^ (i : ℕ)) : Wk k),
  have lin_ind : linear_independent A b,
  { intros s hs,
    let p : polynomial A := ∑ i : fin (k + 1), (s i) • X ^ (i : ℕ),
    have hp : ideal.quotient.mk _ p = 0,
    { simpa [submodule.sum_smul] using hs },
    have mem : p ∈ (ideal.span { X ^ (k + 1) } : ideal (polynomial A)) := by simpa [ideal.quotient.eq_zero_iff_mem] using hp,
    have deg_le : degree p ≤ (k : with_bot ℕ),
    { apply polynomial.degree_sum_le,
      intros i _,
      simp [degree_X_pow],
      apply with_bot.coe_le_coe.mpr,
      exact le_refl _ },
    by_contra hpnz,
    obtain ⟨q, rfl⟩ := ideal.mem_span_singleton.1 mem,
    have q_nonzero : q ≠ 0,
    { intro qz, simp [qz] at mem, simp at mem, exact hpnz rfl },
    have deg_p : degree p = degree q + (k + 1) := by simp [polynomial.degree_mul, degree_X_pow],
    have : degree p ≥ (k + 1 : with_bot ℕ) := by { rw deg_p, apply with_bot.coe_le_coe.mpr, linarith },
    exact (not_le_of_gt this) deg_le },
  have span_all : submodule.span A (set.range b) = ⊤,
  { ext x,
    obtain ⟨p, rfl⟩ := ideal.quotient.mk_surjective x,
    rcases polynomial.div_mod_by_monic (X ^ (k + 1)) p with ⟨q, r, hr⟩,
    have : ideal.quotient.mk _ p = ideal.quotient.mk _ r := by simp [hr],
    let a := λ (i : fin (k + 1)), polynomial.coeff r (i : ℕ),
    have r_eq_sum : r = ∑ i : fin (k + 1), (a i) • X ^ (i : ℕ),
    { apply polynomial.eq_sum_range_of_degree_le hr.2 },
    have : x = ∑ i : fin (k + 1), (a i) • (ideal.quotient.mk _ (X ^ (i : ℕ)) : Wk k),
    { simp [r_eq_sum, this] },
    simpa using this },
  exact is_basis.mk lin_ind (by simpa using span_all)
end

/-- For k ≤ 3: if r annihilates the generators of N (i.e. r • mk(C b * X^j) = 0 for all j≥1 and all b),
    then rA = 0. This yields Ann(N) = Ann(A). -/
theorem annN_eq_annA_k_le_3 {k : ℕ} (hk : k ≤ 3) :
  ∀ (r : A),
    (∀ (j : fin k) (b : A), (r : A) • (ideal.quotient.mk _ (C (b : A) * X ^ (j + 1)) : Wk k) = 0) →
    ∀ b : A, r * b = 0 :=
begin
  intros r hr b,
  have h0 : (r : A) • (ideal.quotient.mk _ (C (b : A) * X ^ 1) : Wk k) = 0 := hr 0 b,
  have : (r : A) • (ideal.quotient.mk _ (C (b : A) * X ^ 1) : Wk k) =
         (ideal.quotient.mk _ (C (r * b : A) * X ^ 1) : Wk k),
  { exact (smul_mk_C_mul r b (X : polynomial A)).symm },
  rw this at h0,
  have : r * b = 0 := coeff_const_zero_of_mk_zero (by linarith) (r * b) h0,
  exact this
end

end Wk

end weil_examples
