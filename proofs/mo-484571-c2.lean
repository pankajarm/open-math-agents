import OMAStatements.S_mo_484571_c2
import Mathlib

namespace PowSum484571

open OMA.S_mo_484571_c2

/-- Residue of the power sum, as a function of the exponent. -/
def R (e : ℕ) : ℕ := (∑ n ∈ Finset.Icc 1 24, n ^ e % 4900) % 4900

lemma S_mod (e : ℕ) : S e % 4900 = R e := by
  unfold S R
  exact Finset.sum_nat_mod _ _ _

lemma pow422 : ∀ n < 25, n ^ 422 % 4900 = n ^ 2 % 4900 := by decide

lemma term_period (n e : ℕ) (hn : n < 25) :
    n ^ (e + 2 + 420) % 4900 = n ^ (e + 2) % 4900 := by
  have h1 : n ^ (e + 2 + 420) = n ^ e * n ^ 422 := by
    rw [← pow_add]
  have h2 : n ^ (e + 2) = n ^ e * n ^ 2 := by rw [← pow_add]
  rw [h1, h2, Nat.mul_mod, pow422 n hn, ← Nat.mul_mod]

lemma R_period (e : ℕ) : R (e + 2 + 420) = R (e + 2) := by
  unfold R
  refine congrArg (· % 4900) (Finset.sum_congr rfl ?_)
  intro n hn
  have : n < 25 := by
    have := (Finset.mem_Icc.mp hn).2; omega
  exact term_period n e this

lemma R_shift (i q : ℕ) : R (2 * (i + 210 * q) + 2) = R (2 * i + 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have : 2 * (i + 210 * (q + 1)) + 2 = 2 * (i + 210 * q) + 2 + 420 := by ring
    rw [this, R_period, ih]

set_option maxRecDepth 100000 in
lemma table : ∀ i < 210, (R (2 * i + 2) = 0 ↔ Nat.Coprime (i + 1) 6) := by decide

lemma coprime_mod (j : ℕ) : Nat.Coprime (j + 1) 6 ↔ Nat.Coprime (j % 210 + 1) 6 := by
  have h : (j + 1) % 6 = (j % 210 + 1) % 6 := by omega
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]

end PowSum484571

theorem OMA.solution : type_of% @OMA.S_mo_484571_c2.main := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdvd : 70 ^ 2 ∣ OMA.S_mo_484571_c2.S (2 * (j + 1)) ↔
      PowSum484571.R (2 * j + 2) = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, show (70 : ℕ) ^ 2 = 4900 by norm_num, PowSum484571.S_mod,
      show 2 * (j + 1) = 2 * j + 2 by ring]
  have hs := PowSum484571.R_shift (j % 210) (j / 210)
  rw [Nat.mod_add_div] at hs
  rw [hdvd, hs, PowSum484571.table _ (Nat.mod_lt _ (by norm_num)), ← PowSum484571.coprime_mod]
