import OMAStatements.S_arxiv_1912_10365
import Mathlib

namespace OMA.W292

open Polynomial OMA.S_arxiv_1912_10365

noncomputable def vv : Polynomial (ZMod 2) := X ^ 2 + X + 1

lemma vv_deg : vv.natDegree = 2 := by
  unfold vv; compute_degree!

lemma vv_monic : vv.Monic := by
  unfold vv; monicity!

lemma vv_irr : Irreducible vv := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [vv_deg]; decide
  · intro x hx
    have hx2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hx2 x with rfl | rfl
    · simp [vv] at hx
    · simp [vv, IsRoot] at hx
      have : (1 : ZMod 2) + 1 + 1 = 1 := by decide
      rw [this] at hx
      exact one_ne_zero hx

lemma mod_big (h n : ℕ) (hh : 2 ≤ h) : 3 ≤ modulus 2 (2 ^ 1) h n := by
  unfold modulus
  have h1 : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : 3 ≤ (2 ^ 1) ^ h - 1 := by simp only [pow_one]; omega
  calc 3 = 3 * 1 := by norm_num
    _ ≤ ((2 ^ 1) ^ h - 1) * 2 ^ n := Nat.mul_le_mul h3 h2

def zeroExp (h : ℕ) (hh : 2 ≤ h) : AdicExponent 2 (2 ^ 1) h where
  rep := fun _ => 0
  reduced := fun n => by have := mod_big h n hh; omega
  compatible := fun n => by simp

def oneExp (h : ℕ) (hh : 2 ≤ h) : AdicExponent 2 (2 ^ 1) h where
  rep := fun _ => 1
  reduced := fun n => by have := mod_big h n hh; omega
  compatible := fun n => Nat.mod_eq_of_lt (by have := mod_big h n hh; omega)

lemma two_le : 2 ≤ vv.natDegree := by rw [vv_deg]

noncomputable def ss : Fin 2 → AdicExponent 2 (2 ^ 1) vv.natDegree :=
  ![zeroExp _ two_le, oneExp _ two_le]

lemma ops0 : ordinaryPowerSum (ZMod 2) 0 1 = 0 := by
  unfold ordinaryPowerSum
  simp
  exact CharTwo.two_eq_zero

lemma ops10 : ordinaryPowerSum (ZMod 2) 1 0 = 1 := by
  unfold ordinaryPowerSum
  simp

lemma ops1 : ordinaryPowerSum (ZMod 2) 1 1 = 1 := by
  unfold ordinaryPowerSum
  simp
  rw [Finset.sum_add_distrib, ← map_sum]
  have h1 : ∑ x : Fin 1 → ZMod 2, x 0 = 1 := by decide
  rw [h1]
  simp
  exact CharTwo.two_eq_zero

lemma iv0 : integerValue vv [0, 1] = 0 := by
  unfold integerValue
  simp only [List.headD_cons, vv_deg]
  simp [nestedSum, Finset.sum_range_succ, powerSum, vv_deg, ops0, ops1]
  right
  rw [ops10]
  exact CharTwo.add_self_eq_zero 1

lemma not_neg0 (m : ℕ) : ¬ isNegativeInteger (ss 0) m := by
  rintro ⟨hm, h⟩
  have h1 := h m
  have h2 : m < modulus 2 (2 ^ 1) vv.natDegree m := by
    rw [vv_deg]; unfold modulus
    have := Nat.lt_two_pow_self (n := m)
    simp only [pow_one]
    norm_num
    omega
  rw [Nat.mod_eq_of_lt h2] at h1
  simp [ss, zeroExp] at h1
  omega

lemma not_above (m b : ℕ) (hb : b ≤ 1) : ¬ aboveDigitBound 2 1 m b vv.natDegree := by
  rintro ⟨j, hj, h⟩
  rw [vv_deg] at h
  simp at h
  omega

end OMA.W292

open OMA.W292 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_10365.main) := by
  intro H
  have key := H (ZMod 2) 2 1 Nat.prime_two (by norm_num) (by simp) vv vv_monic vv_irr 2
    (by norm_num) ss
  have hL : OMA.S_arxiv_1912_10365.vanishes vv ss := by
    intro k
    refine ⟨0, fun n _ => ?_⟩
    have : (List.ofFn fun i => (ss i).rep n) = [0, 1] := by
      simp [ss, zeroExp, oneExp]
    rw [this, iv0]
    exact dvd_zero _
  rcases key.mp hL with ⟨_, h | h⟩ | ⟨h, _⟩
  · rcases h with ⟨i, m, hneg, hab⟩
    fin_cases i
    · exact not_above m 1 (by norm_num) hab
    · exact not_above m 0 (by norm_num) hab
  · rcases h with ⟨i, j, mi, mj, hji, hi, hj, _, _, _⟩
    fin_cases i <;> fin_cases j
    · simp at hji
    · simp at hji
    · exact not_neg0 mj hj
    · simp at hji
  · omega
