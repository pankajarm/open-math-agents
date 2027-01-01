import OMAStatements.S_mo_258891_c2
import Mathlib

namespace W0_258891

open OMA.S_mo_258891_c2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
lemma char_ne_two (h : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := by
  intro h2
  have := (FiniteField.even_card_iff_char_two).mp h2
  omega

lemma chi_neg_one (h : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 := by
  rw [quadraticChar_neg_one (char_ne_two h)]
  exact ZMod.χ₄_nat_one_mod_four h

lemma chi_swap (h : Fintype.card F % 4 = 1) (a b : F) :
    quadraticChar F (a - b) = quadraticChar F (b - a) := by
  have : a - b = (-1) * (b - a) := by ring
  rw [this, map_mul, chi_neg_one h, one_mul]

lemma col_sum (h : Fintype.card F % 4 = 1) (b : F) : ∑ a, quadraticChar F (a - b) = 0 := by
  have := quadraticChar_sum_zero (char_ne_two h)
  rw [← this]
  exact Fintype.sum_equiv (Equiv.subRight b) _ _ (fun _ => rfl)

lemma shift_sum (h : Fintype.card F % 4 = 1) {c : F} (hc : c ≠ 0) :
    ∑ y, quadraticChar F (y + c) * quadraticChar F y = -1 := by
  have hbij : Function.Bijective (fun y : F => 1 + c * y⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro y w hyw
    simp only [add_right_inj] at hyw
    have := mul_left_cancel₀ hc hyw
    exact inv_inj.mp this
  have hsum : ∑ y, quadraticChar F (1 + c * y⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero (char_ne_two h)]
    exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
  have hpt : ∀ y, quadraticChar F (y + c) * quadraticChar F y =
      quadraticChar F (1 + c * y⁻¹) - if y = 0 then 1 else 0 := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · rw [if_neg hy, sub_zero, ← map_mul]
      have : (y + c) * y = y ^ 2 * (1 + c * y⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hy, one_mul]
  rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_sub_distrib, hsum]
  simp

lemma sq_entry (h : Fintype.card F % 4 = 1) (a b : F) :
    ((chiMatrix F) * (chiMatrix F)) a b =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  simp only [chiMatrix, Matrix.mul_apply, Matrix.of_apply]
  have e1 : ∀ x, quadraticChar F (a - x) * quadraticChar F (x - b) =
      quadraticChar F ((x - b) + (b - a)) * quadraticChar F (x - b) := by
    intro x; rw [chi_swap h a x]; ring_nf
  rw [Finset.sum_congr rfl (fun x _ => e1 x)]
  have e2 : ∑ x, quadraticChar F ((x - b) + (b - a)) * quadraticChar F (x - b) =
      ∑ y, quadraticChar F (y + (b - a)) * quadraticChar F y :=
    Fintype.sum_equiv (Equiv.subRight b) _ (fun y => quadraticChar F (y + (b - a)) * quadraticChar F y)
      (fun _ => rfl)
  rw [e2]
  split_ifs with hab
  · subst hab
    simp only [sub_self, add_zero]
    have : ∀ y : F, quadraticChar F y * quadraticChar F y = if y = 0 then 0 else 1 := by
      intro y
      split_ifs with hy
      · simp [hy]
      · rw [← sq, quadraticChar_sq_one hy]
    rw [Finset.sum_congr rfl (fun y _ => this y)]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    push_cast [this]
    ring
  · exact shift_sum h (sub_ne_zero.mpr (Ne.symm hab))

/-- The all-ones matrix. -/
def J (F : Type) [Fintype F] : Matrix F F ℤ := Matrix.of fun _ _ => 1

lemma sq_eq (h : Fintype.card F % 4 = 1) :
    chiMatrix F * chiMatrix F = (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - J F := by
  ext a b
  rw [sq_entry h, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp [J]
  · simp [J, hab]

lemma J_mul (h : Fintype.card F % 4 = 1) : J F * chiMatrix F = 0 := by
  ext a b
  simp only [J, chiMatrix, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
  exact col_sum h b

lemma odd_pow (h : Fintype.card F % 4 = 1) (m : ℕ) :
    chiMatrix F ^ (2 * m + 1) = (Fintype.card F : ℤ) ^ m • chiMatrix F := by
  induction m with
  | zero => simp
  | succ n ih =>
    have : 2 * (n + 1) + 1 = 2 + (2 * n + 1) := by ring
    rw [this, pow_add, ih, sq, sq_eq h, Matrix.mul_smul, Matrix.sub_mul, J_mul h, sub_zero,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ, mul_comm]

lemma even_pow (h : Fintype.card F % 4 = 1) (m : ℕ) :
    chiMatrix F ^ (2 * m + 2) = (Fintype.card F : ℤ) ^ m • (chiMatrix F * chiMatrix F) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, pow_succ, odd_pow h, Matrix.smul_mul]

end W0_258891

theorem OMA.solution : type_of% @OMA.S_mo_258891_c2.main := by
  intro F _ _ _ h m a b
  refine ⟨?_, ?_⟩
  · rw [W0_258891.odd_pow h]
    simp [OMA.S_mo_258891_c2.chiMatrix]
  · rw [W0_258891.even_pow h, Matrix.smul_apply, W0_258891.sq_entry h]
    split_ifs <;> simp <;> ring
