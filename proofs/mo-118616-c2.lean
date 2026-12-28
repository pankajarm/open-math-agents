import OMAStatements.S_mo_118616_c2
import Mathlib.Tactic

namespace WC118616

open OMA.S_mo_118616_c2

abbrev D := DihedralGroup 0

def R (i : ℤ) : D := DihedralGroup.r i
def S (i : ℤ) : D := DihedralGroup.sr i

def fR (i : ℤ) : ℂ := if (0:ℤ) ≤ i then 1 else 0
def fS (i : ℤ) : ℂ := if i ≤ (0:ℤ) then 1 else 0

def f : D → ℂ
  | DihedralGroup.r i => fR i
  | DihedralGroup.sr i => fS i

lemma f_R (i : ℤ) : f (R i) = if (0:ℤ) ≤ i then 1 else 0 := rfl
lemma f_S (i : ℤ) : f (S i) = if i ≤ (0:ℤ) then 1 else 0 := rfl
lemma RR (i j : ℤ) : R i * R j = R (i + j) := rfl
lemma RS (i j : ℤ) : R i * S j = S (j - i) := rfl
lemma SR (i j : ℤ) : S i * R j = S (i + j) := rfl
lemma SS (i j : ℤ) : S i * S j = R (j - i) := rfl

lemma cases (x : D) : (∃ i, x = R i) ∨ (∃ i, x = S i) := by
  cases x with
  | r i => exact Or.inl ⟨i, rfl⟩
  | sr i => exact Or.inr ⟨i, rfl⟩

lemma right_ok (g : D) : Memℓp (rightReg g f - f) 2 := by
  apply memℓp_gen
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := cases g
  all_goals
    apply summable_of_ne_finset_zero
      (s := (Finset.Icc (-|j|) |j|).image R ∪ (Finset.Icc (-|j|) |j|).image S)
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and] at hx
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := cases x
    · have h1 : ¬(-|j| ≤ i ∧ i ≤ |j|) := fun hh => hx.1 i hh rfl
      simp only [Pi.sub_apply, rightReg, RR, RS, SR, SS, f_R, f_S, fR, fS]
      split_ifs <;> first | (exfalso; cases abs_cases j <;> omega) | simp
    · have h1 : ¬(-|j| ≤ i ∧ i ≤ |j|) := fun hh => hx.2 i hh rfl
      simp only [Pi.sub_apply, rightReg, RR, RS, SR, SS, f_R, f_S, fR, fS]
      split_ifs <;> first | (exfalso; cases abs_cases j <;> omega) | simp

lemma R_inj : Function.Injective R := by
  intro a b h
  exact DihedralGroup.r.inj h

lemma left_bad : ¬ Memℓp (leftReg (S 0) f - f) 2 := by
  intro h
  have h2 := (memℓp_gen_iff (by norm_num)).1 h
  have h3 := h2.comp_injective R_inj
  have h4 := h3.comp_injective (i := fun n : ℕ => ((n : ℤ) + 1)) (by intro a b hab; simpa using hab)
  have h5 := h4.tendsto_atTop_zero
  have h6 : ∀ n : ℕ, (((fun i => ‖(leftReg (S 0) f - f) i‖ ^ ENNReal.toReal 2) ∘ R) ∘
      fun n : ℕ => (n:ℤ) + 1) n = 1 := by
    intro n
    have e : (S 0)⁻¹ * R ((n:ℤ) + 1) = S ((n:ℤ) + 1) := by
      rw [inv_mul_eq_iff_eq_mul, SS]; congr 1
    simp only [Function.comp, Pi.sub_apply, leftReg, e, f_R, f_S, fR, fS]
    have a1 : ¬ ((n:ℤ) + 1 ≤ 0) := by omega
    have a2 : (0:ℤ) ≤ (n:ℤ) + 1 := by omega
    simp [a1, a2]
  have h7 := h5.congr h6
  have := tendsto_nhds_unique h7 tendsto_const_nhds
  norm_num at this

end WC118616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118616_c2.main) := by
  intro h
  exact WC118616.left_bad (h WC118616.D WC118616.f WC118616.right_ok _)
