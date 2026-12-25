import OMAStatements.S_mo_88468
import Mathlib

namespace OMA_H_S

lemma slope {p : ℕ} [Fact p.Prime] (a α β : ℚ_[p]) (h : α + β = a) (ha : ‖a‖ = 1) (hb : ‖β‖ < 1) : ‖α‖ = 1 := by
  have e : α = a + -β := by rw [← h]; ring
  have hne : ‖a‖ ≠ ‖-β‖ := by rw [norm_neg, ha]; exact ne_of_gt hb
  rw [e, Padic.add_eq_max_of_ne hne, norm_neg, ha]
  exact max_eq_left hb.le

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_88468.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K G _ _ ρ ⟨P, hP⟩ g h
    have hc : (P⁻¹ * ρ g * P) * (P⁻¹ * ρ h * P) = (P⁻¹ * ρ h * P) * (P⁻¹ * ρ g * P) := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul (P⁻¹ * ρ h * P)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, (hP g).1, (hP g).2, (hP h).1, (hP h).2] <;> ring
    have e : ∀ x y : Matrix.GeneralLinearGroup (Fin 2) K, (P⁻¹ * x * P) * (P⁻¹ * y * P) = P⁻¹ * (x * y) * P := by
      intro x y; group
    rw [e, e] at hc
    exact mul_left_cancel (mul_right_cancel hc)
  · intro K _ α β hab B hB
    have h1 := congrFun (congrFun hB 0) 1
    have h2 := congrFun (congrFun hB 1) 0
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1 h2
    constructor
    · have : B 0 1 * (β - α) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab.symm)
    · have : B 1 0 * (α - β) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
  · intro p m hp
    refine ⟨fun X => by rw [pow_mul']; ring, ?_⟩
    have : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp) m
    omega
  · intro p k _ hk a d α β hs hm ha hd
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hd1 : ‖d‖ < 1 := by
      rw [hd]
      exact zpow_lt_one_of_neg₀ hp (by omega)
    have hprod : ‖α‖ * ‖β‖ = ‖d‖ := by rw [← norm_mul, hm]
    have : ‖α‖ < 1 ∨ ‖β‖ < 1 := by
      by_contra hc
      push Not at hc
      have := one_le_mul_of_one_le_of_one_le hc.1 hc.2
      linarith
    rcases this with h | h
    · have hb := OMA_H_S.slope a β α (by rw [add_comm]; exact hs) ha h
      right
      refine ⟨hb, ?_⟩
      rw [← hd, ← hprod, hb, mul_one]
    · have hb := OMA_H_S.slope a α β hs ha h
      left
      refine ⟨hb, ?_⟩
      rw [← hd, ← hprod, hb, one_mul]
