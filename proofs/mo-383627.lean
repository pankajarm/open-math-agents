import OMAStatements.S_mo_383627
import Mathlib

namespace OMA.P383627

def R (a b c d : Bool) : Bool := (a || b || c || d) && !(xor a (xor b (xor c d)))

theorem count : Fintype.card {w : Fin 4 → Fin 4 //
    R (decide (w 0 ≠ 0)) (decide (w 1 ≠ 0)) (decide (w 2 ≠ 0)) (decide (w 3 ≠ 0)) = true} = 135 := by
  set_option maxRecDepth 100000 in decide

end OMA.P383627

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hF
  have h3 : ∀ x : F, x * x ^ 2 = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hF] at this
      rw [← this]; ring
  have h2 : (2 : F) = 0 := by
    have h4 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
    rw [hF] at h4
    have : (2 : F) * 2 = 0 := by rw [← h4]; norm_num
    exact mul_self_eq_zero.mp this
  have key : ∀ v : Fin 4 → F, (v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0) ↔
      OMA.P383627.R (decide (v 0 ≠ 0)) (decide (v 1 ≠ 0)) (decide (v 2 ≠ 0))
        (decide (v 3 ≠ 0)) = true := by
    intro v
    have hv : v ≠ 0 ↔ ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
      rw [Ne, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
        Fin.forall_fin_one]
      simp
    rw [hv, Fin.sum_univ_four, h3, h3, h3, h3]
    by_cases a : v 0 = 0 <;> by_cases b : v 1 = 0 <;> by_cases c : v 2 = 0 <;>
      by_cases d : v 3 = 0 <;> simp [a, b, c, d, OMA.P383627.R, one_add_one_eq_two, h2]
  let e0 : F ≃ Fin 4 := Fintype.equivFinOfCardEq hF
  let e : F ≃ Fin 4 := e0.trans (Equiv.swap (e0 0) 0)
  have he : ∀ x : F, e x ≠ 0 ↔ x ≠ 0 := by
    have h0 : e 0 = 0 := by simp [e]
    intro x
    rw [← h0, e.injective.ne_iff]
  rw [show 45 * 3 = 135 from rfl, ← OMA.P383627.count]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) e) ?_)
  intro v
  rw [key]
  simp [he]
