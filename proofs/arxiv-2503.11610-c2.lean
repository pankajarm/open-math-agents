import OMAStatements.S_arxiv_2503_11610_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_2503_11610_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11610_c2.main := by
  intro F _ _ d hd
  have hz : (0:F)^d = 0 := zero_pow hd.ne'
  have existsLift : ∀ x y u t : F, (∃ q, liftWall d x y u t q) ↔ x*y = t^d*u := by
    intro x y u t
    constructor
    · rintro ⟨_|q,h⟩
      · simp [h.1,h.2]
      · rw [h.1,h.2]
        ring
    · intro h
      by_cases hx : x = 0
      · by_cases ht : t = 0
        · exact ⟨none,hx,by rw [ht,hz]⟩
        have ht' := pow_ne_zero d ht
        have hu : u = 0 := (mul_eq_zero.mp (by rw [← h,hx,zero_mul] : t^d*u = 0)).resolve_left ht'
        exact ⟨some (y/t^d),by simp [hu,hx],by field_simp⟩
      exact ⟨some (u/x),by field_simp,by field_simp; linear_combination h⟩
  have chart : ∀ x y u t p : F, liftWall d x y u t (other p) ↔ x = u*p ∧ p*y = t^d := by
    intro x y u t p
    by_cases hp : p = 0
    · subst p
      simp only [other,if_true,liftWall,mul_zero,zero_mul]
      exact and_congr_right (fun _ => eq_comm)
    simp only [other,if_neg hp,liftWall,← div_eq_mul_inv,eq_div_iff hp]
    constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h.symm,by rw [mul_comm]; exact k⟩
  refine ⟨existsLift,?_,?_,chart,?_,?_⟩
  · intro x y u t h regular
    obtain ⟨q,hq⟩ := (existsLift x y u t).2 h
    have excl : x = 0 → t^d = 0 → ∀ z, ¬liftWall d x y u t (some z) := by
      intro hx ht z hz'
      have hu : u = 0 := by rw [hz'.1,hx,zero_mul]
      have hy : y = 0 := by rw [hz'.2,ht,zero_mul]
      have ht' : t = 0 := by
        by_contra k
        exact pow_ne_zero d k ht
      simp [hx,hy,hu,ht'] at regular
    refine ⟨q,hq,?_⟩
    intro w hw
    cases w <;> cases q
    · rfl
    · exact False.elim (excl hw.1 hw.2 _ hq)
    · exact False.elim (excl hq.1 hq.2 _ hw)
    · apply congrArg some
      by_cases hx : x = 0
      · have ht : t^d ≠ 0 := fun ht => excl hx ht _ hw
        exact mul_left_cancel₀ ht (hw.2.symm.trans hq.2)
      exact mul_left_cancel₀ hx (hw.1.symm.trans hq.1)
  · intro q
    cases q <;> simp [liftWall,hz]
  · intro x y u p
    rw [chart,hz,mul_eq_zero]
  · intro x p q dx ex dq eq hp
    linear_combination (-p*(dx*eq-ex*dq))*hp
