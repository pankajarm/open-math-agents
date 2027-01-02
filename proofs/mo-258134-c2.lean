import OMAStatements.S_mo_258134_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_258134_c2

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem small_step (a d : K) (ha : 0 < a) :
    ∃ δ : K, 0 < δ ∧ ∀ t : K, 0 ≤ t → t < δ → t*d < a := by
  by_cases hd : 0 < d
  · refine ⟨a/d, div_pos ha hd, ?_⟩
    intro t _ ht
    have h := mul_lt_mul_of_pos_right ht hd
    rwa [div_mul_cancel₀ _ hd.ne'] at h
  · exact ⟨1,one_pos,fun t ht _ =>
      lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hd)) ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_258134_c2.main := by
  intro K _ _ _ a f
  refine ⟨?_,?_,?_⟩
  · intro u
    constructor
    · rintro ⟨ha,hu⟩
      rcases le_total a f with h | h
      · rw [max_eq_right h]
        nlinarith [hu f h]
      · rw [max_eq_left h]
        nlinarith [hu a le_rfl]
    · rintro rfl
      refine ⟨le_max_left _ _,?_⟩
      intro v hv
      rcases le_total a f with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h]
        exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)
  · intro q h
    rcases lt_trichotomy a f with e | e | e
    · obtain ⟨δ,hδ,hs⟩ := small_step (f-a) (q-h) (sub_pos.mpr e)
      refine ⟨δ,hδ,?_⟩
      intro t ht he
      have hle : a+t*q ≤ f+t*h := by linarith [hs t ht he]
      simp [max_eq_right hle,max_eq_right e.le,slope,e]
    · subst f
      refine ⟨1,one_pos,?_⟩
      intro t ht _
      rcases le_total q h with e | e
      · have hle : a+t*q ≤ a+t*h := by nlinarith
        simp [slope,max_eq_right e,max_eq_right hle]
      · have hle : a+t*h ≤ a+t*q := by nlinarith
        simp [slope,max_eq_left e,max_eq_left hle]
    · obtain ⟨δ,hδ,hs⟩ := small_step (a-f) (h-q) (sub_pos.mpr e)
      refine ⟨δ,hδ,?_⟩
      intro t ht he
      have hle : f+t*h ≤ a+t*q := by linarith [hs t ht he]
      simp [max_eq_left hle,max_eq_left e.le,slope,e,not_lt.mpr e.le]
  · constructor
    · intro h e
      subst f
      have bad := h 1 0 0 1
      simp [slope] at bad
    · intro h q x r k
      rcases lt_or_gt_of_ne h with e | e
      · simp [slope,e]
      · simp [slope,e,not_lt.mpr e.le]
