import OMAStatements.S_mo_439662
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_439662 in
theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  have hd0 : drift 0 = 0 := by simp [drift]
  have hodd : ∀ x, drift (-x) = -drift x := by
    intro x
    unfold drift
    rcases lt_trichotomy x 0 with h | h | h
    · have h1 : 0 < -x := by linarith
      have h2 : ¬ (0 < x) := by linarith
      simp [h1, h2, h]
    · subst h; simp
    · have h1 : ¬ (0 < -x) := by linarith
      have h2 : -x < 0 := by linarith
      simp [h1, h2, h]
  have hpos : ∀ c t, HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
    intro c t
    rcases lt_trichotomy t c with h | h | h
    · have hv : peanoPos c t = 0 := by simp [peanoPos, h.le]
      rw [hv, hd0]
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [peanoPos, le_of_lt (show s < c from hs)]
    · subst h
      have hv : peanoPos t t = 0 := by simp [peanoPos]
      rw [hv, hd0]
      have h1 : HasDerivWithinAt (peanoPos t) 0 (Set.Iic t) t := by
        apply (hasDerivWithinAt_const t (Set.Iic t) (0:ℝ)).congr
        · intro s hs; simp [peanoPos, Set.mem_Iic.mp hs]
        · simp [peanoPos]
      have h2 : HasDerivWithinAt (peanoPos t) 0 (Set.Ici t) t := by
        have : HasDerivAt (fun s => (s - t)^2) 0 t := by
          have h := HasDerivAt.pow (HasDerivAt.sub_const t (hasDerivAt_id' t)) 2
          exact HasDerivAt.congr_deriv h (by simp)
        apply this.hasDerivWithinAt.congr
        · intro s hs
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with h | h
          · subst h; simp [peanoPos]
          · simp [peanoPos, not_le.mpr h]
        · simp [peanoPos]
      have := h1.union h2
      rw [Set.Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem
    · have hv : peanoPos c t = (t - c)^2 := by simp [peanoPos, not_le.mpr h]
      have hdv : drift ((t - c)^2) = 2 * (t - c) := by
        have : 0 < (t - c)^2 := pow_pos (by linarith) 2
        simp [drift, this, Real.sqrt_sq (by linarith : 0 ≤ t - c)]
      rw [hv, hdv]
      have hd : HasDerivAt (fun s => (s - c)^2) (2 * (t - c)) t := by
        have h := HasDerivAt.pow (HasDerivAt.sub_const c (hasDerivAt_id' t)) 2
        exact HasDerivAt.congr_deriv h (by simp)
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [peanoPos, not_le.mpr (show c < s from hs)]
  refine ⟨fun t => ?_, fun c hc => ⟨?_, ?_, hpos c, fun t => ?_⟩, ?_, ?_⟩
  · rw [hd0]; exact hasDerivAt_const t 0
  · simp [peanoPos, hc]
  · simp [peanoNeg, peanoPos, hc]
  · have h := HasDerivAt.neg (hpos c t)
    have e : peanoNeg c t = -peanoPos c t := rfl
    rw [e, hodd]
    exact h
  · intro c₁ c₂ h₁ h₂ hne heq
    rcases lt_or_gt_of_ne hne with h | h
    · have e1 : peanoPos c₁ c₂ = (c₂ - c₁)^2 := by simp [peanoPos, not_le.mpr h]
      have e2 : peanoPos c₂ c₂ = 0 := by simp [peanoPos]
      have := congrFun heq c₂
      rw [e1, e2] at this
      have : 0 < (c₂ - c₁)^2 := pow_pos (by linarith) 2
      linarith
    · have e1 : peanoPos c₂ c₁ = (c₁ - c₂)^2 := by simp [peanoPos, not_le.mpr h]
      have e2 : peanoPos c₁ c₁ = 0 := by simp [peanoPos]
      have := congrFun heq c₁
      rw [e1, e2] at this
      have : 0 < (c₁ - c₂)^2 := pow_pos (by linarith) 2
      linarith
  · intro c₁ c₂ h₁ h₂ heq
    have ht1 : c₁ < max c₁ c₂ + 1 := by linarith [le_max_left c₁ c₂]
    have ht2 : c₂ < max c₁ c₂ + 1 := by linarith [le_max_right c₁ c₂]
    have e1 : peanoPos c₁ (max c₁ c₂ + 1) = (max c₁ c₂ + 1 - c₁)^2 := by
      simp [peanoPos, not_le.mpr ht1]
    have e2 : peanoNeg c₂ (max c₁ c₂ + 1) = -(max c₁ c₂ + 1 - c₂)^2 := by
      simp [peanoNeg, peanoPos, not_le.mpr ht2]
    have := congrFun heq (max c₁ c₂ + 1)
    rw [e1, e2] at this
    have : 0 < (max c₁ c₂ + 1 - c₁)^2 := pow_pos (by linarith) 2
    have : 0 ≤ (max c₁ c₂ + 1 - c₂)^2 := sq_nonneg _
    linarith
