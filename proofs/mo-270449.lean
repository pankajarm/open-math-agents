import OMAStatements.S_mo_270449
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_270449.main := by
  intro TP TF V _ _ _ _ _ _ RP RF X Y v hX hY hXY
  open OMA.S_mo_270449 in
  have hprod : prodAreaSq X Y = 1 := by
    simp only [prodAreaSq, hX, hY, hXY]; norm_num
  simp only [OMA.S_mo_270449.prodInner] at hX hY hXY
  have ha := real_inner_self_nonneg (x := X.1)
  have hb := real_inner_self_nonneg (x := X.2)
  have hc := real_inner_self_nonneg (x := Y.1)
  have hd := real_inner_self_nonneg (x := Y.2)
  have cs1 := real_inner_mul_inner_self_le X.1 Y.1
  have cs2 := real_inner_mul_inner_self_le X.2 Y.2
  have hassoc : OMA.S_mo_270449.assocSecCurv RP RF X Y v =
      RP X.1 Y.1 + RF X.2 Y.2 + (3 / 4 : ℝ) * ‖v‖ ^ 2 := by
    rw [OMA.S_mo_270449.assocSecCurv, hprod, div_one]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_270449.areaSq; nlinarith
  · unfold OMA.S_mo_270449.areaSq; nlinarith
  · unfold OMA.S_mo_270449.areaSq; nlinarith
  · unfold OMA.S_mo_270449.areaSq; nlinarith
  · intro h1 h2
    rw [hassoc, OMA.S_mo_270449.secCurv, OMA.S_mo_270449.secCurv, mul_div_cancel₀ _ h1,
      mul_div_cancel₀ _ h2]
  · intro hF h1
    rw [hassoc, OMA.S_mo_270449.secCurv, mul_div_cancel₀ _ h1, hF, add_zero]
    refine ⟨rfl, ?_⟩
    have := sq_nonneg ‖v‖
    linarith
  · intro hx2 hy2 hR
    have hA : OMA.S_mo_270449.areaSq X.1 Y.1 = 1 := by
      simp only [hx2, hy2] at hX hY hXY
      simp only [inner_zero_left, add_zero] at hX hY hXY
      simp only [OMA.S_mo_270449.areaSq, hX, hY, hXY]; norm_num
    rw [hassoc, OMA.S_mo_270449.secCurv, hA, div_one, hx2, hy2, hR, add_zero]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · have := sq_nonneg ‖v‖
      linarith
    · constructor
      · intro h hv
        rw [hv, norm_zero] at h
        simp at h
      · intro hv
        have : 0 < ‖v‖ := norm_pos_iff.2 hv
        nlinarith
