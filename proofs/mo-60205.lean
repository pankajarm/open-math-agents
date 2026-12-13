import OMAStatements.S_mo_60205
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_60205.main := by
  refine ⟨fun r => ⟨⟨?_, ?_⟩, ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [OMA.S_mo_60205.tubeToPlane, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hc := (Real.cosh_pos r).ne'
    rw [Prod.mk.injEq]
    exact ⟨mul_left_cancel₀ hc h1, h2⟩
  · rintro ⟨u, v⟩
    refine ⟨(u / Real.cosh r, v), ?_⟩
    have hc := (Real.cosh_pos r).ne'
    simp only [OMA.S_mo_60205.tubeToPlane, Prod.mk.injEq]
    exact ⟨mul_div_cancel₀ u hc, trivial⟩
  · intro vt vz
    simp only [OMA.S_mo_60205.euclidMetric, OMA.S_mo_60205.fermiMetric, OMA.S_mo_60205.tubeToPlane]
    ring
  · have h : HasDerivAt (fun ρ => Real.cosh ρ ^ 2)
        ((2 : ℕ) * Real.cosh r ^ (2 - 1) * Real.sinh r) r :=
      (Real.hasDerivAt_cosh r).fun_pow 2
    refine h.congr_deriv ?_
    norm_num
  · have h1 := Real.cosh_pos r
    have h2 := Real.sinh_pos_iff.mpr hr
    positivity
