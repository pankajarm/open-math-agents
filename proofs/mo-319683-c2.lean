import OMAStatements.S_mo_319683_c2

open Filter Submodule
open scoped Topology RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_319683_c2.main := by
  intro H _ _ _ e he
  refine ⟨fun x y => ⟨IsometryEquiv.addRight (y-x),?_⟩,fun _ _ h => IsometryEquiv.ext h,?_⟩
  · change x + (y-x) = y
    exact add_sub_cancel _ _
  let s (n : ℕ) := ((ℝ ∙ e n)ᗮ).reflection.toIsometryEquiv
  have neg (n : ℕ) : s n (e n) = - e n := reflection_orthogonalComplement_singleton_eq_neg (e n)
  have neq (n : ℕ) : -e n ≠ e n := by
    intro h
    have hz : (2:ℝ) • e n = 0 := by rw [two_smul]; exact (show e n + e n = 0 by simpa only [h] using neg_add_cancel (e n))
    exact he.ne_zero n ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
  have each (n : ℕ) : s n ≠ 1 ∧ s n * s n = 1 := by
    constructor
    · intro h
      exact neq n ((neg n).symm.trans (by rw [h]; rfl))
    · exact IsometryEquiv.ext (fun x => reflection_reflection _ x)
  have lim : Tendsto (fun n x => s n x) atTop (𝓝 (id : H → H)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    have hl : Tendsto (fun n => ‖⟪e n,x⟫‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs] using (he.inner_products_summable x).tendsto_atTop_zero.sqrt
    have hv : Tendsto (fun n => ⟪e n,x⟫ • e n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [norm_smul,he.norm_eq_one] using hl
    change Tendsto (fun n => (ℝ ∙ e n)ᗮ.reflection x) atTop (𝓝 x)
    simpa [reflection_orthogonal_apply,reflection_singleton_apply,he.norm_eq_one,two_smul]
      using ((hv.add hv).sub (tendsto_const_nhds (x := x))).neg
  refine ⟨s,?_,each,lim,?_⟩
  · intro n m h
    by_contra ne
    apply neq n
    rw [← neg n,h]
    change (ℝ ∙ e m)ᗮ.reflection (e n) = e n
    simp [reflection_orthogonal_apply,reflection_singleton_apply,he.2 (Ne.symm ne)]
  · intro U hU
    obtain ⟨n,hn⟩ := (lim.eventually hU).exists
    exact ⟨s n,(each n).1,(each n).2,hn⟩
