import OMAStatements.S_mo_233663_c2

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_233663_c2.main := by
  intro E _ _ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let F : C(((E →L[ℂ] E) × E) × ℂ, E) :=
    ⟨fun t => exp (t.2 • t.1.1) t.1.2, by
      exact (exp_continuous.comp (continuous_snd.smul continuous_fst.fst)).clm_apply
        continuous_fst.snd⟩
  refine ⟨F.curry, ?_⟩
  intro A v
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · change exp ((0 : ℂ) • A) v = v
    simp
  · intro z
    change HasDerivAt (fun w : ℂ => exp (w • A) v) (A (exp (z • A) v)) z
    simpa only [mul_apply_eq_comp, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const' A z).clm_apply (hasDerivAt_const z v)
  · intro y h₀ hy
    let u := fun z : ℂ => exp (z • (-A)) (y z)
    have du (z : ℂ) : HasDerivAt u 0 z := by
      simpa only [u, mul_apply_eq_comp, neg_apply, map_neg,
        neg_add_cancel] using (hasDerivAt_exp_smul_const (-A) z).clm_apply (hy z)
    funext z
    have heq := is_const_of_deriv_eq_zero (f := u)
      (fun w => (du w).differentiableAt) (fun w => (du w).deriv) z 0
    have hv : exp (-(z • A)) (y z) = v := by simpa [u, h₀] using heq
    change y z = exp (z • A) v
    rw [← hv, ← mul_apply_eq_comp,
        ← exp_add_of_commute (Commute.refl (z • A)).neg_right, add_neg_cancel, exp_zero]
    rfl
