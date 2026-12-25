import OMAStatements.S_mo_240324

theorem OMA.solution : type_of% @OMA.S_mo_240324.main := by
  intro E F _ _ _ _ f hf Φ hΦ hL ε hε
  have hfd : ∀ x, HasFDerivAt (fun x => (f x, ε • x))
      ((fderiv ℝ f x).prod (ε • ContinuousLinearMap.id ℝ E)) x := fun x =>
    ((hf.differentiable one_ne_zero x).hasFDerivAt).prodMk ((hasFDerivAt_id x).const_smul ε)
  let a : ℝ → ℝ := fun s => max 0 (min 1 (2 * s - 1))
  let b : ℝ → ℝ := fun s => ε * max 0 (min 1 (2 * s))
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  refine ⟨fun x => (f x, ε • x), fun s x =>
    ((1 - a s) • Φ x + a s • fderiv ℝ f x).prod (b s • ContinuousLinearMap.id ℝ E), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.prodMk (contDiff_id.const_smul ε)
  · refine Function.LeftInverse.isEmbedding (f := fun p : F × E => ε⁻¹ • p.2) ?_ (by fun_prop)
      (hf.continuous.prodMk (continuous_id.const_smul ε))
    intro x; simp [smul_smul, inv_mul_cancel₀ hε.ne']
  · intro x; rfl
  · intro x; simp [norm_smul, abs_of_pos hε]; positivity
  · have h1 : Continuous fun p : ℝ × E => ((1 - a p.1) • Φ p.2 + a p.1 • fderiv ℝ f p.2) := by
      have := hf.continuous_fderiv one_ne_zero
      fun_prop
    have h2 : Continuous fun p : ℝ × E => (b p.1 • ContinuousLinearMap.id ℝ E) := by fun_prop
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (h1.prodMk h2)
  · intro x; simp [a, b]
  · intro x; rw [(hfd x).fderiv]; norm_num [a, b]
  · intro s hs x
    by_cases h : s ≤ 1 / 2
    · have : a s = 0 := by simp only [a]; apply le_antisymm _ (le_max_left _ _); apply max_le le_rfl; apply min_le_of_right_le; linarith
      obtain ⟨L, hL⟩ := hL x
      refine ⟨L.comp (ContinuousLinearMap.fst ℝ F E), fun v => ?_⟩
      simp [this, hL]
    · have : b s = ε := by
        simp only [b]
        have : min 1 (2 * s) = 1 := min_eq_left (by linarith)
        rw [this]; simp
      refine ⟨ε⁻¹ • ContinuousLinearMap.snd ℝ F E, fun v => ?_⟩
      simp [this, smul_smul, inv_mul_cancel₀ hε.ne']
