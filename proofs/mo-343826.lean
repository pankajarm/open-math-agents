import OMAStatements.S_mo_343826

theorem OMA.solution : type_of% @OMA.S_mo_343826.main := by
  intro ι _ M _ hoff hdef a ha
  refine ⟨?_, fun h0 => ?_⟩
  · set b : ι → ℝ := fun i => max (-a i) 0 with hbdef
    set p : ι → ℝ := fun i => max (a i) 0 with hpdef
    have hap : a = p - b := by
      funext i
      simp only [hpdef, hbdef, Pi.sub_apply]
      rcases le_total 0 (a i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hb0 : ∀ i, 0 ≤ b i := fun i => le_max_right _ _
    have hp0 : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
    have hbp : ∀ i, b i * p i = 0 := by
      intro i
      simp only [hpdef, hbdef]
      rcases le_total 0 (a i) with h | h
      · rw [max_eq_right (by linarith : -a i ≤ 0)]; ring
      · rw [max_eq_right h]; ring
    have h1 : b ⬝ᵥ M.mulVec a ≤ 0 := by
      unfold dotProduct
      exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hb0 j) (ha j)
    have h2 : 0 ≤ b ⬝ᵥ M.mulVec p := by
      unfold dotProduct
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rw [show b i * (M i i * p i) = M i i * (b i * p i) by ring, hbp i, mul_zero]
      · have := hoff i j hij
        have := hb0 i
        have := hp0 j
        positivity
    have h3 : b ⬝ᵥ M.mulVec a = b ⬝ᵥ M.mulVec p - b ⬝ᵥ M.mulVec b := by
      rw [hap, Matrix.mulVec_sub, dotProduct_sub]
    have hb : b = 0 := by
      by_contra hne
      have := hdef b hne
      linarith
    intro i
    have : b i = 0 := by rw [hb]; rfl
    simp only [hbdef] at this
    have := le_max_left (-a i) 0
    linarith
  · by_contra hne
    have := hdef a hne
    have hz : M.mulVec a = 0 := funext h0
    rw [hz, dotProduct_zero] at this
    exact lt_irrefl _ this
