import OMAStatements.S_mo_207945

open scoped BigOperators InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro a ha
  have hsmul : ∀ (r : ℝ) (z : OMA.S_mo_207945.CircleL2), r • z = (r : ℂ) • z :=
    fun r z => (algebraMap_smul ℂ r z).symm
  refine ⟨contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨?_, ?_⟩, hasDerivAt_const t _⟩
    · intro x y
      change ⟪a • x, y⟫_ℂ = ⟪x, a • y⟫_ℂ
      rw [hsmul, hsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    · intro x hx
      change 0 < (⟪x, a • x⟫_ℂ).re
      rw [hsmul, inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      simp [sq]
      exact mul_pos ha (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hx))
  · unfold OMA.S_mo_207945.evolution
    simp
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t :=
      (Real.hasDerivAt_exp (-a * t)).comp t h1
    have h3 : HasDerivAt (OMA.S_mo_207945.evolution a)
        ((Real.exp (-a * t) * (-a)) • ContinuousLinearMap.id ℂ OMA.S_mo_207945.CircleL2) t :=
      h2.smul_const (ContinuousLinearMap.id ℂ OMA.S_mo_207945.CircleL2)
    refine h3.congr_deriv ?_
    ext x
    simp only [OMA.S_mo_207945.generator, OMA.S_mo_207945.evolution,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [mul_neg, neg_smul, mul_comm, mul_smul]
  · intro t ht ⟨C, hC⟩
    haveI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    have horth : Orthonormal ℂ (fun k : ℤ => fourierLp (T := (1 : ℝ)) 2 k) :=
      orthonormal_fourier (T := (1 : ℝ))
    obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-a * t))
    let e : Fin n → OMA.S_mo_207945.CircleL2 := fun i => fourierLp (T := (1 : ℝ)) 2 (i.val : ℤ)
    have he : Orthonormal ℂ e :=
      horth.comp (fun i : Fin n => (i.val : ℤ)) (fun i j hij => Fin.ext (Int.ofNat.inj hij))
    have hle := hC n e e he he
    have hsum : (∑ i : Fin n, ‖⟪e i, OMA.S_mo_207945.evolution a t (e i)⟫_ℂ‖) =
        (n : ℝ) * Real.exp (-a * t) := by
      have hterm : ∀ i : Fin n,
          ‖⟪e i, OMA.S_mo_207945.evolution a t (e i)⟫_ℂ‖ = Real.exp (-a * t) := by
        intro i
        change ‖⟪e i, Real.exp (-a * t) • e i⟫_ℂ‖ = Real.exp (-a * t)
        rw [hsmul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), inner_self_eq_norm_sq_to_K, he.1 i]
        simp
      simp [hterm]
    rw [hsum] at hle
    have hgt : C < (n : ℝ) * Real.exp (-a * t) := (div_lt_iff₀ (Real.exp_pos _)).mp hn
    linarith
