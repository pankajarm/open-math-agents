import OMAStatements.S_mo_72587

open OMA.S_mo_72587
open scoped ContDiff

private noncomputable def affGroup : PlaneLieGroup where
  mul p q := (p.1 + q.1, p.2 + Real.exp p.1 * q.2)
  inv p := (-p.1, -Real.exp (-p.1) * p.2)
  one := (0, 0)
  assoc p q r := by
    ext
    · dsimp; ring
    · dsimp; rw [Real.exp_add]; ring
  one_mul p := by
    ext <;> simp
  mul_one p := by
    ext <;> simp
  inv_mul p := by
    ext
    · dsimp; ring
    · dsimp; ring
  mul_inv p := by
    ext
    · dsimp; ring
    · dsimp
      have h : Real.exp p.1 * Real.exp (-p.1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -p.2 * h
  smooth_mul := by
    refine ContDiff.prodMk ?_ ?_
    · exact (contDiff_fst.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)
    · exact (contDiff_snd.comp contDiff_fst).add
        ((Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)).mul
          (contDiff_snd.comp contDiff_snd))
  smooth_inv := by
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_fst.neg
    · exact (Real.contDiff_exp.comp contDiff_fst.neg).neg.mul contDiff_snd

private lemma hasFDerivAt_affMul_left (p q : Plane) :
    HasFDerivAt (affGroup.mul p)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have h1 : HasFDerivAt (fun r : Plane => p.1 + r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add p.1
  have h2 : HasFDerivAt (fun r : Plane => p.2 + Real.exp p.1 * r.2)
      (Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (Real.exp p.1)).const_add p.2
  exact h1.prodMk h2

private lemma hasFDerivAt_affMul_right (p q : Plane) :
    HasFDerivAt (fun r => affGroup.mul r q)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ +
          (Real.exp p.1 * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun r : Plane => r.1 + q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const q.1
  have hexp : HasFDerivAt (fun r : Plane => Real.exp r.1)
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hmul : HasFDerivAt (fun r : Plane => Real.exp r.1 * q.2)
      ((Real.exp p.1 * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h := hexp.mul_const q.2
    rw [smul_smul, mul_comm] at h
    exact h
  have h2 : HasFDerivAt (fun r : Plane => r.2 + Real.exp r.1 * q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (Real.exp p.1 * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add hmul
  exact h1.prodMk h2

private noncomputable def affBivector : MultiplicativeBivector affGroup where
  coeff p := p.2
  smooth_coeff := contDiff_snd
  multiplicative p q := by
    rw [(hasFDerivAt_affMul_left p q).fderiv, (hasFDerivAt_affMul_right p q).fderiv]
    simp [affGroup, determinant, e₁, e₂, add_comm]

private noncomputable def affForm : OneForm :=
  fun p => Real.exp (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma smoothLeftInvariant_affForm : SmoothLeftInvariant affGroup affForm := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun p : Plane => affForm p e₁) = fun _ => 0 := by
      ext p; simp [affForm, e₁]
    rw [h]
    exact contDiff_const
  · have h : (fun p : Plane => affForm p e₂) = fun p => Real.exp (-p.1) := by
      ext p; simp [affForm, e₂]
    rw [h]
    exact Real.contDiff_exp.comp contDiff_fst.neg
  · intro p q v
    rw [(hasFDerivAt_affMul_left p q).fderiv]
    simp only [affForm, affGroup, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

private lemma not_complete_aff :
    ¬ Complete (fun p => sharp (affBivector.coeff p) (affForm p)) := by
  intro hcomp
  obtain ⟨c, hc0, hderiv⟩ := hcomp (0, 1)
  have h2_deriv : ∀ t, HasDerivAt (fun s => (c s).2) 0 t := by
    intro t
    have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := c t)).comp_hasDerivAt t (hderiv t)
    have hval : (ContinuousLinearMap.snd ℝ ℝ ℝ) (sharp (affBivector.coeff (c t)) (affForm (c t))) = 0 := by
      simp [sharp, affBivector, affForm, e₁]
    rw [hval] at ht
    exact ht
  have hc2 : ∀ t, (c t).2 = 1 := by
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (h2_deriv s).differentiableAt)
      (fun s => (h2_deriv s).deriv) t 0
    rw [hconst, hc0]
  have h1_deriv : ∀ t, HasDerivAt (fun s => (c s).1) (-Real.exp (-(c t).1)) t := by
    intro t
    have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := c t)).comp_hasDerivAt t (hderiv t)
    have hval : (ContinuousLinearMap.fst ℝ ℝ ℝ) (sharp (affBivector.coeff (c t)) (affForm (c t))) =
        -Real.exp (-(c t).1) := by
      simp [sharp, affBivector, affForm, e₂, hc2 t]
    rw [hval] at ht
    exact ht
  have hexp_deriv : ∀ t, HasDerivAt (fun s => Real.exp (c s).1 + s) 0 t := by
    intro t
    have h1 := (Real.hasDerivAt_exp (c t).1).comp t (h1_deriv t)
    have h2 := h1.add (hasDerivAt_id t)
    have hzero : Real.exp (c t).1 * -Real.exp (-(c t).1) + 1 = 0 := by
      have : Real.exp (c t).1 * Real.exp (-(c t).1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    rw [hzero] at h2
    exact h2
  have hconst := is_const_of_deriv_eq_zero (fun s => (hexp_deriv s).differentiableAt)
    (fun s => (hexp_deriv s).deriv) 1 0
  rw [hc0] at hconst
  simp at hconst

private lemma not_hamiltonian_aff :
    ¬ Hamiltonian affBivector (fun p => sharp (affBivector.coeff p) (affForm p)) := by
  rintro ⟨H, hHsmooth, hH⟩
  have hHdiff : ∀ p, DifferentiableAt ℝ H p :=
    fun p => (hHsmooth.differentiable (by simp)).differentiableAt
  have hdx : ∀ x y : ℝ, y ≠ 0 → fderiv ℝ H (x, y) e₁ = 0 := by
    intro x y hy
    have h := congr_arg Prod.snd (hH (x, y))
    simp [sharp, affBivector, affForm, e₁] at h
    exact h.resolve_left hy
  have hdy : ∀ x y : ℝ, y ≠ 0 → fderiv ℝ H (x, y) e₂ = Real.exp (-x) := by
    intro x y hy
    have h := congr_arg Prod.fst (hH (x, y))
    simp [sharp, affBivector, affForm, e₂] at h
    exact h.resolve_right hy
  have hconst_x : ∀ y : ℝ, y ≠ 0 → H (1, y) = H (0, y) := by
    intro y hy
    have hd : ∀ x : ℝ, HasDerivAt (fun t => H (t, y)) 0 x := by
      intro x
      have hpath : HasDerivAt (fun t : ℝ => (t, y)) e₁ x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      have hcomp := (hHdiff (x, y)).hasFDerivAt.comp_hasDerivAt x hpath
      rw [hdx x y hy] at hcomp
      exact hcomp
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) 1 0
  have hdiff_y : ∀ x : ℝ, H (x, 2) - H (x, 1) = Real.exp (-x) := by
    intro x
    let g : ℝ → ℝ := fun s => H (x, s) - Real.exp (-x) * s
    have hd : ∀ y ∈ Set.Icc (1 : ℝ) 2, HasDerivAt g 0 y := by
      intro y hy
      have hy0 : y ≠ 0 := by linarith [hy.1]
      have hpath : HasDerivAt (fun s : ℝ => (x, s)) e₂ y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      have hcomp := (hHdiff (x, y)).hasFDerivAt.comp_hasDerivAt y hpath
      have hlin : HasDerivAt (fun s : ℝ => Real.exp (-x) * s) (Real.exp (-x)) y := by
        simpa using (hasDerivAt_id y).const_mul (Real.exp (-x))
      have hsub := hcomp.sub hlin
      rw [hdy x y hy0, sub_self] at hsub
      exact hsub
    have hcont : ContinuousOn g (Set.Icc 1 2) :=
      fun y hy => (hd y hy).continuousAt.continuousWithinAt
    have hdiffOn : DifferentiableOn ℝ g (Set.Ioo 1 2) :=
      fun y hy => (hd y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g (by norm_num : (1 : ℝ) < 2) hcont hdiffOn
    have hdc : deriv g c = 0 := (hd c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
    rw [hdc] at hslope
    dsimp [g] at hslope
    linarith
  have h0 := hdiff_y 0
  rw [neg_zero] at h0
  have h1 := hdiff_y 1
  rw [hconst_x 2 (by norm_num), hconst_x 1 (by norm_num)] at h1
  have hexp_lt : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_72587.main :=
  ⟨affGroup, affBivector, affForm, smoothLeftInvariant_affForm,
    not_complete_aff, not_hamiltonian_aff⟩
