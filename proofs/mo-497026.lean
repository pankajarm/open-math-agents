import OMAStatements.S_mo_497026

namespace MO497026Proof

open OMA.S_mo_497026 MeasureTheory Filter Topology Complex Real

/-! ### Helper: Uniform Limit of Interval Integrals on `[0, 1]` -/

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Set.Icc 0 1))
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hunif : TendstoUniformlyOn F f l (Set.Icc 0 1)) :
    Tendsto (fun i => ∫ t in (0 : ℝ)..1, F i t) l (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif (ε / 2) (half_pos hε)] with i hi
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hF i).intervalIntegrable_of_Icc zero_le_one)
    (hf.intervalIntegrable_of_Icc zero_le_one)]
  have hle : ‖∫ t in (0 : ℝ)..1, (F i t - f t)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
    have h := hi t hmem
    rw [dist_comm, dist_eq_norm] at h
    exact le_of_lt h
  calc ‖∫ t in (0 : ℝ)..1, (F i t - f t)‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := hle
    _ = ε / 2 := by norm_num
    _ < ε := half_lt_self hε

/-! ### Helper: Path `t ↦ τ / 2 + t` Avoids the Lattice `ℤ + τ ℤ` -/

private lemma half_tau_add_real_notMem_lattice (τ : UpperHalfPlane) (t : ℝ) :
    (τ : ℂ) / 2 + (t : ℂ) ∉ (tauPeriodPair τ).lattice := by
  intro hmem
  rw [PeriodPair.mem_lattice] at hmem
  rcases hmem with ⟨a, b, hab⟩
  have him := congrArg Complex.im hab
  simp [tauPeriodPair] at him
  have hhalf : (1 / 2 : ℝ) = (b : ℝ) := by
    have hne : τ.im ≠ 0 := ne_of_gt τ.im_pos
    have : τ.im * (1 / 2) = τ.im * (b : ℝ) := by linarith
    exact mul_left_cancel₀ hne this
  have h2b : (2 * b : ℤ) = 1 := by
    exact_mod_cast (show (2 * b : ℝ) = 1 by linarith)
  omega

/-! ### Helper: Integral of Each Weierstrass Summand over `[0, 1]` -/

private lemma integral_weierstrass_summand (τ : UpperHalfPlane) (l : (tauPeriodPair τ).lattice) :
    (∫ t in (0 : ℝ)..1, (1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)) =
      (1 / ((τ : ℂ) / 2 - (l : ℂ)) - 1 / ((τ : ℂ) / 2 + 1 - (l : ℂ))) - 1 / (l : ℂ) ^ 2 := by
  have hne : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ) ≠ 0 := by
    intro t _ h0
    have heq : (τ : ℂ) / 2 + (t : ℂ) = (l : ℂ) := sub_eq_zero.mp h0
    exact half_tau_add_real_notMem_lattice τ t (heq ▸ l.2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -(1 / (((τ : ℂ) / 2 + (s : ℂ)) - (l : ℂ))))
        (1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => ((τ : ℂ) / 2 + (s : ℂ)) - (l : ℂ)) 1 t := by
      simpa using ((hasDerivAt_const t ((τ : ℂ) / 2)).add
        (Complex.ofRealCLM.hasDerivAt (x := t))).sub_const (l : ℂ)
    have hinv := (hlin.fun_inv (hne t ht)).fun_neg
    simpa [one_div, neg_div] using hinv
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2)
      (Set.uIcc 0 1) := by
    intro t ht
    have hsub : ContinuousAt (fun s : ℝ => ((τ : ℂ) / 2 + (s : ℂ)) - (l : ℂ)) t := by
      fun_prop
    exact ((continuousAt_const.div (hsub.pow 2) (pow_ne_zero 2 (hne t ht)))).continuousWithinAt
  have hint1 : (∫ t in (0 : ℝ)..1, 1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2) =
      1 / ((τ : ℂ) / 2 - (l : ℂ)) - 1 / ((τ : ℂ) / 2 + 1 - (l : ℂ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont1.intervalIntegrable)]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero]
    ring
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable intervalIntegrable_const,
      hint1, intervalIntegral.integral_const]
  simp

/-! ### Helper: Telescoping Sum for Fixed `m : ℤ` -/

private lemma tendsto_telescope_row (τ : UpperHalfPlane) (m : ℤ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 / ((τ : ℂ) / 2 - ((n : ℂ) + (m : ℂ) * (τ : ℂ))) -
       1 / ((τ : ℂ) / 2 + 1 - ((n : ℂ) + (m : ℂ) * (τ : ℂ))))) atTop (𝓝 0) := by
  let c : ℂ := (τ : ℂ) / 2 - (m : ℂ) * (τ : ℂ)
  have hsum : ∀ N : ℕ, (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 / ((τ : ℂ) / 2 - ((n : ℂ) + (m : ℂ) * (τ : ℂ))) -
       1 / ((τ : ℂ) / 2 + 1 - ((n : ℂ) + (m : ℂ) * (τ : ℂ))))) =
      1 / (c - (N : ℂ)) - 1 / (c + (N : ℂ) + 1) := by
    intro N
    induction N with
    | zero =>
      simp [c]
      ring
    | succ k ih =>
      have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert, Finset.sum_insert, ih]
      · push_cast; simp only [c]; ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  simp_rw [hsum]
  have h1 : Tendsto (fun N : ℕ => 1 / (c - (N : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_div, norm_one]
    apply tendsto_const_nhds.div_atTop
    have hnorm : Tendsto (fun N : ℕ => (N : ℝ) - ‖c‖) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun N => ?_) hnorm
    have := norm_sub_norm_le (N : ℂ) c
    rw [Complex.norm_natCast, norm_sub_rev (N : ℂ) c] at this
    linarith
  have h2 : Tendsto (fun N : ℕ => 1 / (c + (N : ℂ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_div, norm_one]
    apply tendsto_const_nhds.div_atTop
    have hnorm : Tendsto (fun N : ℕ => (N : ℝ) - ‖c + 1‖) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun N => ?_) hnorm
    have h := norm_sub_norm_le (N : ℂ) (-(c + 1))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h
    have heq : c + (N : ℂ) + 1 = (N : ℂ) + (c + 1) := by ring
    rw [heq]; linarith
  simpa using h1.sub h2

/-! ### Conjunct 4: `∫₀¹ ℘(τ/2 + t) dt = -G₂(τ)` -/

private lemma tendsto_Icc_int_atTop :
    Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  refine Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun k hk => ?_⟩
  intro x hx
  rw [Finset.mem_Icc]
  have hle : Int.natAbs x ≤ s.sup Int.natAbs := Finset.le_sup hx
  omega

private lemma integral_weierstrassP_gamma1 (τ : UpperHalfPlane) :
    (∫ t in (0 : ℝ)..1, (tauPeriodPair τ).weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) =
      -EisensteinSeries.G2 τ := by
  let L := tauPeriodPair τ
  -- Uniform convergence of Weierstrass series on [0, 1]
  have hcomp : IsCompact ((fun t : ℝ => (τ : ℂ) / 2 + (t : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (by fun_prop)
  have hsub : (fun t : ℝ => (τ : ℂ) / 2 + (t : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ (L.lattice : Set ℂ)ᶜ := by
    rintro _ ⟨t, _, rfl⟩
    exact half_tau_add_real_notMem_lattice τ t
  have hunif_img : TendstoUniformlyOn
      (fun s : Finset L.lattice => fun z : ℂ => ∑ l ∈ s, (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2))
      L.weierstrassP atTop ((fun t : ℝ => (τ : ℂ) / 2 + (t : ℂ)) '' Set.Icc (0 : ℝ) 1) := by
    intro u hu
    have hloc := L.hasSumLocallyUniformly_weierstrassP u hu
    choose t ht hmem using hloc
    obtain ⟨s, _, hs⟩ := hcomp.elim_nhds_subcover t (fun x _ => ht x)
    have hev : ∀ᶠ n : Finset L.lattice in atTop, ∀ x ∈ s, ∀ y ∈ t x,
        (L.weierstrassP y, ∑ l ∈ n, (1 / (y - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)) ∈ u :=
      s.eventually_all.mpr (fun x _ => hmem x)
    filter_upwards [hev] with n hn y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact hn x hx y hyx
  have hunif : TendstoUniformlyOn
      (fun s : Finset L.lattice => fun t : ℝ =>
        ∑ l ∈ s, (1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun t : ℝ => L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) atTop (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    filter_upwards [hunif_img u hu] with n hn t ht
    exact hn _ ⟨t, ht, rfl⟩
  have hcont_term : ∀ l : L.lattice, ContinuousOn
      (fun t : ℝ => 1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2) (Set.Icc 0 1) := by
    intro l t _
    have hne : ((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ) ≠ 0 := by
      intro h0
      exact half_tau_add_real_notMem_lattice τ t ((sub_eq_zero.mp h0) ▸ l.2)
    have h1 : ContinuousAt (fun s : ℝ => ((τ : ℂ) / 2 + (s : ℂ)) - (l : ℂ)) t := by fun_prop
    exact ((continuousAt_const.div (h1.pow 2) (pow_ne_zero 2 hne)).sub continuousAt_const).continuousWithinAt
  have hcont_lim : ContinuousOn (fun t : ℝ => L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) (Set.Icc 0 1) := by
    intro t _
    have hdiff := L.differentiableOn_weierstrassP.continuousOn.continuousAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds (half_tau_add_real_notMem_lattice τ t))
    exact (hdiff.comp (f := fun s : ℝ => (τ : ℂ) / 2 + (s : ℂ)) (by fun_prop)).continuousWithinAt
  -- Swap integral and sum
  have hHasSum_int : HasSum
      (fun l : L.lattice => ∫ t in (0 : ℝ)..1, (1 / (((τ : ℂ) / 2 + (t : ℂ)) - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2))
      (∫ t in (0 : ℝ)..1, L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) := by
    rw [HasSum]
    have h := tendsto_intervalIntegral_of_tendstoUniformlyOn
      (fun s : Finset L.lattice => continuousOn_finsetSum s (fun l _ => hcont_term l))
      hcont_lim hunif
    refine h.congr (fun s => ?_)
    rw [intervalIntegral.integral_finsetSum]
    intro l _
    exact (hcont_term l).intervalIntegrable_of_Icc zero_le_one
  -- Rewrite each integral term
  have hHasSum_eval : HasSum
      (fun l : L.lattice =>
        (1 / ((τ : ℂ) / 2 - (l : ℂ)) - 1 / ((τ : ℂ) / 2 + 1 - (l : ℂ))) - 1 / (l : ℂ) ^ 2)
      (∫ t in (0 : ℝ)..1, L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) := by
    refine hHasSum_int.congr_fun (fun l => (integral_weierstrass_summand τ l).symm)
  -- Reindex along ℤ × ℤ via L.latticeEquivProd.symm (n, m) ↦ n * 1 + m * τ
  let e : ℤ × ℤ ≃ L.lattice := L.latticeEquivProd.symm.toEquiv
  have he_coe : ∀ p : ℤ × ℤ, ((e p : L.lattice) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ) := by
    intro p
    change ((L.latticeEquivProd.symm p : L.lattice) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)
    rw [L.latticeEquiv_symm_apply]
    simp [L, tauPeriodPair]
  have hHasSum_prod : HasSum
      (fun p : ℤ × ℤ =>
        (1 / ((τ : ℂ) / 2 - ((p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ))) -
         1 / ((τ : ℂ) / 2 + 1 - ((p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)))) -
        1 / ((p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)) ^ 2)
      (∫ t in (0 : ℝ)..1, L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) := by
    have h := (e.hasSum_iff).mpr hHasSum_eval
    refine h.congr_fun (fun p => ?_)
    simp only [Function.comp_apply, he_coe]
  -- Swap order of ℤ × ℤ to (m, n)
  let F : ℤ → ℤ → ℂ := fun m n =>
    (1 / ((τ : ℂ) / 2 - ((n : ℂ) + (m : ℂ) * (τ : ℂ))) -
     1 / ((τ : ℂ) / 2 + 1 - ((n : ℂ) + (m : ℂ) * (τ : ℂ)))) -
    1 / ((n : ℂ) + (m : ℂ) * (τ : ℂ)) ^ 2
  have hHasSum_mn : HasSum (Function.uncurry F)
      (∫ t in (0 : ℝ)..1, L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) := by
    have h := ((Equiv.prodComm ℤ ℤ).hasSum_iff).mpr hHasSum_prod
    exact h
  have hsumm_mn : Summable (Function.uncurry F) := hHasSum_mn.summable
  have hrow : ∀ m : ℤ, HasSum (F m) (-EisensteinSeries.e2Summand m τ) := by
    intro m
    have hsumm_row : Summable (F m) := hsumm_mn.prod_factor m
    have hlim_row : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F m n)
        atTop (𝓝 (∑' n, F m n)) :=
      hsumm_row.hasSum.comp tendsto_Icc_int_atTop
    have hlim_e2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / ((n : ℂ) + (m : ℂ) * (τ : ℂ)) ^ 2)) atTop (𝓝 (EisensteinSeries.e2Summand m τ)) := by
      have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          EisensteinSeries.eisSummand 2 ![m, n] τ) atTop (𝓝 (EisensteinSeries.e2Summand m τ)) :=
        (EisensteinSeries.e2Summand_summable m τ).hasSum.comp tendsto_Icc_int_atTop
      refine h2.congr (fun N => Finset.sum_congr rfl fun n _ => ?_)
      simp [EisensteinSeries.eisSummand, add_comm]
    have hlim_F : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F m n)
        atTop (𝓝 (-EisensteinSeries.e2Summand m τ)) := by
      have hsub := (tendsto_telescope_row τ m).sub hlim_e2
      rw [zero_sub] at hsub
      refine hsub.congr (fun N => ?_)
      simp only [F, Finset.sum_sub_distrib]
    have heq : (∑' n, F m n) = -EisensteinSeries.e2Summand m τ :=
      tendsto_nhds_unique hlim_row hlim_F
    exact heq ▸ hsumm_row.hasSum
  -- By Fubini for HasSum, HasSum (fun m => -e2Summand m τ) (∫₀¹ ℘(τ/2 + t) dt)
  have houter : HasSum (fun m : ℤ => -EisensteinSeries.e2Summand m τ)
      (∫ t in (0 : ℝ)..1, L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ))) :=
    hHasSum_mn.prod_fiberwise hrow
  -- Compare with HasSum (e2Summand · τ) (G2 τ) (symmetricIcc ℤ)
  have hG2 : HasSum (fun m : ℤ => -EisensteinSeries.e2Summand m τ) (-EisensteinSeries.G2 τ)
      (SummationFilter.symmetricIcc ℤ) :=
    (EisensteinSeries.G2_eq_tsum_cexp τ ▸ EisensteinSeries.hasSum_e2Summand_symmetricIcc τ).neg
  have houter_symm : HasSum (fun m : ℤ => -EisensteinSeries.e2Summand m τ)
      (∫ t in (0 : ℝ)..1, L.weierstrassP ((τ : ℂ) / 2 + (t : ℂ)))
      (SummationFilter.symmetricIcc ℤ) := by
    rw [HasSum, SummationFilter.symmetricIcc_eq_map_Icc_nat, Filter.tendsto_map'_iff]
    exact houter.comp tendsto_Icc_int_atTop
  exact houter_symm.unique hG2

/-! ### Helper: Scaling Homogeneity for `γ₂` -/

private lemma weierstrassP_S_scale (τ : UpperHalfPlane) (z : ℂ) :
    (tauPeriodPair (ModularGroup.S • τ)).weierstrassP (z / (τ : ℂ)) =
      (τ : ℂ) ^ 2 * (tauPeriodPair τ).weierstrassP z := by
  let L1 := tauPeriodPair τ
  let L2 := tauPeriodPair (ModularGroup.S • τ)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hS : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -((τ : ℂ)⁻¹) := by
    rw [UpperHalfPlane.modular_S_smul]; exact inv_neg
  -- Bijection between L1.lattice and L2.lattice: l ↦ l / τ
  let e : L1.lattice ≃ L2.lattice :=
    L1.latticeEquivProd.toEquiv.trans
      ((Equiv.mk (fun p : ℤ × ℤ => (p.2, -p.1)) (fun p : ℤ × ℤ => (-p.2, p.1))
        (fun ⟨a, b⟩ => by simp) (fun ⟨a, b⟩ => by simp)).trans
      L2.latticeEquivProd.symm.toEquiv)
  have he_coe : ∀ l : L1.lattice, ((e l : L2.lattice) : ℂ) = (l : ℂ) / (τ : ℂ) := by
    intro l
    obtain ⟨p, rfl⟩ : ∃ p : ℤ × ℤ, L1.latticeEquivProd.symm p = l :=
      ⟨L1.latticeEquivProd l, L1.latticeEquivProd.symm_apply_apply l⟩
    have hl1 : ((L1.latticeEquivProd.symm p : L1.lattice) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ) := by
      rw [L1.latticeEquiv_symm_apply]; simp [L1, tauPeriodPair]
    have hl2 : ((e (L1.latticeEquivProd.symm p) : L2.lattice) : ℂ) =
        (p.2 : ℂ) + (-(p.1 : ℂ)) * (-((τ : ℂ)⁻¹)) := by
      simp only [e, Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply,
        Equiv.coe_fn_mk]
      rw [L2.latticeEquiv_symm_apply]
      simp only [L2, tauPeriodPair, Int.cast_neg, mul_one]
      rw [hS]
    rw [hl1, hl2]
    field_simp [hτ]
    ring
  simp only [PeriodPair.weierstrassP]
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr (fun l => ?_)
  rw [he_coe l]
  by_cases hl : (l : ℂ) = 0
  · simp [hl]; field_simp [hτ]
  · field_simp [hτ, hl]

private lemma integral_weierstrassP_gamma2 (τ : UpperHalfPlane) :
    (∫ t in (0 : ℝ)..1,
      (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)) =
      -(τ : ℂ) * EisensteinSeries.G2 τ + 2 * Real.pi * Complex.I := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  let σ : UpperHalfPlane := ModularGroup.S • τ
  have hσ : (σ : ℂ) = -((τ : ℂ)⁻¹) := by
    change ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -((τ : ℂ)⁻¹)
    rw [UpperHalfPlane.modular_S_smul]; exact inv_neg
  have hpt : ∀ t : ℝ,
      (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ) =
        ((τ : ℂ)⁻¹) * (tauPeriodPair σ).weierstrassP ((σ : ℂ) / 2 + ((1 - t : ℝ) : ℂ)) := by
    intro t
    have h1 := weierstrassP_S_scale τ ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ))
    have harg : ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) / (τ : ℂ) = -((σ : ℂ) / 2 + ((1 - t : ℝ) : ℂ)) + 1 := by
      rw [hσ]
      push_cast
      field_simp [hτ]
      ring
    rw [harg] at h1
    have hper : (tauPeriodPair σ).weierstrassP (-((σ : ℂ) / 2 + ((1 - t : ℝ) : ℂ)) + 1) =
        (tauPeriodPair σ).weierstrassP ((σ : ℂ) / 2 + ((1 - t : ℝ) : ℂ)) := by
      have h1mem : (1 : ℂ) ∈ (tauPeriodPair σ).lattice := (tauPeriodPair σ).ω₁_mem_lattice
      rw [(tauPeriodPair σ).weierstrassP_add_coe _ ⟨1, h1mem⟩, (tauPeriodPair σ).weierstrassP_neg]
    rw [hper] at h1
    calc (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ)) * (τ : ℂ)
        = (τ : ℂ)⁻¹ * ((τ : ℂ) ^ 2 * (tauPeriodPair τ).weierstrassP ((1 : ℂ) / 2 + (t : ℂ) * (τ : ℂ))) := by
          field_simp [hτ]
      _ = (τ : ℂ)⁻¹ * (tauPeriodPair σ).weierstrassP ((σ : ℂ) / 2 + ((1 - t : ℝ) : ℂ)) := by
          rw [h1]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hcomp : (∫ t in (0 : ℝ)..1,
      (tauPeriodPair σ).weierstrassP ((σ : ℂ) / 2 + ((1 - t : ℝ) : ℂ))) =
      ∫ t in (0 : ℝ)..1, (tauPeriodPair σ).weierstrassP ((σ : ℂ) / 2 + (t : ℂ)) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (tauPeriodPair σ).weierstrassP ((σ : ℂ) / 2 + (u : ℂ))) (1 : ℝ) (a := 0) (b := 1)
  rw [hcomp, integral_weierstrassP_gamma1 σ]
  have hS := EisensteinSeries.G2_S_transform τ
  -- hS : G2 τ = ((τ : ℂ) ^ 2)⁻¹ * G2 (S • τ) - -2 * π * I / τ
  calc (τ : ℂ)⁻¹ * -EisensteinSeries.G2 σ
      = -(τ : ℂ) * (((τ : ℂ) ^ 2)⁻¹ * EisensteinSeries.G2 (ModularGroup.S • τ)) := by
        dsimp only [σ]; field_simp [hτ]
    _ = -(τ : ℂ) * (EisensteinSeries.G2 τ + (-2 * Real.pi * Complex.I / (τ : ℂ))) := by
        have : ((τ : ℂ) ^ 2)⁻¹ * EisensteinSeries.G2 (ModularGroup.S • τ) =
            EisensteinSeries.G2 τ + (-2 * Real.pi * Complex.I / (τ : ℂ)) := by
          linear_combination -hS
        rw [this]
    _ = -(τ : ℂ) * EisensteinSeries.G2 τ + 2 * Real.pi * Complex.I := by
        field_simp [hτ]
        ring

end MO497026Proof

theorem OMA.solution : type_of% @OMA.S_mo_497026.main := by
  intro τ
  have hG2_E2 : EisensteinSeries.G2 τ = ((Real.pi : ℂ) ^ 2 / 3) * EisensteinSeries.E2 τ := by
    simp only [EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  have h1 := MO497026Proof.integral_weierstrassP_gamma1 τ
  have h2 := MO497026Proof.integral_weierstrassP_gamma2 τ
  refine ⟨?_, ?_, ?_, h1, ?_, ?_, h2, ?_, ?_⟩
  · intro z hz
    exact (OMA.S_mo_497026.tauPeriodPair τ).derivWeierstrassP_sq z hz
  · simp
  · simp
  · rw [h1, hG2_E2]; ring
  · rw [h1, EisensteinSeries.G2_eq_tsum_cexp, riemannZeta_two]
    ring
  · rw [h2, hG2_E2]; ring
  · rw [h1, h2]; ring
