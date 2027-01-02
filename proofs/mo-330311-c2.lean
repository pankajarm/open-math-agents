import OMAStatements.S_mo_330311_c2

/-!
Proof of `OMA.S_mo_330311_c2.main` (Problems 1 and 2 of MathOverflow 330311).

Credit: @pankajarm (generalization to Problem 1 over real and complex separable Banach spaces);
adapts the analytic-curve argument from the parent proof `proofs/mo-330311.lean` by @CydeWeys
(PR #97277), following the 2019 MathOverflow comments by fedja and Nate Eldredge.
-/

noncomputable section

namespace OMA.Mo330311C2

open OMA.S_mo_330311_c2

private abbrev L2 := lp (fun _ : ℕ => ℝ) 2

private lemma card_rclike (𝕜 : Type) [RCLike 𝕜] : Cardinal.mk 𝕜 = Cardinal.continuum := by
  apply le_antisymm
  · let f : 𝕜 → ℝ × ℝ := fun z => (RCLike.re z, RCLike.im z)
    have hfinj : Function.Injective f := by
      intro z w h
      have hre : RCLike.re z = RCLike.re w := congrArg Prod.fst h
      have him : RCLike.im z = RCLike.im w := congrArg Prod.snd h
      exact RCLike.ext hre him
    calc Cardinal.mk 𝕜
        ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_le_of_injective hfinj
      _ = Cardinal.mk ℝ * Cardinal.mk ℝ := by simp [Cardinal.mk_prod]
      _ = Cardinal.continuum * Cardinal.continuum := by rw [Cardinal.mk_real]
      _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (RCLike.ofReal_injective (K := 𝕜))

private lemma upper_bound_general (𝕜 : Type) [RCLike 𝕜] (X : Type)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    ∃ S : Set (Set X),
      (∀ H ∈ S, IsHyperplaneIn 𝕜 H) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = Cardinal.continuum := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨φ, -, hφv⟩ := exists_dual_vector 𝕜 v (norm_ne_zero_iff.mpr hv)
  have hφv_ne : φ v ≠ 0 := by
    rw [hφv]
    exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  let ψ : X →L[𝕜] 𝕜 := (φ v)⁻¹ • φ
  have hψv : ψ v = 1 := by
    simp [ψ, inv_mul_cancel₀ hφv_ne]
  have hsurj : Function.Surjective ψ.toLinearMap := fun r =>
    ⟨r • v, by simp [hψv]⟩
  let f : 𝕜 → Set X := fun c => {x : X | ψ x = c}
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    let A : AffineSubspace 𝕜 X := AffineSubspace.mk' (c • v) (LinearMap.ker ψ.toLinearMap)
    have hA : (A : Set X) = f c := by
      ext x
      simp only [A, f, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, vsub_eq_sub, Set.mem_ofPred_eq, map_sub, map_smul, hψv,
        smul_eq_mul, mul_one, sub_eq_zero]
    refine ⟨A, hA, ⟨c • v, by simp [f, hψv]⟩, ?_, ?_⟩
    · have hpre : f c = ψ ⁻¹' {c} := rfl
      rw [hpre]
      exact isClosed_singleton.preimage ψ.continuous
    · rw [AffineSubspace.direction_mk',
        (LinearMap.quotKerEquivOfSurjective ψ.toLinearMap hsurj).finrank_eq,
        Module.finrank_self]
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨ψ x, rfl⟩
  · have hfinj : Function.Injective f := by
      intro c₁ c₂ h
      have hmem : c₁ • v ∈ f c₁ := by simp [f, hψv]
      rw [h] at hmem
      simpa [f, hψv] using hmem
    rw [Cardinal.mk_range_eq f hfinj, card_rclike 𝕜]

private lemma hyperplane_subset_real_levelSet (𝕜 : Type) [RCLike 𝕜] {X : Type}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {H : Set X} (hH : IsHyperplaneIn 𝕜 H) :
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∃ (φ : X →L[ℝ] ℝ) (c : ℝ), φ ≠ 0 ∧ ∀ x ∈ H, φ x = c := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  rcases hH with ⟨A, hAH, ⟨x₀, hx₀H⟩, hclosed, hdim⟩
  have hx₀A : x₀ ∈ A := by rwa [← SetLike.mem_coe, hAH]
  let W : Submodule 𝕜 X := A.direction
  have hW_pre : (W : Set X) = (fun v => v + x₀) ⁻¹' H := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_preimage, ← hAH, W]
    exact (AffineSubspace.vadd_mem_iff_mem_direction v hx₀A).symm
  have hW_closed : IsClosed (W : Set X) := by
    rw [hW_pre]
    exact hclosed.preimage (continuous_id.add continuous_const)
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have : Subsingleton (X ⧸ W) := Submodule.Quotient.subsingleton_iff.mpr htop
    have h0 : Module.finrank 𝕜 (X ⧸ W) = 0 := Module.finrank_zero_of_subsingleton
    exact absurd (hdim.symm.trans h0) one_ne_zero
  have hy_ex : ∃ y : X, y ∉ (W : Set X) := by
    by_contra hall
    push Not at hall
    apply hW_ne_top
    ext y
    simp only [Submodule.mem_top, iff_true]
    exact hall y
  rcases hy_ex with ⟨y, hy⟩
  let WR : Submodule ℝ X := W.restrictScalars ℝ
  have hWR_coe : (WR : Set X) = (W : Set X) := rfl
  rcases geometric_hahn_banach_closed_point WR.convex (by rwa [hWR_coe]) (by rwa [hWR_coe]) with
    ⟨φ, u, hWu, huy⟩
  have hu_pos : 0 < u := by
    have h0 := hWu 0 WR.zero_mem
    rwa [map_zero] at h0
  have hφ_ne : φ ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at huy
    linarith
  have hφW : ∀ w ∈ WR, φ w = 0 := by
    intro w hw
    by_contra hne
    have hmem : (u / φ w) • w ∈ WR := WR.smul_mem _ hw
    have hlt := hWu _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  refine ⟨φ, φ x₀, hφ_ne, fun x hxH => ?_⟩
  have hxA : x ∈ A := by rwa [← SetLike.mem_coe, hAH]
  have hv : x - x₀ ∈ WR := AffineSubspace.vsub_mem_direction hxA hx₀A
  have h0 := hφW (x - x₀) hv
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma summable_curve_term {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1) {t : ℝ} (ht : |t| < 1) :
    Summable fun n : ℕ => (t ^ (n + 1)) • x n := by
  have hgeom : Summable fun n : ℕ => |t| * |t| ^ n :=
    (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left |t|
  refine Summable.of_norm_bounded hgeom fun n => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc |t| ^ (n + 1) * ‖x n‖
      ≤ |t| ^ (n + 1) * 1 := by gcongr; exact hx n
    _ = |t| * |t| ^ n := by rw [mul_one, pow_succ']

private def curveOf {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ℕ → X) (t : ℝ) : X :=
  if |t| < 1 then ∑' n : ℕ, (t ^ (n + 1)) • x n else 0

private lemma phi_curveOf_eq_series_sum {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (φ : X →L[ℝ] ℝ) (c : ℝ) {t : ℝ} (ht : |t| < 1) :
    let b : ℕ → ℝ := fun m => match m with | 0 => -c | n + 1 => φ (x n)
    (FormalMultilinearSeries.ofScalars ℝ b).sum t = φ (curveOf x t) - c := by
  intro b
  have hsum : HasSum (fun n : ℕ => (t ^ (n + 1)) • x n) (curveOf x t) := by
    simp only [curveOf, if_pos ht]
    exact (summable_curve_term hx ht).hasSum
  have hs2 : HasSum (fun n : ℕ => φ ((t ^ (n + 1)) • x n)) (φ (curveOf x t)) :=
    φ.hasSum hsum
  have hs3 : HasSum (fun n : ℕ => b (n + 1) * t ^ (n + 1)) (φ (curveOf x t)) := by
    refine hs2.congr_fun fun n => ?_
    simp only [b, map_smul, smul_eq_mul, mul_comm]
  have hs4 : HasSum (fun m : ℕ => b m * t ^ m) (b 0 * t ^ 0 + φ (curveOf x t)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hs3
  have hs5 : HasSum (fun m : ℕ => (FormalMultilinearSeries.ofScalars ℝ b m) (fun _ => t))
      (φ (curveOf x t) - c) := by
    have hval : b 0 * t ^ 0 + φ (curveOf x t) = φ (curveOf x t) - c := by
      simp [b]
      ring
    rw [← hval]
    refine hs4.congr_fun fun m => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact hs5.tsum_eq

private lemma finite_zeros_curveOf {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hspan : ∀ ψ : X →L[ℝ] ℝ, (∀ n, ψ (x n) = 0) → ψ = 0)
    {φ : X →L[ℝ] ℝ} (hφ : φ ≠ 0) (c : ℝ) :
    {t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) | φ (curveOf x t) = c}.Finite := by
  set Z : Set ℝ := {t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) | φ (curveOf x t) = c}
  by_contra hinf
  have hZinf : Z.Infinite := hinf
  let b : ℕ → ℝ := fun m => match m with | 0 => -c | n + 1 => φ (x n)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have hbound : ∀ m : ℕ, ‖p m‖ * ((1 : NNReal) : ℝ) ^ m ≤ max ‖c‖ ‖φ‖ := by
      intro m
      rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
      cases m with
      | zero =>
        simp only [b, norm_neg]
        exact le_max_left _ _
      | succ n =>
        simp only [b]
        calc ‖φ (x n)‖
            ≤ ‖φ‖ * ‖x n‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * 1 := by gcongr; exact hx n
          _ = ‖φ‖ := mul_one _
          _ ≤ max ‖c‖ ‖φ‖ := le_max_right _ _
    simpa using p.le_radius_of_bound (max ‖c‖ ‖φ‖) hbound
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (by norm_num) hrad
  have hball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall hp_pos).mono (by norm_num) hrad
  have hanal : AnalyticOnNhd ℝ p.sum (Metric.eball 0 1) := hball.analyticOnNhd
  rcases hZinf.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ ht => ht.1) with
    ⟨t₀, ht₀I, hacc⟩
  have ht₀_ball : t₀ ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    have habs : |t₀| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht₀I.1, ht₀I.2]
    exact ENNReal.ofReal_lt_one.mpr habs
  have hfreqZ : ∃ᶠ t in nhdsWithin t₀ {t₀}ᶜ, t ∈ Z := by
    rw [Filter.frequently_iff_neBot]
    have hc := accPt_iff_clusterPt.mp hacc
    rw [ClusterPt, ← inf_assoc] at hc
    exact hc
  have hfreq0 : ∃ᶠ t in nhdsWithin t₀ {t₀}ᶜ, p.sum t = 0 := by
    refine hfreqZ.mono fun t ht => ?_
    have habs : |t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.1.1, ht.1.2]
    rw [phi_curveOf_eq_series_sum hx φ c habs, ht.2, sub_self]
  have heqOn : Set.EqOn p.sum 0 (Metric.eball 0 1) :=
    hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball 0 1).isPreconnected ht₀_ball hfreq0
  have hevEq : p.sum =ᶠ[nhds 0] (fun _ => (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem (Metric.eball_mem_nhds 0 (by norm_num)) heqOn
  have hp_zero : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℝ)) p 0 :=
    hball.hasFPowerSeriesAt.congr hevEq
  have h0_zero : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℝ))
      (constFormalMultilinearSeries ℝ ℝ (0 : ℝ)) 0 :=
    hasFPowerSeriesAt_const
  have hp_eq : p = constFormalMultilinearSeries ℝ ℝ (0 : ℝ) :=
    hp_zero.eq_formalMultilinearSeries h0_zero
  have hbasis : ∀ n : ℕ, φ (x n) = 0 := by
    intro n
    have h1 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q (n + 1) (fun _ => (1 : ℝ)))
      hp_eq
    simpa [p, b, FormalMultilinearSeries.ofScalars_apply_eq, constFormalMultilinearSeries] using h1
  exact hφ (hspan φ hbasis)

private lemma lower_bound_from_seq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hspan : ∀ ψ : X →L[ℝ] ℝ, (∀ n, ψ (x n) = 0) → ψ = 0)
    (S : Set (Set X))
    (hS : ∀ H ∈ S, ∃ (φ : X →L[ℝ] ℝ) (c : ℝ), φ ≠ 0 ∧ ∀ y ∈ H, φ y = c)
    (hcov : ⋃₀ S = Set.univ) : Cardinal.continuum ≤ Cardinal.mk S := by
  let I : Set ℝ := Set.Icc (1 / 4 : ℝ) (1 / 2)
  have hsub : I ⊆ ⋃ H ∈ S, {t ∈ I | curveOf x t ∈ H} := by
    intro t htI
    have hmem : curveOf x t ∈ ⋃₀ S := by rw [hcov]; trivial
    rcases Set.mem_sUnion.mp hmem with ⟨H, hHS, htH⟩
    exact Set.mem_biUnion hHS ⟨htI, htH⟩
  have hfin : ∀ H : S, ({t ∈ I | curveOf x t ∈ (H : Set X)}).Finite := by
    rintro ⟨H, hHS⟩
    rcases hS H hHS with ⟨φ, c, hφ, hlevel⟩
    exact (finite_zeros_curveOf hx hspan hφ c).subset fun t ⟨htI, htH⟩ => ⟨htI, hlevel _ htH⟩
  have h1 : Cardinal.continuum ≤ Cardinal.mk (⋃ H ∈ S, {t ∈ I | curveOf x t ∈ H}) := by
    rw [← Cardinal.mk_Icc_real (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
    exact Cardinal.mk_le_mk_of_subset hsub
  have h2 : Cardinal.mk (⋃ H ∈ S, {t ∈ I | curveOf x t ∈ H}) ≤ Cardinal.mk S * Cardinal.aleph0 := by
    calc Cardinal.mk (⋃ H ∈ S, {t ∈ I | curveOf x t ∈ H})
        ≤ Cardinal.mk S * ⨆ H : S, Cardinal.mk ↑({t ∈ I | curveOf x t ∈ (H : Set X)}) :=
          Cardinal.mk_biUnion_le (fun H => {t ∈ I | curveOf x t ∈ H}) S
      _ ≤ Cardinal.mk S * Cardinal.aleph0 := by
          gcongr
          exact ciSup_le' fun H => (hfin H).lt_aleph0.le
  have hcont : Cardinal.continuum ≤ Cardinal.mk S * Cardinal.aleph0 := h1.trans h2
  by_cases hinf : Cardinal.aleph0 ≤ Cardinal.mk S
  · rwa [Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero] at hcont
  · have hle : Cardinal.mk S ≤ Cardinal.aleph0 := le_of_not_ge hinf
    have hsmall : Cardinal.mk S * Cardinal.aleph0 ≤ Cardinal.aleph0 := by
      calc Cardinal.mk S * Cardinal.aleph0
          ≤ Cardinal.aleph0 * Cardinal.aleph0 := by gcongr
        _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
    exact absurd (hcont.trans hsmall) (not_le_of_gt Cardinal.aleph0_lt_continuum)

private lemma lower_bound_general (𝕜 : Type) [RCLike 𝕜] (X : Type)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nontrivial X]
    (S : Set (Set X)) (hS : ∀ H ∈ S, IsHyperplaneIn 𝕜 H) (hcov : ⋃₀ S = Set.univ) :
    Cardinal.continuum ≤ Cardinal.mk S := by
  classical
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  let x : ℕ → X := fun n => if u n = 0 then 0 else (‖u n‖)⁻¹ • u n
  have hx_norm : ∀ n, ‖x n‖ ≤ 1 := by
    intro n
    dsimp [x]
    split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hu_eq : ∀ n, u n = ‖u n‖ • x n := by
    intro n
    dsimp [x]
    split_ifs with h0
    · simp [h0]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  have hspan : ∀ ψ : X →L[ℝ] ℝ, (∀ n, ψ (x n) = 0) → ψ = 0 := by
    intro ψ hψ
    have hψu : ∀ n, ψ (u n) = 0 := by
      intro n
      rw [hu_eq n, map_smul, hψ n, smul_zero]
    have hsub : Set.range u ⊆ ψ ⁻¹' {0} := by
      rintro _ ⟨n, rfl⟩
      exact hψu n
    have hcl : Set.univ ⊆ ψ ⁻¹' {0} := by
      rw [← hu.closure_eq]
      exact (isClosed_singleton.preimage ψ.continuous).closure_subset_iff.mpr hsub
    ext y
    exact hcl (Set.mem_univ y)
  exact lower_bound_from_seq hx_norm hspan S
    (fun H hHS => hyperplane_subset_real_levelSet 𝕜 (hS H hHS)) hcov

private lemma l2_nontrivial : Nontrivial L2 := by
  refine ⟨⟨lp.single 2 0 (1 : ℝ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun f : L2 => f 0) h
  simp [lp.single_apply] at h0

private lemma l2_upper_bound :
    ∃ S : Set (Set L2),
      (∀ H ∈ S, IsHyperplane H) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = Cardinal.continuum := by
  let _ : Nontrivial L2 := l2_nontrivial
  exact upper_bound_general ℝ L2

private lemma l2_lower_bound (S : Set (Set L2)) (hS : ∀ H ∈ S, IsHyperplane H)
    (hcov : ⋃₀ S = Set.univ) : Cardinal.continuum ≤ Cardinal.mk S := by
  let x : ℕ → L2 := fun n => lp.single 2 n (1 : ℝ)
  have hx_norm : ∀ n, ‖x n‖ ≤ 1 := by
    intro n
    simp [x]
  have hspan : ∀ ψ : L2 →L[ℝ] ℝ, (∀ n, ψ (x n) = 0) → ψ = 0 := by
    intro ψ hψ
    ext y
    have hs1 : HasSum (fun n : ℕ => lp.single 2 n (y n)) y :=
      lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) y
    have hs2 : HasSum (fun n : ℕ => ψ (lp.single 2 n (y n))) (ψ y) := ψ.hasSum hs1
    have hzero : HasSum (fun _ : ℕ => (0 : ℝ)) (ψ y) := by
      refine hs2.congr_fun fun n => ?_
      have hsmul : lp.single (E := fun _ : ℕ => ℝ) 2 n (y n) =
          (y n) • lp.single 2 n (1 : ℝ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, hψ n, smul_zero]
    exact hzero.unique hasSum_zero
  exact lower_bound_from_seq hx_norm hspan S
    (fun H hHS => hyperplane_subset_real_levelSet ℝ (hS H hHS)) hcov

end OMA.Mo330311C2

theorem OMA.solution : type_of% @OMA.S_mo_330311_c2.main :=
  ⟨⟨OMA.Mo330311C2.l2_upper_bound, OMA.Mo330311C2.l2_lower_bound⟩,
   fun 𝕜 _ X _ _ _ _ _ =>
     ⟨OMA.Mo330311C2.upper_bound_general 𝕜 X, OMA.Mo330311C2.lower_bound_general 𝕜 X⟩⟩
