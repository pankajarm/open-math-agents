import OMAStatements.S_mo_489123

namespace OMA.Mo489123

open OMA.S_mo_489123

/-! ### Part 1: Compact-open neighborhood depends only on a single compact set -/

lemma exists_compact_of_isOpen_continuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {U : Set C(X, Y)} (hU : IsOpen U) (hf : f ∈ U) :
    ∃ K : Set X, IsCompact K ∧ ∀ g : C(X, Y), (∀ x ∈ K, g x = f x) → g ∈ U := by
  induction hU with
  | basic S hS =>
    obtain ⟨K, hK, V, _hV, rfl⟩ := hS
    refine ⟨K, hK, fun g hg x hx => ?_⟩
    rw [hg x hx]
    exact hf hx
  | univ =>
    exact ⟨∅, isCompact_empty, fun _ _ => trivial⟩
  | inter U1 U2 _ _ ih1 ih2 =>
    obtain ⟨K1, hK1, h1⟩ := ih1 hf.1
    obtain ⟨K2, hK2, h2⟩ := ih2 hf.2
    exact ⟨K1 ∪ K2, hK1.union hK2, fun g hg =>
      ⟨h1 g (fun x hx => hg x (Or.inl hx)), h2 g (fun x hx => hg x (Or.inr hx))⟩⟩
  | sUnion T _ ih =>
    obtain ⟨U1, hU1T, hfU1⟩ := hf
    obtain ⟨K, hK, h1⟩ := ih U1 hU1T hfU1
    exact ⟨K, hK, fun g hg => ⟨U1, hU1T, h1 g hg⟩⟩

lemma exists_compact_of_isOpen_compactDiff {d k : ℕ} {f : CompactDiff d k}
    {U : Set (CompactDiff d k)} (hU : IsOpen U) (hf : f ∈ U) :
    ∃ K : Set (Space d), IsCompact K ∧
      ∀ g : CompactDiff d k,
        (∀ x ∈ K, forwardMap g x = forwardMap f x) →
        (∀ (j : Fin k), ∀ x ∈ K, derivativeMap g j x = derivativeMap f j x) →
        g ∈ U := by
  rw [isOpen_induced_iff] at hU
  obtain ⟨W, hW, rfl⟩ := hU
  rw [isOpen_prod_iff] at hW
  obtain ⟨W0, W1, hW0, hW1, hf0, hf1, hW_sub⟩ := hW (forwardMap f) (derivativeMap f) hf
  obtain ⟨K0, hK0, hK0_spec⟩ := exists_compact_of_isOpen_continuousMap hW0 hf0
  rw [isOpen_pi_iff] at hW1
  obtain ⟨I, V, hV_open, hV_sub⟩ := hW1 (derivativeMap f) hf1
  have hchoice : ∀ j : I, ∃ Kj : Set (Space d), IsCompact Kj ∧
      ∀ g : C(Space d, Space d [×(j.1.val + 1)]→L[ℝ] Space d),
        (∀ x ∈ Kj, g x = derivativeMap f j.1 x) → g ∈ V j.1 :=
    fun j => exists_compact_of_isOpen_continuousMap (hV_open j.1 j.2).1 (hV_open j.1 j.2).2
  choose Kj hKj hKj_spec using hchoice
  refine ⟨K0 ∪ ⋃ j : I, Kj j, hK0.union (isCompact_iUnion hKj), ?_⟩
  intro g hg0 hg1
  apply hW_sub
  refine ⟨hK0_spec (forwardMap g) (fun x hx => hg0 x (Or.inl hx)), ?_⟩
  apply hV_sub
  intro j hj
  exact hKj_spec ⟨j, hj⟩ (derivativeMap g j) (fun x hx => hg1 j x (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩)))

/-! ### Part 2: Smooth compactly supported bump diffeomorphism -/

noncomputable def bumpFun {d : ℕ} (c : Space d) : Space d → ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  fun x => b (∑ i : Fin (d + 1), (x i - c i) ^ 2)

lemma contDiff_bumpFun {d : ℕ} (c : Space d) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpFun c) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  refine (b.contDiff (n := (⊤ : ℕ∞))).comp (f := fun x : Space d => ∑ i : Fin (d + 1), (x i - c i) ^ 2) ?_
  refine ContDiff.sum fun i _ => ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).contDiff).sub contDiff_const).pow 2

lemma bumpFun_self {d : ℕ} (c : Space d) : bumpFun c c = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  change b (∑ i : Fin (d + 1), (c i - c i) ^ 2) = 1
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
  exact b.one_of_mem_closedBall (by simp [b])

lemma bumpFun_eq_zero_of_norm_gt {d : ℕ} (c x : Space d) (hx : 1 < ‖x - c‖) :
    bumpFun c x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  change b (∑ i : Fin (d + 1), (x i - c i) ^ 2) = 0
  apply b.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hex : ∃ i : Fin (d + 1), 1 < ‖x i - c i‖ := by
    by_contra h
    push Not at h
    have hle : ‖x - c‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr h
    linarith
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ (x i - c i) ^ 2 := by
    rw [Real.norm_eq_abs] at hi
    nlinarith [sq_abs (x i - c i)]
  have hle : (x i - c i) ^ 2 ≤ ∑ j : Fin (d + 1), (x j - c j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - c j)) (Finset.mem_univ i)
  linarith

lemma exists_bumpDiff {d k : ℕ} (c : Space d) :
    ∃ g : CompactDiff d k,
      g.homeomorph c ≠ c ∧
      ∀ x : Space d, x ∉ Metric.closedBall c 1 → g.homeomorph x = x := by
  -- Bound the 0-th partial derivative of bumpFun c on closedBall c 1
  let e0 : Space d := Pi.single 0 1
  have hcont_df : Continuous (fun x : Space d => fderiv ℝ (bumpFun c) x e0) := by
    have h1 : Continuous (fderiv ℝ (bumpFun c)) :=
      (contDiff_bumpFun c).continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn hcont_df.continuousOn
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hbound : ∀ x : Space d, ‖fderiv ℝ (bumpFun c) x e0‖ ≤ M' := by
    intro x
    by_cases hx : x ∈ Metric.closedBall c 1
    · exact (hM x hx).trans (le_max_left M 0)
    · have hgt : 1 < ‖x - c‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        linarith
      have hopen : IsOpen {y : Space d | 1 < ‖y - c‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : bumpFun c =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact bumpFun_eq_zero_of_norm_gt c y hy
      rw [hev.fderiv_eq]
      simp [hM'_nonneg]
  let ε : ℝ := 1 / (2 * M' + 1)
  have hε_pos : 0 < ε := by positivity
  let gFun : Space d → Space d := fun x => x + (ε * bumpFun c x) • e0
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gFun :=
    contDiff_id.add ((contDiff_const.mul (contDiff_bumpFun c)).smul contDiff_const)
  -- For each x, fderiv gFun x v = v + (ε * fderiv (bumpFun c) x v) • e0
  have hg_fderiv : ∀ x : Space d,
      fderiv ℝ gFun x =
        ContinuousLinearMap.id ℝ (Space d) +
        (ε • fderiv ℝ (bumpFun c) x).smulRight e0 := by
    intro x
    have hd1 : HasFDerivAt (fun y : Space d => y) (ContinuousLinearMap.id ℝ (Space d)) x :=
      hasFDerivAt_id x
    have hd2 : HasFDerivAt (fun y : Space d => (ε * bumpFun c y) • e0)
        ((ε • fderiv ℝ (bumpFun c) x).smulRight e0) x := by
      have hψ : HasFDerivAt (bumpFun c) (fderiv ℝ (bumpFun c) x) x :=
        ((contDiff_bumpFun c).differentiable (by simp) x).hasFDerivAt
      simpa [ContinuousLinearMap.smulRight_apply] using (hψ.const_mul ε).smul_const e0
    exact (hd1.add hd2).fderiv
  have hα_ge : ∀ x : Space d, (1 : ℝ) / 2 ≤ 1 + ε * fderiv ℝ (bumpFun c) x e0 := by
    intro x
    have h1 : |fderiv ℝ (bumpFun c) x e0| ≤ M' := by
      simpa [Real.norm_eq_abs] using hbound x
    have h2 : -M' ≤ fderiv ℝ (bumpFun c) x e0 := (abs_le.mp h1).1
    have h3 : - (ε * M') ≤ ε * fderiv ℝ (bumpFun c) x e0 := by
      nlinarith
    have h4 : ε * M' ≤ 1 / 2 := by
      simp only [ε]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  -- 1D slice monotonicity & surjectivity
  have hg_bij : Function.Bijective gFun := by
    constructor
    · -- Injective
      intro x y hxy
      have hcoord_ne : ∀ i : Fin (d + 1), i ≠ 0 → x i = y i := by
        intro i hi
        have := congr_fun hxy i
        simp [gFun, e0, Pi.single_eq_of_ne hi] at this
        exact this
      have hy_upd : y = Function.update x 0 (y 0) := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [Function.update_of_ne hi, hcoord_ne i hi]
      let φ : ℝ → ℝ := fun t => t + ε * bumpFun c (Function.update x 0 t)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (1 + ε * fderiv ℝ (bumpFun c) (Function.update x 0 t) e0) t := by
        intro t
        have hupd : HasDerivAt (fun u : ℝ => Function.update x 0 u) e0 t := by
          rw [hasDerivAt_pi]
          intro i
          by_cases hi : i = 0
          · subst hi; simp only [e0, Function.update_self, Pi.single_eq_same]; exact hasDerivAt_id' t
          · simp only [e0, Function.update_of_ne hi, Pi.single_eq_of_ne hi]; exact hasDerivAt_const t (x i)
        have hψ : HasFDerivAt (bumpFun c) (fderiv ℝ (bumpFun c) (Function.update x 0 t))
            (Function.update x 0 t) :=
          ((contDiff_bumpFun c).differentiable (by simp) _).hasFDerivAt
        have hcomp := hψ.comp_hasDerivAt t hupd
        exact (hasDerivAt_id' t).add (hcomp.const_mul ε)
      have hφ_strict : StrictMono φ :=
        strictMono_of_deriv_pos fun t => by
          rw [(hφ_deriv t).deriv]
          linarith [hα_ge (Function.update x 0 t)]
      have hφ_eq : φ (x 0) = φ (y 0) := by
        have h0 := congr_fun hxy 0
        simp only [gFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Pi.single_eq_same, mul_one] at h0
        have hx_upd : Function.update x 0 (x 0) = x := Function.update_eq_self 0 x
        simpa [φ, hx_upd, ← hy_upd] using h0
      have h0_eq : x 0 = y 0 := hφ_strict.injective hφ_eq
      rw [hy_upd, ← h0_eq, Function.update_eq_self]
    · -- Surjective
      intro y
      let φ : ℝ → ℝ := fun t => t + ε * bumpFun c (Function.update y 0 t)
      have hφ_cont : Continuous φ :=
        continuous_id.add (continuous_const.mul ((contDiff_bumpFun c).continuous.comp
          (continuous_pi fun i => by
            by_cases hi : i = 0
            · subst hi; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hi]; exact continuous_const)))
      have hψ_le : ∀ z : Space d, |bumpFun c z| ≤ 1 := by
        intro z
        let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
        have h0 : 0 ≤ bumpFun c z := b.nonneg
        have h1 : bumpFun c z ≤ 1 := b.le_one
        rw [abs_of_nonneg h0]; exact h1
      have hlow : φ (y 0 - (ε + 1)) ≤ y 0 := by
        have := (abs_le.mp (hψ_le (Function.update y 0 (y 0 - (ε + 1))))).2
        simp only [φ]; nlinarith
      have hhigh : y 0 ≤ φ (y 0 + (ε + 1)) := by
        have := (abs_le.mp (hψ_le (Function.update y 0 (y 0 + (ε + 1))))).1
        simp only [φ]; nlinarith
      have hmem : y 0 ∈ Set.Icc (φ (y 0 - (ε + 1))) (φ (y 0 + (ε + 1))) := ⟨hlow, hhigh⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : y 0 - (ε + 1) ≤ y 0 + (ε + 1))
        hφ_cont.continuousOn hmem
      refine ⟨Function.update y 0 t, ?_⟩
      ext i
      by_cases hi : i = 0
      · subst hi
        simpa [gFun, e0, φ] using ht
      · simp [gFun, e0, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  let gEquiv : Space d ≃ Space d := Equiv.ofBijective gFun hg_bij
  -- Smoothness of gEquiv.symm via inverse function theorem
  have hg_symm_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gEquiv.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := gEquiv.symm y
    let L : Space d →L[ℝ] ℝ := ε • fderiv ℝ (bumpFun c) x
    let α : ℝ := L e0
    have hα_pos : 0 < 1 + α := by
      have := hα_ge x
      simp only [α, L, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      linarith
    let f' : Space d ≃L[ℝ] Space d :=
      ContinuousLinearEquiv.equivOfInverse
        (ContinuousLinearMap.id ℝ (Space d) + L.smulRight e0)
        (ContinuousLinearMap.id ℝ (Space d) - ((1 + α)⁻¹ • L).smulRight e0)
        (fun v => by
          ext i
          simp only [FunLike.coe_add, FunLike.coe_sub,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
            FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            map_add, map_smul, smul_eq_mul]
          have hne : 1 + α ≠ 0 := ne_of_gt hα_pos
          change v i - (1 + α)⁻¹ * L v * e0 i + L v * (e0 i - (1 + α)⁻¹ * α * e0 i) = v i
          field_simp; ring)
        (fun w => by
          ext i
          simp only [FunLike.coe_add, FunLike.coe_sub,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
            FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            map_sub, map_smul, smul_eq_mul]
          have hne : 1 + α ≠ 0 := ne_of_gt hα_pos
          change w i + L w * e0 i - (1 + α)⁻¹ * L w * (e0 i + α * e0 i) = w i
          field_simp; ring)
    have hf' : HasStrictFDerivAt gFun (f' : Space d →L[ℝ] Space d) x := by
      have h1 : HasStrictFDerivAt gFun (fderiv ℝ gFun x) x :=
        (hg_smooth.contDiffAt).hasStrictFDerivAt (by simp)
      rw [hg_fderiv x] at h1
      exact h1
    let loc := hf'.toOpenPartialHomeomorph gFun
    have hloc_smooth : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) loc.symm (gFun x) :=
      (hg_smooth.contDiffAt).to_localInverse hf'.hasFDerivAt (by simp)
    have hgx : gFun x = y := gEquiv.apply_symm_apply y
    have hmem_t : y ∈ loc.target := by
      rw [← hgx]
      exact loc.map_source hf'.mem_toOpenPartialHomeomorph_source
    have hev : gEquiv.symm =ᶠ[nhds y] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds hmem_t] with z hz
      have h1 : gFun (loc.symm z) = z := loc.right_inv hz
      exact gEquiv.injective (by simpa [gEquiv] using (gEquiv.apply_symm_apply z).trans h1.symm)
    rw [hgx] at hloc_smooth
    exact hloc_smooth.congr_of_eventuallyEq hev
  let gHomeo : Space d ≃ₜ Space d :=
    { toEquiv := gEquiv
      continuous_toFun := hg_smooth.continuous
      continuous_invFun := hg_symm_smooth.continuous }
  have hk_le : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  refine ⟨⟨gHomeo, hg_smooth.of_le hk_le, hg_symm_smooth.of_le hk_le,
    ⟨Metric.closedBall c 1, isCompact_closedBall c 1, fun x hx => ?_⟩⟩, ?_, ?_⟩
  · have hgt : 1 < ‖x - c‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx; linarith
    change gFun x = x
    simp [gFun, bumpFun_eq_zero_of_norm_gt c x hgt]
  · change gFun c ≠ c
    intro heq
    have h0 := congr_fun heq 0
    simp only [gFun, bumpFun_self, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      e0, Pi.single_eq_same] at h0
    linarith
  · intro x hx
    have hgt : 1 < ‖x - c‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx; linarith
    change gFun x = x
    simp [gFun, bumpFun_eq_zero_of_norm_gt c x hgt]

end OMA.Mo489123

theorem OMA.solution : type_of% @OMA.S_mo_489123.main := by
  intro d k _hk
  apply IsMeagre.mono (Set.subset_univ _)
  let C : ℕ → Set (OMA.S_mo_489123.CompactDiff d k) := fun N =>
    {f | ∀ x : OMA.S_mo_489123.Space d, (N : ℝ) ≤ ‖x‖ → f.homeomorph x = x}
  have huniv : (Set.univ : Set (OMA.S_mo_489123.CompactDiff d k)) = ⋃ N : ℕ, C N := by
    ext f
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff, C, Set.mem_ofPred_eq]
    obtain ⟨K, hK, hK_fix⟩ := f.support
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : OMA.S_mo_489123.Space d)
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine ⟨N, fun x hx => hK_fix x fun hxK => ?_⟩
    have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hxK
    linarith
  rw [huniv]
  refine isMeagre_iUnion fun N => ?_
  have hclosed : IsClosed (C N) := by
    have hCeq : C N = ⋂ x : {x : OMA.S_mo_489123.Space d // (N : ℝ) ≤ ‖x‖},
        (fun f : OMA.S_mo_489123.CompactDiff d k => OMA.S_mo_489123.forwardMap f x.1) ⁻¹' {x.1} := by
      ext f; simp [C, OMA.S_mo_489123.forwardMap]
    rw [hCeq]
    refine isClosed_iInter fun x => isClosed_singleton.preimage ?_
    have hcont_fwd : Continuous (OMA.S_mo_489123.forwardMap (d := d) (k := k)) :=
      continuous_fst.comp (continuous_induced_dom (f := OMA.S_mo_489123.topologyData (d := d) (k := k)))
    exact (continuous_eval_const x.1).comp hcont_fwd
  have hint : interior (C N) = ∅ := by
    ext f
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hf_int
    obtain ⟨K_all, hK_all, hK_spec⟩ :=
      OMA.Mo489123.exists_compact_of_isOpen_compactDiff isOpen_interior hf_int
    obtain ⟨K_f, hK_f, hKf_fix⟩ := f.support
    obtain ⟨R1, hR1⟩ := hK_all.isBounded.subset_closedBall (0 : OMA.S_mo_489123.Space d)
    obtain ⟨R2, hR2⟩ := hK_f.isBounded.subset_closedBall (0 : OMA.S_mo_489123.Space d)
    let R : ℝ := max (N : ℝ) (max (max R1 R2) 0) + 4
    let c : OMA.S_mo_489123.Space d := R • Pi.single 0 1
    have hR_ge_N : (N : ℝ) ≤ R := by
      have : (N : ℝ) ≤ max (N : ℝ) (max (max R1 R2) 0) := le_max_left _ _
      linarith
    have hR_pos : 0 < R := by
      have : 0 ≤ max (N : ℝ) (max (max R1 R2) 0) := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hc_norm : ‖c‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_pos), Pi.norm_single, norm_one, mul_one]
    obtain ⟨g, hgc_ne, hg_fix⟩ := OMA.Mo489123.exists_bumpDiff (d := d) (k := k) c
    let h : OMA.S_mo_489123.CompactDiff d k :=
      { homeomorph := f.homeomorph.trans g.homeomorph
        smooth := g.smooth.comp f.smooth
        smooth_symm := f.smooth_symm.comp g.smooth_symm
        support := ⟨K_f ∪ Metric.closedBall c 1, hK_f.union (isCompact_closedBall c 1),
          fun x hx => by
            have hx1 : x ∉ K_f := fun h1 => hx (Or.inl h1)
            have hx2 : x ∉ Metric.closedBall c 1 := fun h2 => hx (Or.inr h2)
            change g.homeomorph (f.homeomorph x) = x
            rw [hKf_fix x hx1, hg_fix x hx2]⟩ }
    -- h agrees with f on the open ball V = Metric.ball 0 (R - 2) ⊇ K_all
    have hV_eq : ∀ x ∈ Metric.ball (0 : OMA.S_mo_489123.Space d) (R - 2),
        h.homeomorph x = f.homeomorph x := by
      intro x hx
      have hfx_norm : ‖f.homeomorph x‖ < R - 2 := by
        by_cases hxf : x ∈ K_f
        · have hfx_in : f.homeomorph x ∈ K_f := by
            by_contra hnot
            have := hKf_fix (f.homeomorph x) hnot
            -- f is injective: f(f(x)) = f(x) → f(x) = x ∈ K_f, contradiction!
            exact hnot ((f.homeomorph.injective this).symm ▸ hxf)
          have hle : ‖f.homeomorph x‖ ≤ R2 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hR2 hfx_in
          have hR2_le : R2 ≤ max (N : ℝ) (max (max R1 R2) 0) :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
          linarith
        · rw [hKf_fix x hxf]
          simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hfx_out : f.homeomorph x ∉ Metric.closedBall c 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖c‖ - ‖f.homeomorph x‖ ≤ ‖f.homeomorph x - c‖ := by
          have := norm_sub_norm_le c (f.homeomorph x)
          rwa [norm_sub_rev] at this
        linarith
      exact hg_fix (f.homeomorph x) hfx_out
    have hK_sub_V : K_all ⊆ Metric.ball (0 : OMA.S_mo_489123.Space d) (R - 2) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      have hle : ‖x‖ ≤ R1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR1 hx
      have hR1_le : R1 ≤ max (N : ℝ) (max (max R1 R2) 0) :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith
    have hh_mem : h ∈ interior (C N) := by
      apply hK_spec h
      · intro x hx
        exact hV_eq x (hK_sub_V hx)
      · intro j x hx
        change iteratedFDeriv ℝ (j.val + 1) (h.homeomorph : OMA.S_mo_489123.Space d → OMA.S_mo_489123.Space d) x =
          iteratedFDeriv ℝ (j.val + 1) (f.homeomorph : OMA.S_mo_489123.Space d → OMA.S_mo_489123.Space d) x
        have hev : (h.homeomorph : OMA.S_mo_489123.Space d → OMA.S_mo_489123.Space d) =ᶠ[nhds x]
            (f.homeomorph : OMA.S_mo_489123.Space d → OMA.S_mo_489123.Space d) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (hK_sub_V hx)] with y hy
          exact hV_eq y hy
        exact (hev.iteratedFDeriv ℝ (j.val + 1)).self_of_nhds
    have hh_CN : h ∈ C N := interior_subset hh_mem
    have hhc : h.homeomorph c = c := hh_CN c (by rw [hc_norm]; exact hR_ge_N)
    have hc_not_Kf : c ∉ K_f := by
      intro hmem
      have hle : ‖c‖ ≤ R2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR2 hmem
      have hR2_le : R2 ≤ max (N : ℝ) (max (max R1 R2) 0) :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith
    have hfc : f.homeomorph c = c := hKf_fix c hc_not_Kf
    have hgc : g.homeomorph c = c := by
      change g.homeomorph (f.homeomorph c) = c at hhc
      rwa [hfc] at hhc
    exact hgc_ne hgc
  have hnd : IsNowhereDense (C N) := by
    rw [IsNowhereDense, hclosed.closure_eq, hint]
  exact hnd.isMeagre
