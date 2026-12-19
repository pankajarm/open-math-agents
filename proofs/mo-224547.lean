import OMAStatements.S_mo_224547

open scoped Manifold ContDiff
open OMA.S_mo_224547

private noncomputable def proj : ℂ →+ Torus where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' z w := by simp [Prod.mk_add_mk]

private lemma proj_continuous : Continuous proj :=
  (continuous_quotient_mk'.comp Complex.continuous_re).prodMk
    (continuous_quotient_mk'.comp Complex.continuous_im)

private lemma proj_surjective : Function.Surjective proj := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨⟨x, y⟩, rfl⟩

private lemma proj_isOpenMap : IsOpenMap proj := by
  have h1 : IsOpenMap (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe
  have h2 : IsOpenMap (fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))) :=
    h1.prodMap h1
  have h3 : proj = (fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), (p.2 : AddCircle (1 : ℝ)))) ∘
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rw [h3]
  exact h2.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap

private lemma proj_eq_iff (z w : ℂ) :
    proj z = proj w ↔ ∃ m n : ℤ, z - w = (m : ℂ) + (n : ℂ) * Complex.I := by
  change ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ))) =
      ((w.re : AddCircle (1 : ℝ)), (w.im : AddCircle (1 : ℝ))) ↔ _
  rw [Prod.ext_iff, QuotientAddGroup.eq, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨-m, -n, ?_⟩
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Int.cast_neg, Complex.neg_re, Complex.neg_im, Complex.intCast_re, Complex.intCast_im,
        mul_zero, mul_one, sub_zero, add_zero]
      simp only [zsmul_eq_mul, mul_one] at hm
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Int.cast_neg, Complex.neg_re, Complex.neg_im, Complex.intCast_re, Complex.intCast_im,
        mul_zero, mul_one, add_zero, zero_add]
      simp only [zsmul_eq_mul, mul_one] at hn
      linarith
  · rintro ⟨m, n, h⟩
    refine ⟨⟨-m, ?_⟩, ⟨-n, ?_⟩⟩
    · have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.intCast_im, mul_zero, mul_one, sub_zero, add_zero] at hre
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      linarith
    · have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, mul_zero, mul_one, add_zero, zero_add] at him
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      linarith

private def box (z₀ : ℂ) : Set ℂ :=
  {z : ℂ | |z.re - z₀.re| < 1 / 4 ∧ |z.im - z₀.im| < 1 / 4}

private lemma isOpen_box (z₀ : ℂ) : IsOpen (box z₀) :=
  (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const)

private lemma mem_box_self (z₀ : ℂ) : z₀ ∈ box z₀ := by
  simp [box]

private lemma proj_injOn_box (z₀ : ℂ) : Set.InjOn proj (box z₀) := by
  intro z hz w hw hzw
  obtain ⟨m, n, hmn⟩ := (proj_eq_iff z w).mp hzw
  have hre : (m : ℝ) = z.re - w.re := by
    have := congrArg Complex.re hmn
    simpa using this.symm
  have him : (n : ℝ) = z.im - w.im := by
    have := congrArg Complex.im hmn
    simpa using this.symm
  have hm_abs : |(m : ℝ)| < 1 := by
    rw [hre]
    have h1 := hz.1; have h2 := hw.1
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  have hn_abs : |(n : ℝ)| < 1 := by
    rw [him]
    have h1 := hz.2; have h2 := hw.2
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  have hm0 : m = 0 := by
    have : |(m : ℤ)| < 1 := by exact_mod_cast hm_abs
    rw [abs_lt] at this; omega
  have hn0 : n = 0 := by
    have : |(n : ℤ)| < 1 := by exact_mod_cast hn_abs
    rw [abs_lt] at this; omega
  rw [hm0, hn0] at hmn
  simp only [Int.cast_zero, zero_mul, add_zero, sub_eq_zero] at hmn
  exact hmn

private noncomputable def boxChart (z₀ : ℂ) : OpenPartialHomeomorph Torus ℂ :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Set.InjOn.toPartialEquiv proj (box z₀) (proj_injOn_box z₀))
    proj_continuous.continuousOn
    (proj_isOpenMap.domRestrict (isOpen_box z₀))
    (isOpen_box z₀)).symm

private lemma boxChart_symm_apply (z₀ z : ℂ) : (boxChart z₀).symm z = proj z := rfl

private lemma boxChart_target (z₀ : ℂ) : (boxChart z₀).target = box z₀ := rfl

private lemma boxChart_source (z₀ : ℂ) : (boxChart z₀).source = proj '' box z₀ := rfl

private lemma proj_mem_boxChart_source (z₀ : ℂ) : proj z₀ ∈ (boxChart z₀).source :=
  ⟨z₀, mem_box_self z₀, rfl⟩

private lemma proj_boxChart_apply (z₀ : ℂ) {p : Torus} (hp : p ∈ (boxChart z₀).source) :
    proj (boxChart z₀ p) = p :=
  (boxChart z₀).left_inv hp

private lemma discrete_ker_proj :
    ∀ {U : Set ℂ}, IsOpen U → ∀ {g : ℂ → ℂ}, ContinuousOn g U →
      (∀ z ∈ U, proj (g z) = 0) → ∀ z ∈ U, g =ᶠ[nhds z] fun _ => g z := by
  intro U hU g hg h0 z hz
  have hcont : ContinuousAt g z := hg.continuousAt (hU.mem_nhds hz)
  have hopen : IsOpen {w : ℂ | |w.re - (g z).re| < 1 / 2 ∧ |w.im - (g z).im| < 1 / 2} :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const)
  have hmem : g z ∈ {w : ℂ | |w.re - (g z).re| < 1 / 2 ∧ |w.im - (g z).im| < 1 / 2} := by
    simp
  filter_upwards [hU.mem_nhds hz, hcont.preimage_mem_nhds (hopen.mem_nhds hmem)] with w hw hgw
  have hpw : proj (g w) = proj (g z) := by rw [h0 w hw, h0 z hz]
  obtain ⟨m, n, hmn⟩ := (proj_eq_iff (g w) (g z)).mp hpw
  have hre : (m : ℝ) = (g w).re - (g z).re := by
    have := congrArg Complex.re hmn; simpa using this.symm
  have him : (n : ℝ) = (g w).im - (g z).im := by
    have := congrArg Complex.im hmn; simpa using this.symm
  have hm0 : m = 0 := by
    have : |(m : ℝ)| < 1 := by rw [hre]; linarith [hgw.1]
    have : |(m : ℤ)| < 1 := by exact_mod_cast this
    rw [abs_lt] at this; omega
  have hn0 : n = 0 := by
    have : |(n : ℝ)| < 1 := by rw [him]; linarith [hgw.2]
    have : |(n : ℤ)| < 1 := by exact_mod_cast this
    rw [abs_lt] at this; omega
  rw [hm0, hn0] at hmn
  simp only [Int.cast_zero, zero_mul, add_zero, sub_eq_zero] at hmn
  exact hmn

private noncomputable def torusCharts : ChartedSpace ℂ Torus where
  atlas := Set.range boxChart
  chartAt p := boxChart (Classical.choose (proj_surjective p))
  mem_chart_source p := by
    have h := Classical.choose_spec (proj_surjective p)
    have hmem := proj_mem_boxChart_source (Classical.choose (proj_surjective p))
    rwa [h] at hmem
  chart_mem_atlas p := ⟨_, rfl⟩

private lemma torus_isManifold :
    letI := torusCharts
    IsManifold 𝓘(ℂ) ω Torus := by
  let := torusCharts
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω Torus ?_
  intro e₁ e₂ he₁ he₂
  rcases he₁ with ⟨z₁, rfl⟩
  rcases he₂ with ⟨z₂, rfl⟩
  intro z hz
  have hU : IsOpen ((boxChart z₁).symm.trans (boxChart z₂)).source :=
    ((boxChart z₁).symm.trans (boxChart z₂)).open_source
  have hcont : ContinuousOn (fun w => boxChart z₂ (proj w) - w)
      ((boxChart z₁).symm.trans (boxChart z₂)).source :=
    ((boxChart z₁).symm.trans (boxChart z₂)).continuousOn.sub continuousOn_id
  have h0 : ∀ w ∈ ((boxChart z₁).symm.trans (boxChart z₂)).source,
      proj (boxChart z₂ (proj w) - w) = 0 := by
    intro w hw
    have hw2 : proj w ∈ (boxChart z₂).source := hw.2
    rw [map_sub, proj_boxChart_apply z₂ hw2, sub_self]
  have hev := discrete_ker_proj hU hcont h0 z hz.1
  have hconst : ((boxChart z₁).symm.trans (boxChart z₂)) =ᶠ[nhds z]
      fun w => w + (boxChart z₂ (proj z) - z) := by
    filter_upwards [hev] with w hw
    change boxChart z₂ (proj w) = w + (boxChart z₂ (proj z) - z)
    linear_combination hw
  have hdiff : ContDiffAt ℂ ω (fun w => w + (boxChart z₂ (proj z) - z)) z :=
    contDiffAt_id.add contDiffAt_const
  exact (hdiff.congr_of_eventuallyEq hconst).contDiffWithinAt

private lemma doubling_continuous : Continuous doubling := by
  have h : (doubling : Torus → Torus) = fun p => p + p := funext fun p => two_nsmul p
  rw [h]
  exact continuous_id.add continuous_id

private lemma doubling_contMDiff :
    letI := torusCharts
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling := by
  let := torusCharts
  intro p
  rw [contMDiffAt_iff]
  refine ⟨doubling_continuous.continuousAt, ?_⟩
  let z₁ := Classical.choose (proj_surjective p)
  let z₂ := Classical.choose (proj_surjective (doubling p))
  let U := (boxChart z₁).target ∩ (boxChart z₁).symm ⁻¹' (doubling ⁻¹' (boxChart z₂).source)
  have hU : IsOpen U :=
    (boxChart z₁).continuousOn_symm.isOpen_inter_preimage (boxChart z₁).open_target
      ((boxChart z₂).open_source.preimage doubling_continuous)
  have hz_mem : boxChart z₁ p ∈ U := by
    refine ⟨(boxChart z₁).map_source (torusCharts.mem_chart_source p), ?_⟩
    change doubling ((boxChart z₁).symm (boxChart z₁ p)) ∈ (boxChart z₂).source
    rw [boxChart_symm_apply, proj_boxChart_apply z₁ (torusCharts.mem_chart_source p)]
    exact torusCharts.mem_chart_source (doubling p)
  have hcont : ContinuousOn (fun w => boxChart z₂ (doubling (proj w)) - 2 * w) U := by
    refine ((boxChart z₂).continuousOn.comp
      (doubling_continuous.comp proj_continuous).continuousOn
      (fun w hw => hw.2)).sub (continuousOn_const.mul continuousOn_id)
  have h0 : ∀ w ∈ U, proj (boxChart z₂ (doubling (proj w)) - 2 * w) = 0 := by
    intro w hw
    have hw2 : doubling (proj w) ∈ (boxChart z₂).source := hw.2
    rw [map_sub, proj_boxChart_apply z₂ hw2]
    have h2 : proj (2 * w) = doubling (proj w) := by
      rw [two_mul, map_add]
      exact (two_nsmul (proj w)).symm
    rw [h2, sub_self]
  have hev := discrete_ker_proj hU hcont h0 (boxChart z₁ p) hz_mem
  have hconst : (fun w => boxChart z₂ (doubling ((boxChart z₁).symm w))) =ᶠ[nhds (boxChart z₁ p)]
      fun w => 2 * w + (boxChart z₂ (doubling (proj (boxChart z₁ p))) - 2 * boxChart z₁ p) := by
    filter_upwards [hev] with w hw
    change boxChart z₂ (doubling (proj w)) = _
    linear_combination hw
  have hdiff : ContDiffAt ℂ ω
      (fun w => 2 * w + (boxChart z₂ (doubling (proj (boxChart z₁ p))) - 2 * boxChart z₁ p))
      (boxChart z₁ p) :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  exact (hdiff.congr_of_eventuallyEq hconst).contDiffWithinAt

private lemma doubling_ker_finite : Finite doubling.ker := by
  have hsub : ∀ p : doubling.ker,
      p.1.1 ∈ ({(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set _) ∧
      p.1.2 ∈ ({(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set _) := by
    rintro ⟨⟨a, b⟩, hab⟩
    have h2 : (2 : ℕ) • a = 0 ∧ (2 : ℕ) • b = 0 := by
      simpa [doubling, Prod.ext_iff] using hab
    have hcircle : ∀ x : AddCircle (1 : ℝ), (2 : ℕ) • x = 0 →
        x = 0 ∨ x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      intro x hx
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hk
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        refine ⟨m, ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        push_cast at hk
        linarith
      · right
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨-m, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
        push_cast at hk
        linarith
    exact ⟨hcircle a h2.1, hcircle b h2.2⟩
  let S : Set Torus :=
    {(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} ×ˢ
    {(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}
  have hSfin : S.Finite := (Set.finite_singleton _ |>.insert _).prod (Set.finite_singleton _ |>.insert _)
  have hsub' : (doubling.ker : Set Torus) ⊆ S := fun p hp => hsub ⟨p, hp⟩
  exact (hSfin.subset hsub').to_subtype

private lemma doubling_surjective : Function.Surjective doubling := by
  intro p
  obtain ⟨z, rfl⟩ := proj_surjective p
  refine ⟨proj (z / 2), ?_⟩
  change (2 : ℕ) • proj (z / 2) = proj z
  rw [two_nsmul, ← map_add, add_halves]

private lemma doubling_isAddQuotientCoveringMap :
    IsAddQuotientCoveringMap doubling doubling.ker where
  eq_coinduced :=
    (doubling_continuous.isClosedMap.isQuotientMap doubling_continuous doubling_surjective).eq_coinduced
  surjective := doubling_surjective
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      have hker : e₁ - e₂ ∈ doubling.ker := by
        show doubling (e₁ - e₂) = 0
        rw [map_sub, h, sub_self]
      refine ⟨⟨e₁ - e₂, hker⟩, ?_⟩
      change (e₁ - e₂) + e₂ = e₁
      abel
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change doubling (g + e₂) = doubling e₂
      rw [map_add, show doubling g = 0 from hg, zero_add]
  disjoint e := by
    obtain ⟨z, rfl⟩ := proj_surjective e
    refine ⟨(boxChart z).source, (boxChart z).open_source.mem_nhds (proj_mem_boxChart_source z), ?_⟩
    rintro ⟨g, hg⟩ ⟨_, ⟨p, hp, rfl⟩, hgp⟩
    obtain ⟨w₁, hw₁, rfl⟩ := hp
    obtain ⟨w₂, hw₂, hw₂eq⟩ := hgp
    have hg_eq : g = proj (w₂ - w₁) := by
      have : g + proj w₁ = proj w₂ := hw₂eq.symm
      rw [map_sub, ← this]
      abel
    have h2 : proj (2 * (w₂ - w₁)) = 0 := by
      have : doubling (proj (w₂ - w₁)) = 0 := hg_eq ▸ hg
      rwa [two_mul, map_add, ← two_nsmul]
    obtain ⟨m, n, hmn⟩ := (proj_eq_iff (2 * (w₂ - w₁)) 0).mp (by simpa using h2)
    rw [sub_zero] at hmn
    have hre : (m : ℝ) = 2 * (w₂.re - w₁.re) := by
      have := congrArg Complex.re hmn; simpa using this.symm
    have him : (n : ℝ) = 2 * (w₂.im - w₁.im) := by
      have := congrArg Complex.im hmn; simpa using this.symm
    have hm0 : m = 0 := by
      have h1 := hw₁.1; have h2 := hw₂.1
      rw [abs_lt] at h1 h2
      have : |(m : ℝ)| < 1 := by rw [hre, abs_lt]; constructor <;> linarith
      have : |(m : ℤ)| < 1 := by exact_mod_cast this
      rw [abs_lt] at this; omega
    have hn0 : n = 0 := by
      have h1 := hw₁.2; have h2 := hw₂.2
      rw [abs_lt] at h1 h2
      have : |(n : ℝ)| < 1 := by rw [him, abs_lt]; constructor <;> linarith
      have : |(n : ℤ)| < 1 := by exact_mod_cast this
      rw [abs_lt] at this; omega
    rw [hm0, hn0] at hmn
    simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hmn
    apply Subtype.ext
    change g = 0
    rw [hg_eq, hmn, map_zero]

private lemma no_section_doubling :
    ¬ ∃ t : Torus → Torus, Continuous t ∧ Function.RightInverse t doubling := by
  rintro ⟨t, ht, hinv⟩
  let g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun x => (t (x, 0)).1
  have hg : Continuous g := continuous_fst.comp (ht.comp (continuous_id.prodMk continuous_const))
  have hginv : ∀ x : AddCircle (1 : ℝ), (2 : ℕ) • g x = x := by
    intro x
    have := congrArg Prod.fst (hinv (x, 0))
    simpa [doubling, g] using this
  let δ : ℝ → AddCircle (1 : ℝ) := fun u => g (u : AddCircle (1 : ℝ)) - ((u / 2 : ℝ) : AddCircle (1 : ℝ))
  have hδ : Continuous δ :=
    (hg.comp continuous_quotient_mk').sub
      (continuous_quotient_mk'.comp (continuous_id.div_const (2 : ℝ)))
  have h2δ : ∀ u : ℝ, (2 : ℕ) • δ u = 0 := by
    intro u
    simp only [δ, smul_sub, hginv]
    rw [← QuotientAddGroup.mk_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), sub_self]
  have hδ_val : ∀ u : ℝ, δ u = 0 ∨ δ u = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro u
    have hx := h2δ u
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (δ u)
    rw [← hr] at hx ⊢
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hk
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      push_cast at hk
      linarith
    · right
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      push_cast at hk
      linarith
  have hhalf_ne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    simp only [zsmul_eq_mul, mul_one] at hk
    have : (2 * k : ℤ) = 1 := by
      have : (2 * (k : ℝ)) = 1 := by linarith
      exact_mod_cast this
    omega
  have hclopen : IsClopen {u : ℝ | δ u = δ 0} := by
    refine ⟨?_, ?_⟩
    · exact isClosed_singleton.preimage hδ
    · rcases hδ_val 0 with h0 | h0
      · have heq : {u : ℝ | δ u = δ 0} = δ ⁻¹' ({((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set _)ᶜ := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, h0]
          rcases hδ_val u with hu | hu
          · rw [hu]; exact ⟨fun _ => hhalf_ne.symm, fun _ => rfl⟩
          · rw [hu]; exact ⟨fun h => absurd h hhalf_ne, fun h => absurd rfl h⟩
        rw [heq]
        exact (isClosed_singleton.isOpen_compl).preimage hδ
      · have heq : {u : ℝ | δ u = δ 0} = δ ⁻¹' ({(0 : AddCircle (1 : ℝ))} : Set _)ᶜ := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, h0]
          rcases hδ_val u with hu | hu
          · rw [hu]; exact ⟨fun h => absurd h hhalf_ne.symm, fun h => absurd rfl h⟩
          · rw [hu]; exact ⟨fun _ => hhalf_ne, fun _ => rfl⟩
        rw [heq]
        exact (isClosed_singleton.isOpen_compl).preimage hδ
  have huniv : {u : ℝ | δ u = δ 0} = Set.univ :=
    hclopen.eq_univ ⟨0, rfl⟩
  have h10 : δ 1 = δ 0 := by
    have : (1 : ℝ) ∈ {u : ℝ | δ u = δ 0} := huniv.symm ▸ Set.mem_univ 1
    exact this
  have h1eq0 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by simp⟩
  simp only [δ, h1eq0, zero_div, QuotientAddGroup.mk_zero, sub_zero] at h10
  have : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := sub_eq_zero.mpr h10.symm
    simpa using this
  exact hhalf_ne this

theorem OMA.solution : type_of% @OMA.S_mo_224547.main := by
  let : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  refine ⟨torusCharts, torus_isManifold, inferInstance, doubling_contMDiff,
    doubling_isAddQuotientCoveringMap, doubling_ker_finite, inferInstance, ?_, no_section_doubling⟩
  let := torusCharts
  refine ⟨fun _ => 0, contMDiff_const, fun _ => ?_⟩
  simp only [LieAlgebra.IsRegular, LieModule.IsRegular, LinearMap.IsNilRegular]
  let F : ZeroLieSpace →ₗ[ℂ] Module.End ℂ ZeroLieSpace :=
    (LieModule.toEnd ℂ ZeroLieSpace ZeroLieSpace : ZeroLieSpace →ₗ[ℂ] Module.End ℂ ZeroLieSpace)
  have hcp : LinearMap.charpoly (F 0) = 1 := by
    rw [map_zero, LinearMap.charpoly_zero]
    simp [ZeroLieSpace]
  have hnil : F.nilRank = 0 := by
    have hle : F.nilRank ≤ Module.finrank ℂ ZeroLieSpace := LinearMap.nilRank_le_finrank F
    have h0 : Module.finrank ℂ ZeroLieSpace = 0 := by simp [ZeroLieSpace]
    omega
  change (LinearMap.charpoly (F 0)).coeff F.nilRank ≠ 0
  rw [hnil, hcp]
  simp
