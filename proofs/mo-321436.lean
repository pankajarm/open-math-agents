import OMAStatements.S_mo_321436

open OMA.S_mo_321436 Set Topology

namespace OMA.P_mo_321436

/-! ### Real coordinate equivalence `ℂ × ℂ ≃L[ℝ] (ℝ × ℝ) × ℂ` -/

private noncomputable def coordEquiv : SurfaceModel ≃L[ℝ] (ℝ × ℝ) × ℂ :=
  ContinuousLinearEquiv.prodCongr Complex.equivRealProdCLM (ContinuousLinearEquiv.refl ℝ ℂ)

private lemma coordEquiv_fst_fst (z : SurfaceModel) : (coordEquiv z).1.1 = z.1.re := rfl

/-! ### Segment connectivity helpers -/

private lemma connected_of_segment_to {S : Set SurfaceModel} {base : SurfaceModel}
    (hbase : base ∈ S)
    (hpath : ∀ z ∈ S, ∃ a b : SurfaceModel,
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z + t • a ∈ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • b + t • base ∈ S)) :
    IsConnected S := by
  refine ⟨⟨base, hbase⟩, ?_⟩
  intro U V hU hV hsub hSU hSV
  have hseg : ∀ (x y : SurfaceModel),
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ S) →
      (S ∩ (U ∩ V) = ∅) →
      (x ∈ U → y ∈ U) ∧ (x ∈ V → y ∈ V) := by
    intro x y hxy hdisj
    let γ : ℝ → SurfaceModel := fun t => (1 - t) • x + t • y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have himg : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont.continuousOn
    have hsub_img : γ '' Icc (0 : ℝ) 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩; exact hsub (hxy t ht)
    have hx_mem : x ∈ γ '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [γ]⟩
    have hy_mem : y ∈ γ '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [γ]⟩
    have hno : ¬ (γ '' Icc (0 : ℝ) 1 ∩ (U ∩ V)).Nonempty := by
      rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
      rw [eq_empty_iff_forall_notMem] at hdisj
      exact hdisj _ ⟨hxy t ht, hw⟩
    constructor
    · intro hxU
      by_contra hyU
      have hyV : y ∈ V := (hsub_img hy_mem).resolve_left hyU
      exact hno (himg U V hU hV hsub_img ⟨x, hx_mem, hxU⟩ ⟨y, hy_mem, hyV⟩)
    · intro hxV
      by_contra hyV
      have hyU : y ∈ U := (hsub_img hy_mem).resolve_right hyV
      exact hno (himg U V hU hV hsub_img ⟨y, hy_mem, hyU⟩ ⟨x, hx_mem, hxV⟩)
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  rcases hSU with ⟨u, huS, huU⟩
  rcases hSV with ⟨v, hvS, hvV⟩
  rcases hpath u huS with ⟨au, bu, hua, hub, hbu⟩
  rcases hpath v hvS with ⟨av, bv, hva, hvb, hbv⟩
  have hbaseU : base ∈ U := (hseg bu base hbu hdisj).1 ((hseg au bu hub hdisj).1 ((hseg u au hua hdisj).1 huU))
  have hbaseV : base ∈ V := (hseg bv base hbv hdisj).2 ((hseg av bv hvb hdisj).2 ((hseg v av hva hdisj).2 hvV))
  rw [eq_empty_iff_forall_notMem] at hdisj
  exact hdisj base ⟨hbase, hbaseU, hbaseV⟩

/-! ### Connectivity of `ℂ² \ F` (for `F ⊆ {(-1, 0), (1, 0)}`), punctured balls, and exterior of balls -/

private lemma isConnected_compl_sub {F : Set SurfaceModel}
    (hF : ∀ p ∈ F, p.2 = 0 ∧ p.1 ≠ 0) : IsConnected Fᶜ := by
  apply connected_of_segment_to (base := ((0 : ℂ), (1 : ℂ)))
  · intro hmem
    have := (hF _ hmem).1
    exact one_ne_zero this
  · intro z hz
    by_cases hz2 : z.2 = 0
    · -- z.2 = 0, so z.1 ≠ p.1 for all p ∈ F (since z ∉ F)
      refine ⟨(z.1, 1), (0, 1), ?_, ?_, ?_⟩
      · intro t ht hmem
        have h2 := (hF _ hmem).1
        have ht0 : t = 0 := by
          have : (1 - t) • z.2 + t • (1 : ℂ) = 0 := h2
          rw [hz2, smul_zero, zero_add, Complex.real_smul, mul_one] at this
          exact Complex.ofReal_eq_zero.mp this
        subst ht0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hmem
        exact hz hmem
      · intro t ht hmem
        have h2 := (hF _ hmem).1
        have : (1 - t) • (1 : ℂ) + t • (1 : ℂ) = 0 := h2
        rw [← add_smul, sub_add_cancel, one_smul] at this
        exact one_ne_zero this
      · intro t ht hmem
        have h2 := (hF _ hmem).1
        have : (1 - t) • (1 : ℂ) + t • (1 : ℂ) = 0 := h2
        rw [← add_smul, sub_add_cancel, one_smul] at this
        exact one_ne_zero this
    · -- z.2 ≠ 0: go (z.1, z.2) → (0, z.2) → (0, 1)
      refine ⟨(0, z.2), (0, 1), ?_, ?_, ?_⟩
      · intro t ht hmem
        have h2 := (hF _ hmem).1
        have : (1 - t) • z.2 + t • z.2 = 0 := h2
        rw [← add_smul, sub_add_cancel, one_smul] at this
        exact hz2 this
      · intro t ht hmem
        have h1 := (hF _ hmem).2
        have : (1 - t) • (0 : ℂ) + t • (0 : ℂ) ≠ 0 := h1
        simp at this
      · intro t ht hmem
        have h1 := (hF _ hmem).2
        have : (1 - t) • (0 : ℂ) + t • (0 : ℂ) ≠ 0 := h1
        simp at this

private lemma isConnected_punctured_ball (p : SurfaceModel) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball p r \ {p}) := by
  let base : SurfaceModel := p + (0, ((r / 2 : ℝ) : ℂ))
  have hbase : base ∈ Metric.ball p r \ {p} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : base - p = (0, ((r / 2 : ℝ) : ℂ)) := add_sub_cancel_left p _
      rw [hsub, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact max_lt hr (by linarith)
    · intro h
      have h2 := congrArg Prod.snd h
      dsimp [base] at h2
      have h0 : r = 0 := by simpa using h2
      linarith
  apply connected_of_segment_to hbase
  intro z hz
  have hz_ball : ‖z - p‖ < r := by
    have h1 := hz.1
    rwa [Metric.mem_ball, dist_eq_norm] at h1
  have hz_ne : z - p ≠ 0 := sub_ne_zero.mpr hz.2
  have hseg_ball : ∀ (x y : SurfaceModel), x ∈ Metric.ball p r → y ∈ Metric.ball p r →
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Metric.ball p r := by
    intro x y hx hy t ht
    exact (convex_ball p r) hx hy (by linarith [ht.2]) ht.1 (by ring)
  by_cases h1 : z.1 - p.1 ≠ 0
  · let a : SurfaceModel := (z.1, p.2 + ((r / 2 : ℝ) : ℂ))
    have ha_ball : a ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      refine max_lt ?_ ?_
      · exact lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.norm_def] at hz_ball)
      · change ‖p.2 + ((r / 2 : ℝ) : ℂ) - p.2‖ < r
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    refine ⟨a, base, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨hseg_ball z a hz.1 ha_ball t ht, ?_⟩
      intro heq
      have hf := congrArg Prod.fst heq
      dsimp [a] at hf
      rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul] at hf
      exact h1 (sub_eq_zero.mpr hf)
    · intro t ht
      refine ⟨hseg_ball a base ha_ball hbase.1 t ht, ?_⟩
      intro heq
      have hs := congrArg Prod.snd heq
      dsimp [a, base] at hs
      rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul] at hs
      have h0 : ((r / 2 : ℝ) : ℂ) = 0 := add_left_cancel (a := p.2) (by simpa using hs)
      linarith [Complex.ofReal_eq_zero.mp h0]
    · intro t ht
      rw [← add_smul, sub_add_cancel, one_smul]
      exact hbase
  · push Not at h1
    have h2 : z.2 - p.2 ≠ 0 := by
      intro h2
      exact hz_ne (Prod.ext h1 h2)
    let a : SurfaceModel := (p.1 + ((r / 2 : ℝ) : ℂ), z.2)
    let b : SurfaceModel := (p.1 + ((r / 2 : ℝ) : ℂ), p.2 + ((r / 2 : ℝ) : ℂ))
    have ha_ball : a ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      refine max_lt ?_ ?_
      · change ‖p.1 + ((r / 2 : ℝ) : ℂ) - p.1‖ < r
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · exact lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.norm_def] at hz_ball)
    have hb_ball : b ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      refine max_lt ?_ ?_
      · change ‖p.1 + ((r / 2 : ℝ) : ℂ) - p.1‖ < r
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · change ‖p.2 + ((r / 2 : ℝ) : ℂ) - p.2‖ < r
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨hseg_ball z a hz.1 ha_ball t ht, ?_⟩
      intro heq
      have hs := congrArg Prod.snd heq
      dsimp [a] at hs
      rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul] at hs
      exact h2 (sub_eq_zero.mpr hs)
    · intro t ht
      refine ⟨hseg_ball a b ha_ball hb_ball t ht, ?_⟩
      intro heq
      have hf := congrArg Prod.fst heq
      dsimp [a, b] at hf
      rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul] at hf
      have h0 : ((r / 2 : ℝ) : ℂ) = 0 := add_left_cancel (a := p.1) (by simpa using hf)
      linarith [Complex.ofReal_eq_zero.mp h0]
    · intro t ht
      refine ⟨hseg_ball b base hb_ball hbase.1 t ht, ?_⟩
      intro heq
      have hs := congrArg Prod.snd heq
      dsimp [b, base] at hs
      rw [← add_mul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_mul] at hs
      have h0 : ((r / 2 : ℝ) : ℂ) = 0 := add_left_cancel (a := p.2) (by simpa using hs)
      linarith [Complex.ofReal_eq_zero.mp h0]

private lemma isConnected_exterior {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {z : SurfaceModel | R < ‖z‖} := by
  let base : SurfaceModel := (0, ((R + 1 : ℝ) : ℂ))
  have hbase : base ∈ {z : SurfaceModel | R < ‖z‖} := by
    change R < ‖base‖
    rw [Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact lt_max_of_lt_right (by linarith)
  apply connected_of_segment_to hbase
  intro z hz
  change R < ‖z‖ at hz
  rw [Prod.norm_def] at hz
  rcases lt_max_iff.mp hz with h1 | h2
  · let a : SurfaceModel := (z.1, ((R + 1 : ℝ) : ℂ))
    refine ⟨a, base, ?_, ?_, ?_⟩
    · intro t _
      change R < ‖(1 - t) • z + t • a‖
      rw [Prod.norm_def]
      refine lt_max_of_lt_left ?_
      change R < ‖(1 - t) • z.1 + t • z.1‖
      rw [← add_smul, sub_add_cancel, one_smul]
      exact h1
    · intro t _
      change R < ‖(1 - t) • a + t • base‖
      rw [Prod.norm_def]
      refine lt_max_of_lt_right ?_
      change R < ‖(1 - t) • ((R + 1 : ℝ) : ℂ) + t • ((R + 1 : ℝ) : ℂ)‖
      rw [← add_smul, sub_add_cancel, one_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro t _
      rw [← add_smul, sub_add_cancel, one_smul]
      exact hbase
  · let a : SurfaceModel := (((R + 1 : ℝ) : ℂ), z.2)
    let b : SurfaceModel := (((R + 1 : ℝ) : ℂ), ((R + 1 : ℝ) : ℂ))
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro t _
      change R < ‖(1 - t) • z + t • a‖
      rw [Prod.norm_def]
      refine lt_max_of_lt_right ?_
      change R < ‖(1 - t) • z.2 + t • z.2‖
      rw [← add_smul, sub_add_cancel, one_smul]
      exact h2
    · intro t _
      change R < ‖(1 - t) • a + t • b‖
      rw [Prod.norm_def]
      refine lt_max_of_lt_left ?_
      change R < ‖(1 - t) • ((R + 1 : ℝ) : ℂ) + t • ((R + 1 : ℝ) : ℂ)‖
      rw [← add_smul, sub_add_cancel, one_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro t _
      change R < ‖(1 - t) • b + t • base‖
      rw [Prod.norm_def]
      refine lt_max_of_lt_right ?_
      change R < ‖(1 - t) • ((R + 1 : ℝ) : ℂ) + t • ((R + 1 : ℝ) : ℂ)‖
      rw [← add_smul, sub_add_cancel, one_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith

/-! ### Topological invariant: having at least `k` ends -/

private def HasEnds (S : Set SurfaceModel) (k : ℕ) : Prop :=
  ∃ K : Set SurfaceModel, K ⊆ S ∧ IsCompact K ∧
    ∃ U : Fin k → Set SurfaceModel,
      (∀ i, U i ⊆ S \ K) ∧
      (∀ i, IsOpen (Subtype.val ⁻¹' (U i) : Set S)) ∧
      (∀ i, IsClosed (Subtype.val ⁻¹' (U i) : Set ↥(S \ K))) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, ¬ ∃ L : Set SurfaceModel, L ⊆ S ∧ IsCompact L ∧ U i ⊆ L)

private lemma hasEnds_of_biholomorphic {S T : Set SurfaceModel} {k : ℕ}
    (h : Biholomorphic S T) (hS : HasEnds S k) : HasEnds T k := by
  rcases h with ⟨f, g, hf_maps, hg_maps, hinv, hf_diff, hg_diff⟩
  have hf_cont : ContinuousOn f S := hf_diff.continuousOn
  have hg_cont : ContinuousOn g T := hg_diff.continuousOn
  rcases hS with ⟨K, hKS, hKc, U, hUsub, hUopen, hUclosed, hUdisj, hUnoncomp⟩
  refine ⟨f '' K, ?_, hKc.image_of_continuousOn (hf_cont.mono hKS),
    fun i => f '' (U i), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hf_maps (hKS hx)
  · intro i
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hf_maps (hUsub i hx).1, ?_⟩
    rintro ⟨y, hy, hfy⟩
    have hxy : x = y := by
      calc x = g (f x) := (hinv.1 (hUsub i hx).1).symm
        _ = g (f y) := congrArg g hfy.symm
        _ = y := hinv.1 (hKS hy)
    exact (hUsub i hx).2 (hxy ▸ hy)
  · intro i
    have hpre : (Subtype.val ⁻¹' (f '' U i) : Set T) =
        (fun y : T => (⟨g y.1, hg_maps y.2⟩ : S)) ⁻¹' (Subtype.val ⁻¹' (U i) : Set S) := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨x, hx, hfx⟩
        have hgx : g y.1 = x := by rw [← hfx, hinv.1 (hUsub i hx).1]
        simpa [hgx] using hx
      · intro hgy
        exact ⟨g y.1, hgy, hinv.2 y.2⟩
    rw [hpre]
    have hg_sub : Continuous (fun y : T => (⟨g y.1, hg_maps y.2⟩ : S)) :=
      (hg_cont.comp_continuous continuous_subtype_val (fun y => y.2)).subtype_mk _
    exact hUopen i |>.preimage hg_sub
  · intro i
    have hg_maps_diff : ∀ y : ↥(T \ f '' K), g y.1 ∈ S \ K := by
      intro y
      refine ⟨hg_maps y.2.1, ?_⟩
      intro hgyK
      exact y.2.2 ⟨g y.1, hgyK, hinv.2 y.2.1⟩
    have hpre : (Subtype.val ⁻¹' (f '' U i) : Set ↥(T \ f '' K)) =
        (fun y : ↥(T \ f '' K) => (⟨g y.1, hg_maps_diff y⟩ : ↥(S \ K))) ⁻¹'
          (Subtype.val ⁻¹' (U i) : Set ↥(S \ K)) := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨x, hx, hfx⟩
        have hgx : g y.1 = x := by rw [← hfx, hinv.1 (hUsub i hx).1]
        simpa [hgx] using hx
      · intro hgy
        exact ⟨g y.1, hgy, hinv.2 y.2.1⟩
    rw [hpre]
    have hg_sub : Continuous (fun y : ↥(T \ f '' K) => (⟨g y.1, hg_maps_diff y⟩ : ↥(S \ K))) :=
      (hg_cont.comp_continuous continuous_subtype_val (fun y => y.2.1)).subtype_mk _
    exact hUclosed i |>.preimage hg_sub
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hfy⟩
    have hxy : x = y := by
      calc x = g (f x) := (hinv.1 (hUsub i hx).1).symm
        _ = g (f y) := congrArg g hfy.symm
        _ = y := hinv.1 (hUsub j hy).1
    exact Set.disjoint_left.mp (hUdisj hij) hx (hxy ▸ hy)
  · intro i ⟨L, hLT, hLc, hUL⟩
    apply hUnoncomp i
    refine ⟨g '' L, ?_, hLc.image_of_continuousOn (hg_cont.mono hLT), ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hg_maps (hLT hy)
    · intro x hx
      exact ⟨f x, hUL ⟨x, hx, rfl⟩, hinv.1 (hUsub i hx).1⟩

private lemma not_hasEnds_three_of_one_puncture (p : SurfaceModel) :
    ¬ HasEnds ({p}ᶜ : Set SurfaceModel) 3 := by
  classical
  rintro ⟨K, hKS, hKc, U, hUsub, hUopen, hUclosed, hUdisj, hUnoncomp⟩
  have hpK : p ∉ K := fun h => hKS h rfl
  -- Choose r > 0 so that ball p r is disjoint from K
  have hKc_closed : IsClosed K := hKc.isClosed
  obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp hKc_closed.isOpen_compl p hpK
  -- Choose R' ≥ max 0 ‖p‖ so that K ⊆ closedBall 0 R'
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall (0 : SurfaceModel)
  let R' := max (max R 0) ‖p‖
  have hR'_nn : 0 ≤ R' := le_trans (le_max_right R 0) (le_max_left _ _)
  have hKR' : K ⊆ Metric.closedBall 0 R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_trans (le_max_left R 0) (le_max_left _ _)))
  -- Define the two connected pieces inside S \ K
  let C0 : Set SurfaceModel := Metric.ball p r \ {p}
  let C1 : Set SurfaceModel := {z : SurfaceModel | R' < ‖z‖}
  have hC0_sub : C0 ⊆ {p}ᶜ \ K := fun z hz => ⟨hz.2, hr_disj hz.1⟩
  have hC1_sub : C1 ⊆ {p}ᶜ \ K := by
    intro z hz
    refine ⟨?_, ?_⟩
    · intro hzp
      have : R' < ‖p‖ := hzp ▸ hz
      exact not_lt_of_ge (le_max_right (max R 0) ‖p‖) this
    · intro hzK
      have hle := Metric.mem_closedBall.mp (hKR' hzK)
      rw [dist_zero_right] at hle
      exact not_lt_of_ge hle hz
  have hC0_conn : IsConnected C0 := isConnected_punctured_ball p hr_pos
  have hC1_conn : IsConnected C1 := isConnected_exterior hR'_nn
  -- Each U i must intersect C0 ∪ C1 (otherwise U i ⊆ closedBall 0 R' \ ball p r, which is compact in {p}ᶜ)
  have hU_hits : ∀ i : Fin 3, (U i ∩ C0).Nonempty ∨ (U i ∩ C1).Nonempty := by
    intro i
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h0, h1⟩
    apply hUnoncomp i
    let L : Set SurfaceModel := Metric.closedBall 0 R' \ Metric.ball p r
    refine ⟨L, ?_, ?_, ?_⟩
    · intro z hz hzp
      rw [mem_singleton_iff.mp hzp] at hz
      exact hz.2 (Metric.mem_ball_self hr_pos)
    · exact (isCompact_closedBall (0 : SurfaceModel) R').diff Metric.isOpen_ball
    · intro z hz
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt
        push Not at hgt
        have : z ∈ U i ∩ C1 := ⟨hz, hgt⟩
        rw [h1] at this
        exact this
      · intro hzb
        have : z ∈ U i ∩ C0 := ⟨hz, hzb, (hUsub i hz).1⟩
        rw [h0] at this
        exact this
  -- If U i intersects a connected subset C ⊆ S \ K, then C ⊆ U i (since U i is clopen in S \ K)
  have hclopen_contain : ∀ (i : Fin 3) (C : Set SurfaceModel),
      C ⊆ {p}ᶜ \ K → IsConnected C → (U i ∩ C).Nonempty → C ⊆ U i := by
    intro i C hCsub hCconn hne
    have hopen_diff : IsOpen (Subtype.val ⁻¹' (U i) : Set ↥({p}ᶜ \ K)) := by
      have hcont : Continuous (fun z : ↥({p}ᶜ \ K) => (⟨z.1, z.2.1⟩ : ↥({p}ᶜ : Set SurfaceModel))) :=
        continuous_subtype_val.subtype_mk _
      exact (hUopen i).preimage hcont
    have hopen_compl : IsOpen ((Subtype.val ⁻¹' (U i) : Set ↥({p}ᶜ \ K))ᶜ) :=
      (hUclosed i).isOpen_compl
    rcases isOpen_induced_iff.mp hopen_diff with ⟨U₀, hU₀_open, hU₀_eq⟩
    rcases isOpen_induced_iff.mp hopen_compl with ⟨V₀, hV₀_open, hV₀_eq⟩
    have hCsub_UV : C ⊆ U₀ ∪ V₀ := by
      intro z hz
      by_cases hzu : z ∈ U i
      · left
        have hmem : (⟨z, hCsub hz⟩ : ↥({p}ᶜ \ K)) ∈ Subtype.val ⁻¹' U i := hzu
        rw [← hU₀_eq] at hmem; exact hmem
      · right
        have hmem : (⟨z, hCsub hz⟩ : ↥({p}ᶜ \ K)) ∈ (Subtype.val ⁻¹' U i)ᶜ := hzu
        rw [← hV₀_eq] at hmem; exact hmem
    have hCU₀ : (C ∩ U₀).Nonempty := by
      rcases hne with ⟨z, hzU, hzC⟩
      have hmem : (⟨z, hCsub hzC⟩ : ↥({p}ᶜ \ K)) ∈ Subtype.val ⁻¹' U i := hzU
      rw [← hU₀_eq] at hmem
      exact ⟨z, hzC, hmem⟩
    intro z hzC
    by_contra hzU
    have hzV₀ : z ∈ V₀ := by
      have hmem : (⟨z, hCsub hzC⟩ : ↥({p}ᶜ \ K)) ∈ (Subtype.val ⁻¹' U i)ᶜ := hzU
      rw [← hV₀_eq] at hmem; exact hmem
    rcases hCconn.isPreconnected U₀ V₀ hU₀_open hV₀_open hCsub_UV hCU₀ ⟨z, hzC, hzV₀⟩ with
      ⟨w, hwC, hwU₀, hwV₀⟩
    have h1 : (⟨w, hCsub hwC⟩ : ↥({p}ᶜ \ K)) ∈ Subtype.val ⁻¹' U i := by
      rw [← hU₀_eq]; exact hwU₀
    have h2 : (⟨w, hCsub hwC⟩ : ↥({p}ᶜ \ K)) ∈ (Subtype.val ⁻¹' U i)ᶜ := by
      rw [← hV₀_eq]; exact hwV₀
    exact h2 h1
  -- Pigeonhole on Fin 3 → Bool: two distinct i, j must contain the same C0 or C1
  let pick : Fin 3 → Bool := fun i =>
    if (U i ∩ C0).Nonempty then false else true
  have hpick_sub : ∀ i : Fin 3, (pick i = false → C0 ⊆ U i) ∧ (pick i = true → C1 ⊆ U i) := by
    intro i
    dsimp [pick]
    split_ifs with h0
    · exact ⟨fun _ => hclopen_contain i C0 hC0_sub hC0_conn h0, fun h => by contradiction⟩
    · have h1 : (U i ∩ C1).Nonempty := (hU_hits i).resolve_left h0
      exact ⟨fun h => by contradiction, fun _ => hclopen_contain i C1 hC1_sub hC1_conn h1⟩
  -- Since Fin 3 has 3 elements and Bool has 2, two of 0, 1, 2 have the same pick
  have hpig : ∃ i j : Fin 3, i ≠ j ∧ pick i = pick j := by
    by_cases h01 : pick 0 = pick 1
    · exact ⟨0, 1, by decide, h01⟩
    · by_cases h02 : pick 0 = pick 2
      · exact ⟨0, 2, by decide, h02⟩
      · refine ⟨1, 2, by decide, ?_⟩
        cases h0 : pick 0 <;> cases h1 : pick 1 <;> cases h2 : pick 2 <;> simp_all
  rcases hpig with ⟨i, j, hij, hpij⟩
  cases hpi : pick i with
  | false =>
    have hCi : C0 ⊆ U i := (hpick_sub i).1 hpi
    have hCj : C0 ⊆ U j := (hpick_sub j).1 (hpij.symm.trans hpi)
    rcases hC0_conn.nonempty with ⟨z, hz⟩
    exact Set.disjoint_left.mp (hUdisj hij) (hCi hz) (hCj hz)
  | true =>
    have hCi : C1 ⊆ U i := (hpick_sub i).2 hpi
    have hCj : C1 ⊆ U j := (hpick_sub j).2 (hpij.symm.trans hpi)
    rcases hC1_conn.nonempty with ⟨z, hz⟩
    exact Set.disjoint_left.mp (hUdisj hij) (hCi hz) (hCj hz)

private lemma hasEnds_three_of_two_punctures :
    HasEnds (({((-1 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))} : Set SurfaceModel)ᶜ) 3 := by
  let p₁ : SurfaceModel := ((-1 : ℂ), (0 : ℂ))
  let p₂ : SurfaceModel := ((1 : ℂ), (0 : ℂ))
  let W : Set SurfaceModel := ({p₁, p₂} : Set SurfaceModel)ᶜ
  let K : Set SurfaceModel :=
    Metric.sphere p₁ (1 / 2) ∪ Metric.sphere p₂ (1 / 2) ∪ Metric.sphere (0 : SurfaceModel) 2
  have hp1_norm : ‖p₁‖ = 1 := by
    rw [Prod.norm_def, norm_neg, norm_one, norm_zero, max_eq_left zero_le_one]
  have hp2_norm : ‖p₂‖ = 1 := by
    rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
  have hp12_dist : dist p₁ p₂ = 2 := by
    rw [dist_eq_norm, Prod.norm_def]
    change max ‖(-1 : ℂ) - 1‖ ‖(0 : ℂ) - 0‖ = 2
    have h1 : ‖(-1 : ℂ) - 1‖ = 2 := by
      have : (-1 : ℂ) - 1 = -((2 : ℝ) : ℂ) := by norm_num
      rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [h1, sub_self, norm_zero, max_eq_left (by norm_num)]
  have hKW : K ⊆ W := by
    intro z hz
    rintro (rfl | rfl)
    · rcases hz with (hz | hz) | hz
      · rw [Metric.mem_sphere, dist_self] at hz; norm_num at hz
      · rw [Metric.mem_sphere, hp12_dist] at hz; norm_num at hz
      · rw [Metric.mem_sphere, dist_zero_right, hp1_norm] at hz; norm_num at hz
    · rcases hz with (hz | hz) | hz
      · rw [Metric.mem_sphere, dist_comm, hp12_dist] at hz; norm_num at hz
      · rw [Metric.mem_sphere, dist_self] at hz; norm_num at hz
      · rw [Metric.mem_sphere, dist_zero_right, hp2_norm] at hz; norm_num at hz
  have hKc : IsCompact K :=
    ((isCompact_sphere p₁ (1 / 2)).union (isCompact_sphere p₂ (1 / 2))).union
      (isCompact_sphere (0 : SurfaceModel) 2)
  let U : Fin 3 → Set SurfaceModel
    | ⟨0, _⟩ => Metric.ball p₁ (1 / 2) \ {p₁}
    | ⟨1, _⟩ => Metric.ball p₂ (1 / 2) \ {p₂}
    | ⟨2, _⟩ => {z : SurfaceModel | 2 < ‖z‖}
  refine ⟨K, hKW, hKc, U, ?_, ?_, ?_, ?_, ?_⟩
  · -- U i ⊆ W \ K
    intro i z hz
    fin_cases i
    · dsimp [U] at hz
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact hz.2 rfl
        · have := Metric.mem_ball.mp hz.1
          rw [dist_comm, hp12_dist] at this; norm_num at this
      · rintro ((h | h) | h)
        · exact ne_of_lt (Metric.mem_ball.mp hz.1) (Metric.mem_sphere.mp h)
        · have htri := dist_triangle p₁ z p₂
          rw [hp12_dist, dist_comm p₁ z, Metric.mem_sphere.mp h] at htri
          linarith [Metric.mem_ball.mp hz.1]
        · have htri := dist_triangle z p₁ 0
          rw [dist_zero_right, dist_zero_right, hp1_norm] at htri
          rw [Metric.mem_sphere, dist_zero_right] at h
          linarith [Metric.mem_ball.mp hz.1]
    · dsimp [U] at hz
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · have := Metric.mem_ball.mp hz.1
          rw [hp12_dist] at this; norm_num at this
        · exact hz.2 rfl
      · rintro ((h | h) | h)
        · have htri := dist_triangle p₁ z p₂
          rw [hp12_dist, dist_comm p₁ z, Metric.mem_sphere.mp h] at htri
          linarith [Metric.mem_ball.mp hz.1]
        · exact ne_of_lt (Metric.mem_ball.mp hz.1) (Metric.mem_sphere.mp h)
        · have htri := dist_triangle z p₂ 0
          rw [dist_zero_right, dist_zero_right, hp2_norm] at htri
          rw [Metric.mem_sphere, dist_zero_right] at h
          linarith [Metric.mem_ball.mp hz.1]
    · dsimp [U] at hz
      change 2 < ‖z‖ at hz
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · rw [hp1_norm] at hz; norm_num at hz
        · rw [hp2_norm] at hz; norm_num at hz
      · rintro ((h | h) | h)
        · have htri := dist_triangle z p₁ 0
          rw [dist_zero_right, dist_zero_right, hp1_norm, Metric.mem_sphere.mp h] at htri
          linarith
        · have htri := dist_triangle z p₂ 0
          rw [dist_zero_right, dist_zero_right, hp2_norm, Metric.mem_sphere.mp h] at htri
          linarith
        · rw [Metric.mem_sphere, dist_zero_right] at h; linarith
  · -- IsOpen in W
    intro i
    fin_cases i
    · exact (Metric.isOpen_ball.sdiff isClosed_singleton).preimage continuous_subtype_val
    · exact (Metric.isOpen_ball.sdiff isClosed_singleton).preimage continuous_subtype_val
    · exact (isOpen_lt continuous_const continuous_norm).preimage continuous_subtype_val
  · -- IsClosed in W \ K
    intro i
    fin_cases i
    · have heq : (Subtype.val ⁻¹' U 0 : Set ↥(W \ K)) = Subtype.val ⁻¹' Metric.closedBall p₁ (1 / 2) := by
        ext z; simp only [mem_preimage, U, mem_sdiff, mem_singleton_iff, Metric.mem_ball, Metric.mem_closedBall]
        constructor
        · exact fun h => le_of_lt h.1
        · intro hle
          refine ⟨lt_of_le_of_ne hle (fun heq => z.2.2 (Or.inl (Or.inl heq))), fun h => z.2.1 (Or.inl h)⟩
      rw [heq]
      exact Metric.isClosed_closedBall.preimage continuous_subtype_val
    · have heq : (Subtype.val ⁻¹' U 1 : Set ↥(W \ K)) = Subtype.val ⁻¹' Metric.closedBall p₂ (1 / 2) := by
        ext z; simp only [mem_preimage, U, mem_sdiff, mem_singleton_iff, Metric.mem_ball, Metric.mem_closedBall]
        constructor
        · exact fun h => le_of_lt h.1
        · intro hle
          refine ⟨lt_of_le_of_ne hle (fun heq => z.2.2 (Or.inl (Or.inr heq))), fun h => z.2.1 (Or.inr h)⟩
      rw [heq]
      exact Metric.isClosed_closedBall.preimage continuous_subtype_val
    · have heq : (Subtype.val ⁻¹' U 2 : Set ↥(W \ K)) = Subtype.val ⁻¹' {z : SurfaceModel | 2 ≤ ‖z‖} := by
        ext z; simp only [mem_preimage, U, mem_ofPred_eq]
        constructor
        · exact le_of_lt
        · intro hle
          exact lt_of_le_of_ne hle (fun heq => z.2.2 (Or.inr (by rw [Metric.mem_sphere, dist_zero_right]; exact heq.symm)))
      rw [heq]
      exact (isClosed_le continuous_const continuous_norm).preimage continuous_subtype_val
  · -- Pairwise disjoint
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · have htri := dist_triangle p₁ z p₂
      rw [hp12_dist, dist_comm p₁ z] at htri
      linarith [Metric.mem_ball.mp hzi.1, Metric.mem_ball.mp hzj.1]
    · have htri := dist_triangle z p₁ 0
      rw [dist_zero_right, dist_zero_right, hp1_norm] at htri
      linarith [Metric.mem_ball.mp hzi.1, show 2 < ‖z‖ from hzj]
    · have htri := dist_triangle p₁ z p₂
      rw [hp12_dist, dist_comm p₁ z] at htri
      linarith [Metric.mem_ball.mp hzj.1, Metric.mem_ball.mp hzi.1]
    · have htri := dist_triangle z p₂ 0
      rw [dist_zero_right, dist_zero_right, hp2_norm] at htri
      linarith [Metric.mem_ball.mp hzi.1, show 2 < ‖z‖ from hzj]
    · have htri := dist_triangle z p₁ 0
      rw [dist_zero_right, dist_zero_right, hp1_norm] at htri
      linarith [Metric.mem_ball.mp hzj.1, show 2 < ‖z‖ from hzi]
    · have htri := dist_triangle z p₂ 0
      rw [dist_zero_right, dist_zero_right, hp2_norm] at htri
      linarith [Metric.mem_ball.mp hzj.1, show 2 < ‖z‖ from hzi]
  · -- None contained in a compact L ⊆ W
    intro i ⟨L, hLW, hLc, hUL⟩
    fin_cases i
    · have hp1_notL : p₁ ∉ L := fun h => hLW h (Or.inl rfl)
      obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.isOpen_iff.mp hLc.isClosed.isOpen_compl p₁ hp1_notL
      let ε := min (δ / 2) (1 / 4)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      let z : SurfaceModel := p₁ + (0, (ε : ℂ))
      have hzU : z ∈ U 0 := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, norm_zero,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε_pos)]
          exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
        · intro h
          have h2 := congrArg Prod.snd h
          dsimp [z] at h2
          have : (ε : ℂ) = 0 := add_left_cancel (a := p₁.2) (by simpa using h2)
          linarith [Complex.ofReal_eq_zero.mp this]
      have hz_ball : z ∈ Metric.ball p₁ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, norm_zero,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε_pos)]
        exact max_lt hδ_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      exact hδ_disj hz_ball (hUL hzU)
    · have hp2_notL : p₂ ∉ L := fun h => hLW h (Or.inr rfl)
      obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.isOpen_iff.mp hLc.isClosed.isOpen_compl p₂ hp2_notL
      let ε := min (δ / 2) (1 / 4)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      let z : SurfaceModel := p₂ + (0, (ε : ℂ))
      have hzU : z ∈ U 1 := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, norm_zero,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε_pos)]
          exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
        · intro h
          have h2 := congrArg Prod.snd h
          dsimp [z] at h2
          have : (ε : ℂ) = 0 := add_left_cancel (a := p₂.2) (by simpa using h2)
          linarith [Complex.ofReal_eq_zero.mp this]
      have hz_ball : z ∈ Metric.ball p₂ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, norm_zero,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε_pos)]
        exact max_lt hδ_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      exact hδ_disj hz_ball (hUL hzU)
    · obtain ⟨R, hLR⟩ := hLc.isBounded.subset_closedBall (0 : SurfaceModel)
      let M := max R 2 + 1
      let z : SurfaceModel := (0, (M : ℂ))
      have hznorm : ‖z‖ = M := by
        rw [Prod.norm_def, norm_zero, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [le_max_right R 2])]
        exact max_eq_right (by linarith [le_max_right R 2])
      have hzU : z ∈ U 2 := by
        change 2 < ‖z‖
        rw [hznorm]
        linarith [le_max_right R 2]
      have hzL := Metric.mem_closedBall.mp (hLR (hUL hzU))
      rw [dist_zero_right, hznorm] at hzL
      linarith [le_max_left R 2]

/-! ### Gluing lemma for closed halves -/

private lemma gluesTo_of_halves {U V W : Set SurfaceModel}
    (hU_sub : U ∩ {z | (coordEquiv z).1.1 ≤ 0} ⊆ W)
    (hV_sub : V ∩ {z | 0 ≤ (coordEquiv z).1.1} ⊆ W)
    (hW_eq : W = (U ∩ {z | (coordEquiv z).1.1 ≤ 0}) ∪ (V ∩ {z | 0 ≤ (coordEquiv z).1.1}))
    (hcut : U ∩ {z | (coordEquiv z).1.1 = 0} = V ∩ {z | (coordEquiv z).1.1 = 0}) :
    GluesTo (U ∩ {z | (coordEquiv z).1.1 ≤ 0}) (V ∩ {z | 0 ≤ (coordEquiv z).1.1}) W := by
  refine ⟨hU_sub, hV_sub, ?_⟩
  let A := U ∩ {z | (coordEquiv z).1.1 ≤ 0}
  let B := V ∩ {z | 0 ≤ (coordEquiv z).1.1}
  let f : A ⊕ B → W := Sum.elim (inclusion hU_sub) (inclusion hV_sub)
  have hf_surj : Function.Surjective f := by
    intro w
    have hw : w.1 ∈ A ∪ B := hW_eq ▸ w.2
    rcases hw with hA | hB
    · exact ⟨Sum.inl ⟨w.1, hA⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨w.1, hB⟩, Subtype.ext rfl⟩
  rw [isQuotientMap_iff_isClosed]
  refine ⟨hf_surj, fun s => ?_⟩
  constructor
  · intro hs
    exact hs.preimage (Continuous.sumElim (continuous_inclusion hU_sub) (continuous_inclusion hV_sub))
  · intro hpre
    have hA_closed : IsClosed (Subtype.val ⁻¹' A : Set W) := by
      have heq : (Subtype.val ⁻¹' A : Set W) = {w : W | (coordEquiv w.1).1.1 ≤ 0} := by
        ext w
        simp only [mem_preimage, mem_ofPred_eq, A]
        constructor
        · exact fun h => h.2
        · intro hle
          have hw : w.1 ∈ A ∪ B := hW_eq ▸ w.2
          rcases hw with hA | hB
          · exact hA
          · have h0 : (coordEquiv w.1).1.1 = 0 := le_antisymm hle hB.2
            have hv0 : w.1 ∈ V ∩ {z | (coordEquiv z).1.1 = 0} := ⟨hB.1, h0⟩
            rw [← hcut] at hv0
            exact ⟨hv0.1, hle⟩
      rw [heq]
      exact isClosed_le (continuous_fst.comp (continuous_fst.comp (coordEquiv.continuous.comp continuous_subtype_val))) continuous_const
    have hB_closed : IsClosed (Subtype.val ⁻¹' B : Set W) := by
      have heq : (Subtype.val ⁻¹' B : Set W) = {w : W | 0 ≤ (coordEquiv w.1).1.1} := by
        ext w
        simp only [mem_preimage, mem_ofPred_eq, B]
        constructor
        · exact fun h => h.2
        · intro hge
          have hw : w.1 ∈ A ∪ B := hW_eq ▸ w.2
          rcases hw with hA | hB
          · have h0 : (coordEquiv w.1).1.1 = 0 := le_antisymm hA.2 hge
            have hu0 : w.1 ∈ U ∩ {z | (coordEquiv z).1.1 = 0} := ⟨hA.1, h0⟩
            rw [hcut] at hu0
            exact ⟨hu0.1, hge⟩
          · exact hB
      rw [heq]
      exact isClosed_le continuous_const (continuous_fst.comp (continuous_fst.comp (coordEquiv.continuous.comp continuous_subtype_val)))
    have hclosed_img : ∀ {X : Set SurfaceModel} (hXW : X ⊆ W)
        (hXcl : IsClosed (Subtype.val ⁻¹' X : Set W))
        (hpreX : IsClosed ((inclusion hXW) ⁻¹' s)),
        IsClosed (s ∩ (Subtype.val ⁻¹' X : Set W)) := by
      intro X hXW hXcl hpreX
      rw [isClosed_induced_iff] at hpreX
      rcases hpreX with ⟨T, hT_closed, hT_eq⟩
      have heq : s ∩ (Subtype.val ⁻¹' X : Set W) = (Subtype.val ⁻¹' T : Set W) ∩ (Subtype.val ⁻¹' X : Set W) := by
        ext w
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hws, hwX⟩
          have hmem : (⟨w.1, hwX⟩ : X) ∈ (inclusion hXW) ⁻¹' s := hws
          rw [← hT_eq] at hmem
          exact ⟨hmem, hwX⟩
        · rintro ⟨hwT, hwX⟩
          have hmem : (⟨w.1, hwX⟩ : X) ∈ Subtype.val ⁻¹' T := hwT
          rw [hT_eq] at hmem
          exact ⟨hmem, hwX⟩
      rw [heq]
      exact (hT_closed.preimage continuous_subtype_val).inter hXcl
    have hsA : IsClosed (s ∩ (Subtype.val ⁻¹' A : Set W)) :=
      hclosed_img hU_sub hA_closed (hpre.preimage continuous_inl)
    have hsB : IsClosed (s ∩ (Subtype.val ⁻¹' B : Set W)) :=
      hclosed_img hV_sub hB_closed (hpre.preimage continuous_inr)
    have hs_eq : s = (s ∩ (Subtype.val ⁻¹' A : Set W)) ∪ (s ∩ (Subtype.val ⁻¹' B : Set W)) := by
      ext w
      simp only [mem_union, mem_inter_iff, mem_preimage]
      constructor
      · intro hws
        have hw : w.1 ∈ A ∪ B := hW_eq ▸ w.2
        rcases hw with hA | hB
        · exact Or.inl ⟨hws, hA⟩
        · exact Or.inr ⟨hws, hB⟩
      · rintro (⟨hws, _⟩ | ⟨hws, _⟩) <;> exact hws
    rw [hs_eq]
    exact hsA.union hsB

theorem proof : type_of% @OMA.S_mo_321436.main := by
  let p₁ : SurfaceModel := ((-1 : ℂ), (0 : ℂ))
  let p₂ : SurfaceModel := ((1 : ℂ), (0 : ℂ))
  let U : Set SurfaceModel := ({p₁} : Set SurfaceModel)ᶜ
  let V : Set SurfaceModel := ({p₂} : Set SurfaceModel)ᶜ
  let W : Set SurfaceModel := ({p₁, p₂} : Set SurfaceModel)ᶜ
  refine ⟨U, V, W, coordEquiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_singleton.isOpen_compl
  · exact isConnected_compl_sub (fun p hp => by rw [mem_singleton_iff.mp hp]; exact ⟨rfl, by norm_num⟩)
  · exact isClosed_singleton.isOpen_compl
  · exact isConnected_compl_sub (fun p hp => by rw [mem_singleton_iff.mp hp]; exact ⟨rfl, by norm_num⟩)
  · exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
  · exact isConnected_compl_sub (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, by norm_num⟩)
  · refine ⟨(0, 0), ?_, rfl⟩
    intro h
    have := congrArg Prod.fst h
    norm_num at this
  · ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, coordEquiv_fst_fst, U, V, p₁, p₂]
    constructor
    · rintro ⟨_, hz0⟩
      refine ⟨fun h => ?_, hz0⟩
      rw [h] at hz0; norm_num at hz0
    · rintro ⟨_, hz0⟩
      refine ⟨fun h => ?_, hz0⟩
      rw [h] at hz0; norm_num at hz0
  · apply gluesTo_of_halves
    · intro z ⟨hzU, hzle⟩
      rintro (rfl | rfl)
      · exact hzU rfl
      · change (1 : ℂ).re ≤ 0 at hzle; norm_num at hzle
    · intro z ⟨hzV, hzge⟩
      rintro (rfl | rfl)
      · change 0 ≤ (-1 : ℂ).re at hzge; norm_num at hzge
      · exact hzV rfl
    · ext z
      simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
        mem_ofPred_eq, coordEquiv_fst_fst, U, V, W, p₁, p₂]
      constructor
      · intro hzW
        by_cases hle : z.1.re ≤ 0
        · exact Or.inl ⟨fun h => hzW (Or.inl h), hle⟩
        · exact Or.inr ⟨fun h => hzW (Or.inr h), le_of_not_ge hle⟩
      · rintro (⟨h1, hle⟩ | ⟨h2, hge⟩) (rfl | rfl)
        · exact h1 rfl
        · norm_num at hle
        · norm_num at hge
        · exact h2 rfl
    · ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, coordEquiv_fst_fst, U, V, p₁, p₂]
      constructor
      · rintro ⟨_, hz0⟩
        refine ⟨fun h => ?_, hz0⟩
        rw [h] at hz0; norm_num at hz0
      · rintro ⟨_, hz0⟩
        refine ⟨fun h => ?_, hz0⟩
        rw [h] at hz0; norm_num at hz0
  · intro hbih
    exact not_hasEnds_three_of_one_puncture p₁
      (hasEnds_of_biholomorphic hbih hasEnds_three_of_two_punctures)
  · intro hbih
    exact not_hasEnds_three_of_one_puncture p₂
      (hasEnds_of_biholomorphic hbih hasEnds_three_of_two_punctures)

end OMA.P_mo_321436

theorem OMA.solution : type_of% @OMA.S_mo_321436.main :=
  OMA.P_mo_321436.proof
