import OMAStatements.S_mo_385007

open scoped Manifold ContDiff Bundle
open Bundle OMA.S_mo_385007

-- Helper: continuous linear map composition is smooth (bilinear).
private lemma contMDiffAt_clm_comp {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℂ E H}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {x₀ : X} {f : X → (B →L[ℂ] C)} {g : X → (A →L[ℂ] B)}
    (hf : ContMDiffAt I 𝓘(ℂ, B →L[ℂ] C) ∞ f x₀)
    (hg : ContMDiffAt I 𝓘(ℂ, A →L[ℂ] B) ∞ g x₀) :
    ContMDiffAt I 𝓘(ℂ, A →L[ℂ] C) ∞ (fun x ↦ (f x).comp (g x)) x₀ :=
  ((ContinuousLinearMap.compL ℂ A B C).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt).comp
    x₀ (hf.prodMk_space hg)

-- Part 1: Pullback of a holomorphic 1-form along a smooth map is holomorphic.
private lemma holomorphicOne_pull
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X]
    {F K Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
    {J : ModelWithCorners ℂ F K} [IsManifold J ∞ Y]
    {f : X → Y} (hf : ContMDiff I J ∞ f)
    {a : OneForm (X := Y) J} (ha : HolomorphicOne J a) :
    HolomorphicOne I (pull I J f a) := by
  intro x₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hfa : ContMDiffAt I (cotModel J) ∞ (fun x ↦ (⟨f x, a (f x)⟩ : Cotangent J Y)) x₀ :=
    (ha (f x₀)).comp x₀ (hf x₀)
  have hfa2 := (contMDiffAt_totalSpace.mp hfa).2
  have hmf : ContMDiffAt I 𝓘(ℂ, E →L[ℂ] F) ∞
      (inTangentCoordinates I J id f (mfderiv I J f) x₀) x₀ :=
    (hf x₀).mfderiv_const (by simp)
  have hcomp := contMDiffAt_clm_comp hfa2 hmf
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ x in nhds x₀,
      x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet ∧
      f x ∈ (trivializationAt F (TangentSpace J) (f x₀)).baseSet := by
    have h1 : (trivializationAt E (TangentSpace I) x₀).baseSet ∈ nhds x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x₀)
    have h2 : f ⁻¹' (trivializationAt F (TangentSpace J) (f x₀)).baseSet ∈ nhds x₀ :=
      (hf x₀).continuousAt.preimage_mem_nhds
        ((trivializationAt F (TangentSpace J) (f x₀)).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' (f x₀)))
    exact Filter.inter_mem h1 h2
  filter_upwards [hmem] with x ⟨hx, hfx⟩
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, pull, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates,
    hom_trivializationAt, Trivialization.continuousLinearMap_apply, id_eq]
  rw [(trivializationAt F (TangentSpace J) (f x₀)).symmL_continuousLinearMapAt hfx]
  simp [Trivialization.continuousLinearMapAt_apply]

-- Part 2: Sum of holomorphic 1-forms is holomorphic.
private lemma holomorphicOne_add
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X]
    {a b : OneForm (X := X) I} (ha : HolomorphicOne I a) (hb : HolomorphicOne I b) :
    HolomorphicOne I (fun x ↦ a x + b x) := by
  intro x₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have ha2 := (contMDiffAt_totalSpace.mp (ha x₀)).2
  have hb2 := (contMDiffAt_totalSpace.mp (hb x₀)).2
  refine (ha2.add hb2).congr_of_eventuallyEq ?_
  filter_upwards with x
  apply ContinuousLinearMap.ext
  intro v
  simp only [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
    Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]

-- Part 3: Tautological 1-form on Cotangent I X is holomorphic.
set_option synthInstance.maxHeartbeats 80000 in
private lemma holomorphicOne_tautological
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X] :
    HolomorphicOne (cotModel I) (tautological (X := X) I) := by
  intro p₀
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hproj : ContMDiff (cotModel I) I ∞ (Bundle.TotalSpace.proj : Cotangent I X → X) :=
    contMDiff_proj _
  have hp2 : ContMDiffAt (cotModel I) 𝓘(ℂ, E →L[ℂ] ℂ) ∞
      (fun p : Cotangent I X ↦
        (trivializationAt (E →L[ℂ] ℂ)
          (fun x : X ↦ TangentSpace I x →L[ℂ] Bundle.Trivial X ℂ x) p₀.1 p).2) p₀ :=
    (contMDiffAt_totalSpace.mp contMDiffAt_id).2
  have hmf : ContMDiffAt (cotModel I) 𝓘(ℂ, (E × (E →L[ℂ] ℂ)) →L[ℂ] E) ∞
      (inTangentCoordinates (cotModel I) I id Bundle.TotalSpace.proj
        (mfderiv (cotModel I) I Bundle.TotalSpace.proj) p₀) p₀ :=
    (hproj p₀).mfderiv_const (by simp)
  have hcomp := contMDiffAt_clm_comp hp2 hmf
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ p in nhds p₀,
      p.1 ∈ (trivializationAt E (TangentSpace I) p₀.1).baseSet :=
    (hproj p₀).continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) p₀.1).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' p₀.1))
  filter_upwards [hmem] with p hp
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, tautological, inTangentCoordinates,
    ContinuousLinearMap.inCoordinates,
    hom_trivializationAt, Trivialization.continuousLinearMap_apply, id_eq]
  rw [(trivializationAt E (TangentSpace I) p₀.1).symmL_continuousLinearMapAt hp]
  simp [Trivialization.continuousLinearMapAt_apply]

-- Part 4: Normalized contact 1-form is holomorphic.
private lemma holomorphicOne_normalizedContact
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℂ E H} [IsManifold I ∞ X] :
    HolomorphicOne (contactModel I) (normalizedContact (X := X) I) := by
  have h1 : HolomorphicOne (contactModel I)
      (pull (contactModel I) (cotModel I) (@Prod.fst (Cotangent I X) ℂ) (tautological (X := X) I)) :=
    holomorphicOne_pull contMDiff_fst holomorphicOne_tautological
  have hconst : HolomorphicOne 𝓘(ℂ, ℂ) (fun _ : ℂ ↦ ContinuousLinearMap.id ℂ ℂ) := by
    intro z₀
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    exact (contMDiffAt_const (c := ContinuousLinearMap.id ℂ ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by
        apply ContinuousLinearMap.ext
        intro v
        simp [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
        rfl)
  have h2 : HolomorphicOne (contactModel I)
      (pull (contactModel I) 𝓘(ℂ, ℂ) (@Prod.snd (Cotangent I X) ℂ)
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)) :=
    holomorphicOne_pull contMDiff_snd hconst
  exact holomorphicOne_add h1 h2

-- Part 5: Main theorem.
private lemma isEmbedding_of_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} (hfg : ∀ x, g (f x) = x) (hf : Continuous f) (hg : Continuous g) :
    Topology.IsEmbedding f := by
  refine ⟨⟨?_⟩, Function.LeftInverse.injective hfg⟩
  apply le_antisymm
  · exact hf.le_induced
  · intro s hs
    refine ⟨g ⁻¹' s, hg.isOpen_preimage s hs, ?_⟩
    ext x
    simp [hfg]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_385007.main := by
  intro n W _ _ _ _ _ w _
  constructor
  · intro k
    let I := (𝓘(ℂ, Space n)).prod 𝓘(ℂ, Space k)
    have hexact_to_cot : Exact 𝓘(ℂ, Space n) w →
        Realizes 𝓘(ℂ, Space n) (cotModel I) w (tautological (X := W × Space k) I) := by
      rintro ⟨a, ha, hda⟩
      let ι : W → W × Space k := fun x ↦ (x, 0)
      have hι : ContMDiff 𝓘(ℂ, Space n) I ∞ ι := contMDiff_id.prodMk contMDiff_const
      let f : W → Cotangent I (W × Space k) := fun x ↦
        ⟨(x, 0), (a x).comp (mfderiv I 𝓘(ℂ, Space n) Prod.fst (x, 0))⟩
      have hf_smooth : ContMDiff 𝓘(ℂ, Space n) (cotModel I) ∞ f := by
        have hpull : HolomorphicOne I (pull I 𝓘(ℂ, Space n) (@Prod.fst W (Space k)) a) :=
          holomorphicOne_pull contMDiff_fst ha
        exact hpull.comp hι
      have hf_left : ∀ x, (f x).1.1 = x := fun _ => rfl
      have hleft_cont : Continuous (fun p : Cotangent I (W × Space k) ↦ p.1.1) :=
        continuous_fst.comp (contMDiff_proj (IB := I) (n := ∞) _).continuous
      have hf_emb : Topology.IsEmbedding f :=
        isEmbedding_of_leftInverse hf_left hf_smooth.continuous hleft_cont
      have hleft_smooth : ContMDiff (cotModel I) 𝓘(ℂ, Space n) ∞
          (fun p : Cotangent I (W × Space k) ↦ p.1.1) :=
        contMDiff_fst.comp (contMDiff_proj _)
      have hf_inj : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Space n) (cotModel I) f x) := by
        intro x
        have hcomp : mfderiv (cotModel I) 𝓘(ℂ, Space n)
            (fun p : Cotangent I (W × Space k) ↦ p.1.1) (f x) ∘
            mfderiv 𝓘(ℂ, Space n) (cotModel I) f x = id := by
          ext v
          have h := mfderiv_comp x ((hleft_smooth (f x)).mdifferentiableAt (by simp))
            ((hf_smooth x).mdifferentiableAt (by simp))
          have hid : ((fun p : Cotangent I (W × Space k) ↦ p.1.1) ∘ f) = id := funext hf_left
          rw [hid, mfderiv_id] at h
          exact congrArg (fun L => L v) h.symm
        exact Function.LeftInverse.injective (congrFun hcomp)
      have hpull_eq : pull 𝓘(ℂ, Space n) (cotModel I) f (tautological (X := W × Space k) I) = a := by
        ext x v
        simp only [pull, tautological, f, ContinuousLinearMap.comp_apply]
        have h1 : mfderiv (cotModel I) I Bundle.TotalSpace.proj (f x)
            (mfderiv 𝓘(ℂ, Space n) (cotModel I) f x v) =
            mfderiv 𝓘(ℂ, Space n) I ι x v := by
          have h := mfderiv_comp x ((contMDiff_proj (n := ∞) _ (f x)).mdifferentiableAt (by simp))
            ((hf_smooth x).mdifferentiableAt (by simp))
          exact congrArg (fun L => L v) h.symm
        rw [h1]
        have h2 : mfderiv I 𝓘(ℂ, Space n) Prod.fst (x, (0 : Space k))
            (mfderiv 𝓘(ℂ, Space n) I ι x v) = v := by
          have h := mfderiv_comp x (mdifferentiableAt_fst (x := (x, (0 : Space k))))
            ((hι x).mdifferentiableAt (by simp))
          have hid : (Prod.fst ∘ ι) = id := rfl
          rw [hid, mfderiv_id] at h
          exact congrArg (fun L => L v) h.symm
        rw [h2]
      exact ⟨f, hf_smooth, hf_emb, hf_inj, by rw [hpull_eq, hda]⟩
    have hexact_to_contact : Exact 𝓘(ℂ, Space n) w →
        Realizes 𝓘(ℂ, Space n) (contactModel I) w (normalizedContact (X := W × Space k) I) := by
      intro hex
      obtain ⟨f, hf_smooth, hf_emb, hf_inj, hfd⟩ := hexact_to_cot hex
      let g : W → ContactChart I (W × Space k) := fun x ↦ (f x, 0)
      have hg_smooth : ContMDiff 𝓘(ℂ, Space n) (contactModel I) ∞ g :=
        hf_smooth.prodMk contMDiff_const
      have hg_emb : Topology.IsEmbedding g :=
        (isEmbedding_of_leftInverse (f := fun p : Cotangent I (W × Space k) ↦ (p, (0 : ℂ)))
          (g := Prod.fst) (fun _ => rfl) (continuous_id.prodMk continuous_const)
          continuous_fst).comp hf_emb
      have hg_inj : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Space n) (contactModel I) g x) := by
        intro x u v huv
        apply hf_inj x
        have h := mfderiv_comp x (mdifferentiableAt_fst (x := g x))
          ((hg_smooth x).mdifferentiableAt (by simp))
        have hfu : mfderiv 𝓘(ℂ, Space n) (cotModel I) f x u =
            mfderiv (contactModel I) (cotModel I) Prod.fst (g x)
              (mfderiv 𝓘(ℂ, Space n) (contactModel I) g x u) :=
          congrArg (fun L => L u) h
        have hfv : mfderiv 𝓘(ℂ, Space n) (cotModel I) f x v =
            mfderiv (contactModel I) (cotModel I) Prod.fst (g x)
              (mfderiv 𝓘(ℂ, Space n) (contactModel I) g x v) :=
          congrArg (fun L => L v) h
        rw [hfu, hfv, huv]
      have hpull_eq : pull 𝓘(ℂ, Space n) (contactModel I) g
          (normalizedContact (X := W × Space k) I) =
          pull 𝓘(ℂ, Space n) (cotModel I) f (tautological (X := W × Space k) I) := by
        ext x v
        simp only [pull, normalizedContact, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.add_apply]
        have h1 : mfderiv (contactModel I) (cotModel I) Prod.fst (g x)
            (mfderiv 𝓘(ℂ, Space n) (contactModel I) g x v) =
            mfderiv 𝓘(ℂ, Space n) (cotModel I) f x v := by
          have h := mfderiv_comp x (mdifferentiableAt_fst (x := g x))
            ((hg_smooth x).mdifferentiableAt (by simp))
          exact congrArg (fun L => L v) h.symm
        have h2 : mfderiv (contactModel I) 𝓘(ℂ, ℂ) Prod.snd (g x)
            (mfderiv 𝓘(ℂ, Space n) (contactModel I) g x v) = 0 := by
          have h := mfderiv_comp x (mdifferentiableAt_snd (x := g x))
            ((hg_smooth x).mdifferentiableAt (by simp))
          have hc : (Prod.snd ∘ g) = fun _ => (0 : ℂ) := rfl
          rw [hc, mfderiv_const] at h
          exact congrArg (fun L => L v) h.symm
        simp only [h1]
        have hzero : ∀ c : ℂ, c = 0 → (tautological (X := W × Space k) I (f x))
            (mfderiv 𝓘(ℂ, Space n) (cotModel I) f x v) + c =
            (tautological (X := W × Space k) I (f x))
              (mfderiv 𝓘(ℂ, Space n) (cotModel I) f x v) := fun c hc => by rw [hc, add_zero]
        exact hzero _ h2
      exact ⟨g, hg_smooth, hg_emb, hg_inj, by rw [hpull_eq, hfd]⟩
    refine ⟨⟨hexact_to_cot, ?_⟩, ⟨hexact_to_contact, ?_⟩⟩
    · rintro ⟨f, hf_smooth, _, _, hfd⟩
      exact ⟨pull 𝓘(ℂ, Space n) (cotModel I) f (tautological (X := W × Space k) I),
        holomorphicOne_pull hf_smooth holomorphicOne_tautological, hfd⟩
    · rintro ⟨g, hg_smooth, _, _, hgd⟩
      exact ⟨pull 𝓘(ℂ, Space n) (contactModel I) g (normalizedContact (X := W × Space k) I),
        holomorphicOne_pull hg_smooth holomorphicOne_normalizedContact, hgd⟩
  · intro E _ _ _ Y _ _ _ _ _ a ha ⟨f, hf_smooth, _, _, hfd⟩
    exact ⟨pull 𝓘(ℂ, Space n) 𝓘(ℂ, E) f a, holomorphicOne_pull hf_smooth ha, hfd⟩
