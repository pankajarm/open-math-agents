import OMAStatements.S_mo_365581
import Mathlib

namespace OMA.W3025

open CategoryTheory AlgebraicGeometry Limits Opposite

/-- Separation lemma: a compact set of pairs, each separated by a clopen set, avoids
`V × V` for a suitable open neighbourhood `V` of any given point. -/
theorem exists_nbhd {X : Type} [TopologicalSpace X] (K : Set (X × X)) (hK : IsCompact K)
    (hsep : ∀ z ∈ K, ∃ A : Set X, IsClopen A ∧ z.1 ∈ A ∧ z.2 ∉ A) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ K, ¬ (z.1 ∈ V ∧ z.2 ∈ V) := by
  classical
  choose! A hA using hsep
  let W : X × X → Set (X × X) := fun z =>
    (A z ×ˢ (A z)ᶜ) ∪ ((A z)ᶜ ×ˢ A z)
  have hW : ∀ z ∈ K, W z ∈ nhds z := by
    intro z hz
    obtain ⟨hcl, h1, h2⟩ := hA z hz
    apply IsOpen.mem_nhds
    · exact (hcl.isOpen.prod hcl.compl.isOpen).union (hcl.compl.isOpen.prod hcl.isOpen)
    · left
      exact ⟨h1, h2⟩
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover W hW
  refine ⟨⋂ z ∈ t, (if x ∈ A z then A z else (A z)ᶜ), ?_, ?_, ?_⟩
  · refine isOpen_biInter_finset (fun z hz => ?_)
    have hcl := (hA z (htK z hz)).1
    split_ifs
    · exact hcl.isOpen
    · exact hcl.compl.isOpen
  · simp only [Set.mem_iInter]
    intro z _
    split_ifs with h
    · exact h
    · exact h
  · rintro p hp ⟨h1, h2⟩
    have hp' := hcover hp
    simp only [Set.mem_iUnion] at hp'
    obtain ⟨z, hz, hpz⟩ := hp'
    simp only [Set.mem_iInter] at h1 h2
    have e1 := h1 z hz
    have e2 := h2 z hz
    simp only [W, Set.mem_union, Set.mem_prod, Set.mem_compl_iff] at hpz
    split_ifs at e1 e2 <;> (try simp only [Set.mem_compl_iff] at e1 e2) <;> tauto

end OMA.W3025

open CategoryTheory AlgebraicGeometry Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_365581.main := by
  intro F I U f K H0 H1 H2 H3 H4 H5
  -- Step 1: neighbourhoods on which the charts are injective on test maps.
  have hV : ∀ i (x : U i), ∃ V : (U i).Opens, x ∈ V ∧ ∀ z ∈ K i, ¬ (z.1 ∈ V ∧ z.2 ∈ V) := by
    intro i x
    obtain ⟨V, hVo, hxV, hVK⟩ := OMA.W3025.exists_nbhd (K i) (H3 i) (H5 i) x
    exact ⟨⟨V, hVo⟩, hxV, hVK⟩
  choose V hxV hVK using hV
  -- Step 2: the restricted charts are monomorphisms.
  have hmono : ∀ i (x : U i), Mono (OMA.S_mo_365581.chart (F := F) (f i) (V i x)) := by
    intro i x
    rw [NatTrans.mono_iff_mono_app]
    intro T
    rw [mono_iff_injective]
    intro a' b' h
    by_contra hne
    have hne' : a' ≫ (V i x).ι ≠ b' ≫ (V i x).ι := by
      intro e
      exact hne ((cancel_mono _).1 e)
    obtain ⟨t, ht⟩ := H4 i T.unop (a' ≫ (V i x).ι) (b' ≫ (V i x).ι) (by simpa using h) hne'
    apply hVK i x _ ht
    constructor
    · show (a' ≫ (V i x).ι) t ∈ V i x
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι (V i x)]
      exact ⟨(show T.unop ⟶ (V i x).toScheme from a') t, by simp⟩
    · show (b' ≫ (V i x).ι) t ∈ V i x
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι (V i x)]
      exact ⟨(show T.unop ⟶ (V i x).toScheme from b') t, by simp⟩
  -- Step 3: they are relatively representable open immersions.
  have hOI : ∀ p : (Σ i : I, (U i : Type)),
      (MorphismProperty.presheaf @IsOpenImmersion)
        (OMA.S_mo_365581.chart (F := F) (f p.1) (V p.1 p.2)) := by
    rintro ⟨i, x⟩
    have hE := H1 i (V i x)
    refine ⟨hE.1, fun a b g fst snd hpb => ?_⟩
    have hEt : Etale snd := hE.2 g fst snd hpb
    have := hmono i x
    have hm : Mono (yoneda.map snd) := hpb.mono_snd_of_mono
    have : Mono snd := yoneda.mono_of_mono_map hm
    exact H0 snd hEt this
  -- Step 4: the restricted charts cover `F` Zariski locally.
  let f' : ∀ p : (Σ i : I, (U i : Type)), yoneda.obj (V p.1 p.2).toScheme ⟶ F.obj :=
    fun p => OMA.S_mo_365581.chart (F := F) (f p.1) (V p.1 p.2)
  have hloc : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f') := by
    constructor
    intro T g
    let g' : yoneda.obj T ⟶ F.obj := yonedaEquiv.symm g
    have key := fun t => H2 V hxV T g' t
    choose i x S a b s hbs hcomm using key
    let P : T → Scheme := fun t => (hOI ⟨i t, x t⟩).rep.pullback g'
    let π : ∀ t, P t ⟶ T := fun t => (hOI ⟨i t, x t⟩).rep.snd g'
    have hπ : ∀ t, IsOpenImmersion (π t) := fun t => (hOI ⟨i t, x t⟩).property_snd g'
    have hcov : Presieve.ofArrows P π ∈ Scheme.precoverage @IsOpenImmersion T := by
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun t => ⟨t, ?_⟩, hπ⟩
      refine ⟨(hOI ⟨i t, x t⟩).rep.lift' (a t) (b t) (hcomm t) (s t), ?_⟩
      have h1 : (hOI ⟨i t, x t⟩).rep.lift' (a t) (b t) (hcomm t) ≫ π t = b t :=
        (hOI ⟨i t, x t⟩).rep.lift'_snd _ _ _
      rw [← Scheme.Hom.comp_apply, h1, hbs]
    have hmem : Sieve.generate (Presieve.ofArrows P π) ∈ Scheme.zariskiTopology T :=
      Precoverage.generate_mem_toGrothendieck hcov
    refine Scheme.zariskiTopology.superset_covering ?_ hmem
    rw [Sieve.generate_le_iff]
    rintro Y h ⟨t⟩
    refine ⟨(Sigma.ι (fun p : (Σ i : I, (U i : Type)) => yoneda.obj (V p.1 p.2).toScheme)
      ⟨i t, x t⟩).app (op (P t)) ((hOI ⟨i t, x t⟩).rep.fst' g'), ?_⟩
    have hw := ((hOI ⟨i t, x t⟩).rep.isPullback' g').w
    have hw2 := congr_arg (fun φ => φ.app (op (P t)) (𝟙 (P t))) hw
    simp only [NatTrans.comp_app_apply, yoneda_map_app] at hw2
    rw [← NatTrans.comp_app_apply, Sigma.ι_desc]
    exact hw2
  exact Scheme.LocalRepresentability.isRepresentable hOI
