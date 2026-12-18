import OMAStatements.S_mo_513751

namespace OMA.S_mo_513751

/-! ### Helper Lemmas on `IsIso2` and `IsEquiv1` -/

private theorem isIso2_id2 (𝒞 : GlobTwoCat) (f : 𝒞.Cell1) : IsIso2 𝒞 (𝒞.id2 f) := by
  refine ⟨𝒞.id2 f, by rw [𝒞.src2_id2, 𝒞.tgt2_id2], by rw [𝒞.tgt2_id2, 𝒞.src2_id2], ?_, ?_⟩
  · have h := 𝒞.vcomp_id_left (𝒞.id2 f)
    rw [𝒞.src2_id2] at h ⊢
    exact h
  · have h := 𝒞.vcomp_id_right (𝒞.id2 f)
    rw [𝒞.tgt2_id2] at h ⊢
    exact h

private theorem isIso2_symm (𝒞 : GlobTwoCat) {α β : 𝒞.Cell2}
    (hs : 𝒞.src2 β = 𝒞.tgt2 α) (ht : 𝒞.tgt2 β = 𝒞.src2 α)
    (h1 : 𝒞.vcomp α β = 𝒞.id2 (𝒞.src2 α)) (h2 : 𝒞.vcomp β α = 𝒞.id2 (𝒞.tgt2 α)) :
    IsIso2 𝒞 β :=
  ⟨α, ht.symm, hs.symm, by rw [hs]; exact h2, by rw [ht]; exact h1⟩

private theorem isIso2_vcomp (𝒞 : GlobTwoCat) {α β : 𝒞.Cell2}
    (hα : IsIso2 𝒞 α) (hβ : IsIso2 𝒞 β) (h : 𝒞.tgt2 α = 𝒞.src2 β) :
    IsIso2 𝒞 (𝒞.vcomp α β) := by
  obtain ⟨α', hsα, htα, hα1, hα2⟩ := hα
  obtain ⟨β', hsβ, htβ, hβ1, hβ2⟩ := hβ
  have hba : 𝒞.tgt2 β' = 𝒞.src2 α' := htβ.trans (h.symm.trans hsα.symm)
  refine ⟨𝒞.vcomp β' α', ?_, ?_, ?_, ?_⟩
  · rw [𝒞.src2_vcomp β' α' hba, hsβ, 𝒞.tgt2_vcomp α β h]
  · rw [𝒞.tgt2_vcomp β' α' hba, htα, 𝒞.src2_vcomp α β h]
  · rw [𝒞.src2_vcomp α β h, 𝒞.vcomp_assoc α β (𝒞.vcomp β' α') h (by rw [𝒞.src2_vcomp β' α' hba, hsβ]),
        ← 𝒞.vcomp_assoc β β' α' hsβ.symm hba, hβ1, ← h, ← hsα, 𝒞.vcomp_id_left, hα1]
  · rw [𝒞.tgt2_vcomp α β h, 𝒞.vcomp_assoc β' α' (𝒞.vcomp α β) hba (by rw [𝒞.src2_vcomp α β h, htα]),
        ← 𝒞.vcomp_assoc α' α β htα h, hα2, h, 𝒞.vcomp_id_left, hβ2]

private theorem isIso2_hcomp (𝒞 : GlobTwoCat) {α β : 𝒞.Cell2}
    (hα : IsIso2 𝒞 α) (hβ : IsIso2 𝒞 β) (h : 𝒞.tgt1 (𝒞.src2 α) = 𝒞.src1 (𝒞.src2 β)) :
    IsIso2 𝒞 (𝒞.hcomp α β) := by
  obtain ⟨α', hsα, htα, hα1, hα2⟩ := hα
  obtain ⟨β', hsβ, htβ, hβ1, hβ2⟩ := hβ
  have h' : 𝒞.tgt1 (𝒞.src2 α') = 𝒞.src1 (𝒞.src2 β') := by
    rw [hsα, hsβ, ← 𝒞.glob_tgt α, ← 𝒞.glob_src β]; exact h
  refine ⟨𝒞.hcomp α' β', ?_, ?_, ?_, ?_⟩
  · rw [𝒞.src2_hcomp α' β' h', hsα, hsβ, 𝒞.tgt2_hcomp α β h]
  · rw [𝒞.tgt2_hcomp α' β' h', htα, htβ, 𝒞.src2_hcomp α β h]
  · rw [← 𝒞.interchange α α' β β' hsα.symm hsβ.symm h, hα1, hβ1,
        𝒞.hcomp_id2 _ _ h, 𝒞.src2_hcomp α β h]
  · rw [← 𝒞.interchange α' α β' β htα htβ h', hα2, hβ2,
        𝒞.hcomp_id2 _ _ (by rw [← 𝒞.glob_tgt α, ← 𝒞.glob_src β]; exact h),
        𝒞.tgt2_hcomp α β h]

private theorem isEquiv1_id1 (𝒞 : GlobTwoCat) (A : 𝒞.Obj) : IsEquiv1 𝒞 (𝒞.id1 A) := by
  refine ⟨𝒞.id1 A, 𝒞.id2 (𝒞.id1 A), 𝒞.id2 (𝒞.id1 A),
    by rw [𝒞.src1_id1, 𝒞.tgt1_id1], by rw [𝒞.tgt1_id1, 𝒞.src1_id1],
    isIso2_id2 𝒞 _, by rw [𝒞.src2_id2, 𝒞.src1_id1], ?_,
    isIso2_id2 𝒞 _, ?_, by rw [𝒞.tgt2_id2, 𝒞.tgt1_id1]⟩
  · rw [𝒞.tgt2_id2]
    have h := 𝒞.comp1_id_left (𝒞.id1 A)
    rw [𝒞.src1_id1] at h
    exact h.symm
  · rw [𝒞.src2_id2]
    have h := 𝒞.comp1_id_left (𝒞.id1 A)
    rw [𝒞.src1_id1] at h
    exact h.symm

private theorem isEquiv1_comp1 (𝒞 : GlobTwoCat) {f₁ f₂ : 𝒞.Cell1}
    (hf₁ : IsEquiv1 𝒞 f₁) (hf₂ : IsEquiv1 𝒞 f₂) (hfg : 𝒞.tgt1 f₁ = 𝒞.src1 f₂) :
    IsEquiv1 𝒞 (𝒞.comp1 f₁ f₂) := by
  obtain ⟨g₁, η₁, ε₁, hsg₁, htg₁, hη₁, hsη₁, htη₁, hε₁, hsε₁, htε₁⟩ := hf₁
  obtain ⟨g₂, η₂, ε₂, hsg₂, htg₂, hη₂, hsη₂, htη₂, hε₂, hsε₂, htε₂⟩ := hf₂
  have hg21 : 𝒞.tgt1 g₂ = 𝒞.src1 g₁ := htg₂.trans (hfg.symm.trans hsg₁.symm)
  let g := 𝒞.comp1 g₂ g₁
  -- η : id1 (src1 f₁) ⇒ (f₁ ; f₂) ; (g₂ ; g₁)
  -- step 1: η₁ : id1 (src1 f₁) ⇒ f₁ ; g₁
  -- step 2: id2 f₁ * η₂ * id2 g₁ : f₁ ; id1 (src1 f₂) ; g₁ ⇒ f₁ ; (f₂ ; g₂) ; g₁
  have hmid1 : 𝒞.tgt1 (𝒞.src2 (𝒞.id2 f₁)) = 𝒞.src1 (𝒞.src2 η₂) := by
    rw [𝒞.src2_id2, hsη₂, 𝒞.src1_id1]; exact hfg
  let α1 := 𝒞.hcomp (𝒞.id2 f₁) η₂
  have hmid2 : 𝒞.tgt1 (𝒞.src2 α1) = 𝒞.src1 (𝒞.src2 (𝒞.id2 g₁)) := by
    dsimp only [α1]
    rw [𝒞.src2_hcomp _ _ hmid1, 𝒞.src2_id2, hsη₂, 𝒞.tgt1_comp1 _ _ (by rw [𝒞.src1_id1]; exact hfg),
        𝒞.tgt1_id1, 𝒞.src2_id2, hsg₁]; exact hfg.symm
  let α := 𝒞.hcomp α1 (𝒞.id2 g₁)
  have hsα : 𝒞.src2 α = 𝒞.comp1 f₁ g₁ := by
    dsimp only [α, α1]
    rw [𝒞.src2_hcomp _ _ hmid2, 𝒞.src2_hcomp _ _ hmid1, 𝒞.src2_id2, hsη₂, 𝒞.src2_id2,
        ← hfg, 𝒞.comp1_id_right]
  have htα : 𝒞.tgt2 α = 𝒞.comp1 (𝒞.comp1 f₁ f₂) g := by
    dsimp only [α, α1, g]
    rw [𝒞.tgt2_hcomp _ _ hmid2, 𝒞.tgt2_hcomp _ _ hmid1, 𝒞.tgt2_id2, htη₂, 𝒞.tgt2_id2,
        ← 𝒞.comp1_assoc f₁ f₂ g₂ hfg hsg₂.symm,
        𝒞.comp1_assoc (𝒞.comp1 f₁ f₂) g₂ g₁ (by rw [𝒞.tgt1_comp1 _ _ hfg]; exact hsg₂.symm) hg21]
  have hαiso : IsIso2 𝒞 α :=
    isIso2_hcomp 𝒞 (isIso2_hcomp 𝒞 (isIso2_id2 𝒞 f₁) hη₂ hmid1) (isIso2_id2 𝒞 g₁) hmid2
  let η := 𝒞.vcomp η₁ α
  have hηiso : IsIso2 𝒞 η := isIso2_vcomp 𝒞 hη₁ hαiso (htη₁.trans hsα.symm)
  -- ε : (g₂ ; g₁) ; (f₁ ; f₂) ⇒ id1 (tgt1 f₂)
  have hmid3 : 𝒞.tgt1 (𝒞.src2 (𝒞.id2 g₂)) = 𝒞.src1 (𝒞.src2 ε₁) := by
    rw [𝒞.src2_id2, hsε₁, 𝒞.src1_comp1 _ _ (htg₁), htg₂, hsg₁]; exact hfg.symm
  let β1 := 𝒞.hcomp (𝒞.id2 g₂) ε₁
  have hmid4 : 𝒞.tgt1 (𝒞.src2 β1) = 𝒞.src1 (𝒞.src2 (𝒞.id2 f₂)) := by
    dsimp only [β1]
    rw [𝒞.src2_hcomp _ _ hmid3, 𝒞.src2_id2, hsε₁,
        𝒞.tgt1_comp1 _ _ (by rw [𝒞.src1_comp1 _ _ htg₁, htg₂, hsg₁]; exact hfg.symm),
        𝒞.tgt1_comp1 _ _ htg₁, 𝒞.src2_id2]; exact hfg
  let β := 𝒞.hcomp β1 (𝒞.id2 f₂)
  have hsβ : 𝒞.src2 β = 𝒞.comp1 g (𝒞.comp1 f₁ f₂) := by
    dsimp only [β, β1, g]
    rw [𝒞.src2_hcomp _ _ hmid4, 𝒞.src2_hcomp _ _ hmid3, 𝒞.src2_id2, hsε₁, 𝒞.src2_id2,
        ← 𝒞.comp1_assoc g₂ g₁ f₁ hg21 htg₁,
        𝒞.comp1_assoc (𝒞.comp1 g₂ g₁) f₁ f₂ (by rw [𝒞.tgt1_comp1 _ _ hg21]; exact htg₁) hfg]
  have htβ : 𝒞.tgt2 β = 𝒞.comp1 g₂ f₂ := by
    dsimp only [β, β1]
    rw [𝒞.tgt2_hcomp _ _ hmid4, 𝒞.tgt2_hcomp _ _ hmid3, 𝒞.tgt2_id2, htε₁, 𝒞.tgt2_id2,
        hfg, ← htg₂, 𝒞.comp1_id_right]
  have hβiso : IsIso2 𝒞 β :=
    isIso2_hcomp 𝒞 (isIso2_hcomp 𝒞 (isIso2_id2 𝒞 g₂) hε₁ hmid3) (isIso2_id2 𝒞 f₂) hmid4
  let ε := 𝒞.vcomp β ε₂
  have hεiso : IsIso2 𝒞 ε := isIso2_vcomp 𝒞 hβiso hε₂ (htβ.trans hsε₂.symm)
  refine ⟨g, η, ε, ?_, ?_, hηiso, ?_, ?_, hεiso, ?_, ?_⟩
  · rw [𝒞.src1_comp1 _ _ hg21, hsg₂, 𝒞.tgt1_comp1 _ _ hfg]
  · rw [𝒞.tgt1_comp1 _ _ hg21, htg₁, 𝒞.src1_comp1 _ _ hfg]
  · rw [𝒞.src2_vcomp η₁ α (htη₁.trans hsα.symm), hsη₁, 𝒞.src1_comp1 _ _ hfg]
  · rw [𝒞.tgt2_vcomp η₁ α (htη₁.trans hsα.symm), htα]
  · rw [𝒞.src2_vcomp β ε₂ (htβ.trans hsε₂.symm), hsβ]
  · rw [𝒞.tgt2_vcomp β ε₂ (htβ.trans hsε₂.symm), htε₂, 𝒞.tgt1_comp1 _ _ hfg]

private theorem isIso2_map2 {𝒞 𝒟 : WeakBraidedMonTwoCat} (F : StrictBraidedMonTwoFunctor 𝒞 𝒟)
    {α : 𝒞.mon.cat.Cell2} (hα : IsIso2 𝒞.mon.cat α) :
    IsIso2 𝒟.mon.cat (F.map2 α) := by
  obtain ⟨β, hs, ht, h1, h2⟩ := hα
  refine ⟨F.map2 β, ?_, ?_, ?_, ?_⟩
  · rw [F.map_src2, F.map_tgt2, hs]
  · rw [F.map_tgt2, F.map_src2, ht]
  · rw [← F.map_vcomp α β hs.symm, h1, F.map_id2, F.map_src2]
  · rw [← F.map_vcomp β α ht, h2, F.map_id2, F.map_tgt2]

private theorem isEquiv1_map1 {𝒞 𝒟 : WeakBraidedMonTwoCat} (F : StrictBraidedMonTwoFunctor 𝒞 𝒟)
    {f : 𝒞.mon.cat.Cell1} (hf : IsEquiv1 𝒞.mon.cat f) :
    IsEquiv1 𝒟.mon.cat (F.map1 f) := by
  obtain ⟨g, η, ε, hsg, htg, hη, hsη, htη, hε, hsε, htε⟩ := hf
  refine ⟨F.map1 g, F.map2 η, F.map2 ε,
    by rw [F.map_src1, F.map_tgt1, hsg], by rw [F.map_tgt1, F.map_src1, htg],
    isIso2_map2 F hη, by rw [F.map_src2, hsη, F.map_id1, F.map_src1],
    by rw [F.map_tgt2, htη, F.map_comp1 f g hsg.symm],
    isIso2_map2 F hε, by rw [F.map_src2, hsε, F.map_comp1 g f htg],
    by rw [F.map_tgt2, htε, F.map_id1, F.map_tgt1]⟩

/-! ### Part 1: Automatic Yang-Baxter / Reidemeister III 2-Isomorphism -/

private theorem part1_yang_baxter (𝒯 : CransDoublyDegenerate4Tas) (A B C : 𝒯.mon.cat.Obj) :
    ∃ S : 𝒯.mon.cat.Cell2,
      IsIso2 𝒯.mon.cat S ∧
      𝒯.mon.cat.src2 S =
        𝒯.mon.cat.comp1
          (𝒯.mon.t1 (𝒯.mon.cat.id1 A) (𝒯.braid B C))
          (𝒯.mon.cat.comp1
            (𝒯.mon.t1 (𝒯.braid A C) (𝒯.mon.cat.id1 B))
            (𝒯.mon.t1 (𝒯.mon.cat.id1 C) (𝒯.braid A B))) ∧
      𝒯.mon.cat.tgt2 S =
        𝒯.mon.cat.comp1
          (𝒯.mon.t1 (𝒯.braid A B) (𝒯.mon.cat.id1 C))
          (𝒯.mon.cat.comp1
            (𝒯.mon.t1 (𝒯.mon.cat.id1 B) (𝒯.braid A C))
            (𝒯.mon.t1 (𝒯.braid B C) (𝒯.mon.cat.id1 A))) := by
  let α := 𝒯.braidNat (𝒯.braid A B) (𝒯.mon.cat.id1 C)
  obtain ⟨S, hsS, htS, h1, h2⟩ := 𝒯.braidNat_iso (𝒯.braid A B) (𝒯.mon.cat.id1 C)
  refine ⟨S, isIso2_symm 𝒯.mon.cat hsS htS h1 h2, ?_, ?_⟩
  · rw [hsS, 𝒯.tgt2_braidNat, 𝒯.src1_braid, 𝒯.mon.cat.src1_id1, 𝒯.braid_hexL A B C]
    exact 𝒯.mon.cat.comp1_assoc
      (𝒯.mon.t1 (𝒯.mon.cat.id1 A) (𝒯.braid B C))
      (𝒯.mon.t1 (𝒯.braid A C) (𝒯.mon.cat.id1 B))
      (𝒯.mon.t1 (𝒯.mon.cat.id1 C) (𝒯.braid A B))
      (by rw [𝒯.mon.tgt1_t1, 𝒯.mon.src1_t1, 𝒯.mon.cat.tgt1_id1, 𝒯.tgt1_braid, 𝒯.src1_braid, 𝒯.mon.cat.src1_id1, 𝒯.mon.t0_assoc])
      (by rw [𝒯.mon.tgt1_t1, 𝒯.mon.src1_t1, 𝒯.tgt1_braid, 𝒯.mon.cat.tgt1_id1, 𝒯.mon.cat.src1_id1, 𝒯.src1_braid, 𝒯.mon.t0_assoc])
  · rw [htS, 𝒯.src2_braidNat, 𝒯.tgt1_braid, 𝒯.mon.cat.tgt1_id1, 𝒯.braid_hexL B A C]

/-! ### Part 2: Equivalence Relation & 1-Truncated Strictification -/

private def idFunctor (𝒞 : WeakBraidedMonTwoCat) : StrictBraidedMonTwoFunctor 𝒞 𝒞 where
  mapObj := id
  map1 := id
  map2 := id
  map_src1 _ := rfl
  map_tgt1 _ := rfl
  map_src2 _ := rfl
  map_tgt2 _ := rfl
  map_id1 _ := rfl
  map_comp1 _ _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ _ := rfl
  map_hcomp _ _ _ := rfl
  map_unit := rfl
  map_t0 _ _ := rfl
  map_t1 _ _ := rfl
  map_t2 _ _ := rfl
  map_braid _ _ := rfl

private def compFunctor {𝒞 𝒟 ℰ : WeakBraidedMonTwoCat}
    (F : StrictBraidedMonTwoFunctor 𝒞 𝒟) (G : StrictBraidedMonTwoFunctor 𝒟 ℰ) :
    StrictBraidedMonTwoFunctor 𝒞 ℰ where
  mapObj A := G.mapObj (F.mapObj A)
  map1 f := G.map1 (F.map1 f)
  map2 α := G.map2 (F.map2 α)
  map_src1 f := by rw [G.map_src1, F.map_src1]
  map_tgt1 f := by rw [G.map_tgt1, F.map_tgt1]
  map_src2 α := by rw [G.map_src2, F.map_src2]
  map_tgt2 α := by rw [G.map_tgt2, F.map_tgt2]
  map_id1 A := by rw [F.map_id1, G.map_id1]
  map_comp1 f g h := by rw [F.map_comp1 f g h, G.map_comp1 _ _ (by rw [F.map_tgt1, F.map_src1, h])]
  map_id2 f := by rw [F.map_id2, G.map_id2]
  map_vcomp α β h := by rw [F.map_vcomp α β h, G.map_vcomp _ _ (by rw [F.map_tgt2, F.map_src2, h])]
  map_hcomp α β h := by
    rw [F.map_hcomp α β h, G.map_hcomp _ _ (by rw [F.map_src2, F.map_src2, F.map_tgt1, F.map_src1, h])]
  map_unit := by rw [F.map_unit, G.map_unit]
  map_t0 A B := by rw [F.map_t0, G.map_t0]
  map_t1 f g := by rw [F.map_t1, G.map_t1]
  map_t2 α β := by rw [F.map_t2, G.map_t2]
  map_braid A B := by rw [F.map_braid, G.map_braid]

private theorem part2_refl (𝒞 : WeakBraidedMonTwoCat) : Nonempty (BraidedMonTwoEquiv 𝒞 𝒞) :=
  ⟨{ toFun := idFunctor 𝒞
     invFun := idFunctor 𝒞
     unitObj := 𝒞.mon.cat.id1
     src_unitObj := 𝒞.mon.cat.src1_id1
     tgt_unitObj := 𝒞.mon.cat.tgt1_id1
     unitObj_equiv := isEquiv1_id1 𝒞.mon.cat
     counitObj := 𝒞.mon.cat.id1
     src_counitObj := 𝒞.mon.cat.src1_id1
     tgt_counitObj := 𝒞.mon.cat.tgt1_id1
     counitObj_equiv := isEquiv1_id1 𝒞.mon.cat }⟩

private theorem part2_symm (𝒞 𝒟 : WeakBraidedMonTwoCat)
    (h : Nonempty (BraidedMonTwoEquiv 𝒞 𝒟)) : Nonempty (BraidedMonTwoEquiv 𝒟 𝒞) := by
  obtain ⟨E⟩ := h
  have hunit : ∀ B, ∃ g : 𝒟.mon.cat.Cell1,
      𝒟.mon.cat.src1 g = B ∧ 𝒟.mon.cat.tgt1 g = E.toFun.mapObj (E.invFun.mapObj B) ∧
      IsEquiv1 𝒟.mon.cat g := by
    intro B
    obtain ⟨g, η, ε, hsg, htg, hη, hsη, htη, hε, hsε, htε⟩ := E.counitObj_equiv B
    obtain ⟨η', hsη', htη', hη1, hη2⟩ := hη
    obtain ⟨ε', hsε', htε', hε1, hε2⟩ := hε
    refine ⟨g, hsg.trans (E.tgt_counitObj B), htg.trans (E.src_counitObj B),
      ⟨E.counitObj B, ε', η', htg.symm, hsg.symm,
       isIso2_symm 𝒟.mon.cat hsε' htε' hε1 hε2, hsε'.trans (htε.trans (congrArg 𝒟.mon.cat.id1 hsg.symm)),
       htε'.trans hsε,
       isIso2_symm 𝒟.mon.cat hsη' htη' hη1 hη2, hsη'.trans htη,
       htη'.trans (hsη.trans (congrArg 𝒟.mon.cat.id1 htg.symm))⟩⟩
  have hcounit : ∀ A, ∃ g : 𝒞.mon.cat.Cell1,
      𝒞.mon.cat.src1 g = E.invFun.mapObj (E.toFun.mapObj A) ∧ 𝒞.mon.cat.tgt1 g = A ∧
      IsEquiv1 𝒞.mon.cat g := by
    intro A
    obtain ⟨g, η, ε, hsg, htg, hη, hsη, htη, hε, hsε, htε⟩ := E.unitObj_equiv A
    obtain ⟨η', hsη', htη', hη1, hη2⟩ := hη
    obtain ⟨ε', hsε', htε', hε1, hε2⟩ := hε
    refine ⟨g, hsg.trans (E.tgt_unitObj A), htg.trans (E.src_unitObj A),
      ⟨E.unitObj A, ε', η', htg.symm, hsg.symm,
       isIso2_symm 𝒞.mon.cat hsε' htε' hε1 hε2, hsε'.trans (htε.trans (congrArg 𝒞.mon.cat.id1 hsg.symm)),
       htε'.trans hsε,
       isIso2_symm 𝒞.mon.cat hsη' htη' hη1 hη2, hsη'.trans htη,
       htη'.trans (hsη.trans (congrArg 𝒞.mon.cat.id1 htg.symm))⟩⟩
  exact ⟨{ toFun := E.invFun
           invFun := E.toFun
           unitObj := fun B => Classical.choose (hunit B)
           src_unitObj := fun B => (Classical.choose_spec (hunit B)).1
           tgt_unitObj := fun B => (Classical.choose_spec (hunit B)).2.1
           unitObj_equiv := fun B => (Classical.choose_spec (hunit B)).2.2
           counitObj := fun A => Classical.choose (hcounit A)
           src_counitObj := fun A => (Classical.choose_spec (hcounit A)).1
           tgt_counitObj := fun A => (Classical.choose_spec (hcounit A)).2.1
           counitObj_equiv := fun A => (Classical.choose_spec (hcounit A)).2.2 }⟩

private theorem part2_trans (𝒞 𝒟 ℰ : WeakBraidedMonTwoCat)
    (h1 : Nonempty (BraidedMonTwoEquiv 𝒞 𝒟))
    (h2 : Nonempty (BraidedMonTwoEquiv 𝒟 ℰ)) :
    Nonempty (BraidedMonTwoEquiv 𝒞 ℰ) := by
  obtain ⟨E1⟩ := h1
  obtain ⟨E2⟩ := h2
  refine ⟨{ toFun := compFunctor E1.toFun E2.toFun
            invFun := compFunctor E2.invFun E1.invFun
            unitObj := fun A =>
              𝒞.mon.cat.comp1 (E1.unitObj A) (E1.invFun.map1 (E2.unitObj (E1.toFun.mapObj A)))
            src_unitObj := fun A => by
              rw [𝒞.mon.cat.src1_comp1 _ _ (by rw [E1.tgt_unitObj, E1.invFun.map_src1, E2.src_unitObj]),
                  E1.src_unitObj]
            tgt_unitObj := fun A => by
              rw [𝒞.mon.cat.tgt1_comp1 _ _ (by rw [E1.tgt_unitObj, E1.invFun.map_src1, E2.src_unitObj]),
                  E1.invFun.map_tgt1, E2.tgt_unitObj]; rfl
            unitObj_equiv := fun A =>
              isEquiv1_comp1 𝒞.mon.cat (E1.unitObj_equiv A)
                (isEquiv1_map1 E1.invFun (E2.unitObj_equiv (E1.toFun.mapObj A)))
                (by rw [E1.tgt_unitObj, E1.invFun.map_src1, E2.src_unitObj])
            counitObj := fun C =>
              ℰ.mon.cat.comp1 (E2.toFun.map1 (E1.counitObj (E2.invFun.mapObj C))) (E2.counitObj C)
            src_counitObj := fun C => by
              rw [ℰ.mon.cat.src1_comp1 _ _ (by rw [E2.toFun.map_tgt1, E1.tgt_counitObj, E2.src_counitObj]),
                  E2.toFun.map_src1, E1.src_counitObj]; rfl
            tgt_counitObj := fun C => by
              rw [ℰ.mon.cat.tgt1_comp1 _ _ (by rw [E2.toFun.map_tgt1, E1.tgt_counitObj, E2.src_counitObj]),
                  E2.tgt_counitObj]
            counitObj_equiv := fun C =>
              isEquiv1_comp1 ℰ.mon.cat
                (isEquiv1_map1 E2.toFun (E1.counitObj_equiv (E2.invFun.mapObj C)))
                (E2.counitObj_equiv C)
                (by rw [E2.toFun.map_tgt1, E1.tgt_counitObj, E2.src_counitObj]) }⟩

private theorem part2_strictify_discrete (𝒞 : WeakBraidedMonTwoCat)
    (hdisc : IsLocallyDiscrete 𝒞.mon.cat) :
    ∃ 𝒯 : CransDoublyDegenerate4Tas,
      Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak) ∧
      Nonempty (BraidedMonTwoEquiv 𝒞 𝒯.toWeak) := by
  have hst : ∀ α : 𝒞.mon.cat.Cell2, 𝒞.mon.cat.src2 α = 𝒞.mon.cat.tgt2 α := by
    intro α
    have h := congrArg 𝒞.mon.cat.tgt2 (hdisc α)
    rw [𝒞.mon.cat.tgt2_id2] at h
    exact h.symm
  let 𝒯 : CransDoublyDegenerate4Tas :=
    { mon := 𝒞.mon
      braid := 𝒞.braid
      src1_braid := 𝒞.src1_braid
      tgt1_braid := 𝒞.tgt1_braid
      braid_equiv := 𝒞.braid_equiv
      braidNat := 𝒞.braidNat
      src2_braidNat := 𝒞.src2_braidNat
      tgt2_braidNat := 𝒞.tgt2_braidNat
      braidNat_iso := 𝒞.braidNat_iso
      braid_unit_left := fun A => by
        rw [← 𝒞.src2_unitL A, hst (𝒞.unitL A), 𝒞.tgt2_unitL A]
      braid_unit_right := fun A => by
        rw [← 𝒞.src2_unitR A, hst (𝒞.unitR A), 𝒞.tgt2_unitR A]
      braid_hexL := fun A B C => by
        rw [← 𝒞.src2_hexL A B C, hst (𝒞.hexL A B C), 𝒞.tgt2_hexL A B C]
      braid_hexR := fun A B C => by
        rw [← 𝒞.src2_hexR A B C, hst (𝒞.hexR A B C), 𝒞.tgt2_hexR A B C] }
  let toF : StrictBraidedMonTwoFunctor 𝒞 𝒯.toWeak :=
    { mapObj := id, map1 := id, map2 := id
      map_src1 := fun _ => rfl, map_tgt1 := fun _ => rfl
      map_src2 := fun _ => rfl, map_tgt2 := fun _ => rfl
      map_id1 := fun _ => rfl, map_comp1 := fun _ _ _ => rfl
      map_id2 := fun _ => rfl, map_vcomp := fun _ _ _ => rfl
      map_hcomp := fun _ _ _ => rfl, map_unit := rfl
      map_t0 := fun _ _ => rfl, map_t1 := fun _ _ => rfl
      map_t2 := fun _ _ => rfl, map_braid := fun _ _ => rfl }
  let invF : StrictBraidedMonTwoFunctor 𝒯.toWeak 𝒞 :=
    { mapObj := id, map1 := id, map2 := id
      map_src1 := fun _ => rfl, map_tgt1 := fun _ => rfl
      map_src2 := fun _ => rfl, map_tgt2 := fun _ => rfl
      map_id1 := fun _ => rfl, map_comp1 := fun _ _ _ => rfl
      map_id2 := fun _ => rfl, map_vcomp := fun _ _ _ => rfl
      map_hcomp := fun _ _ _ => rfl, map_unit := rfl
      map_t0 := fun _ _ => rfl, map_t1 := fun _ _ => rfl
      map_t2 := fun _ _ => rfl, map_braid := fun _ _ => rfl }
  refine ⟨𝒯, ⟨{
    toFun := toF, invFun := invF
    left_inv_obj := fun _ => rfl, right_inv_obj := fun _ => rfl
    left_inv_1 := fun _ => rfl, right_inv_1 := fun _ => rfl
    left_inv_2 := fun _ => rfl, right_inv_2 := fun _ => rfl
    map_hexL := fun A B C => by
      dsimp only [toF, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [hdisc (𝒞.hexL A B C), 𝒞.src2_hexL A B C]; rfl
    map_hexR := fun A B C => by
      dsimp only [toF, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [hdisc (𝒞.hexR A B C), 𝒞.src2_hexR A B C]; rfl
    map_unitL := fun A => by
      dsimp only [toF, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [hdisc (𝒞.unitL A), 𝒞.src2_unitL A]; rfl
    map_unitR := fun A => by
      dsimp only [toF, CransDoublyDegenerate4Tas.toWeak, 𝒯]
      rw [hdisc (𝒞.unitR A), 𝒞.src2_unitR A]; rfl }⟩,
    ⟨{ toFun := toF, invFun := invF
       unitObj := 𝒞.mon.cat.id1, src_unitObj := 𝒞.mon.cat.src1_id1, tgt_unitObj := 𝒞.mon.cat.tgt1_id1
       unitObj_equiv := isEquiv1_id1 𝒞.mon.cat
       counitObj := 𝒞.mon.cat.id1, src_counitObj := 𝒞.mon.cat.src1_id1, tgt_counitObj := 𝒞.mon.cat.tgt1_id1
       counitObj_equiv := isEquiv1_id1 𝒞.mon.cat }⟩⟩

/-! ### Part 3: Strict-Isomorphism Obstruction -/

private theorem part3_obstruction (𝒞 : WeakBraidedMonTwoCat)
    (h : (∃ A B C, 𝒞.hexL A B C ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.hexL A B C))) ∨
         (∃ A, 𝒞.unitL A ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.unitL A)))) :
    ¬ ∃ 𝒯 : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak) := by
  rintro ⟨𝒯, ⟨I⟩⟩
  rcases h with ⟨A, B, C, hne⟩ | ⟨A, hne⟩
  · have h1 : I.toFun.map2 (𝒞.hexL A B C) =
        I.toFun.map2 (𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.hexL A B C))) := by
      rw [I.map_hexL, I.toFun.map_id2, 𝒞.src2_hexL, I.toFun.map_braid, I.toFun.map_t0]
      rfl
    have h2 := congrArg I.invFun.map2 h1
    rw [I.left_inv_2, I.left_inv_2] at h2
    exact hne h2
  · have h1 : I.toFun.map2 (𝒞.unitL A) =
        I.toFun.map2 (𝒞.mon.cat.id2 (𝒞.mon.cat.src2 (𝒞.unitL A))) := by
      rw [I.map_unitL, I.toFun.map_id2, 𝒞.src2_unitL, I.toFun.map_braid, I.toFun.map_unit]
      rfl
    have h2 := congrArg I.invFun.map2 h1
    rw [I.left_inv_2, I.left_inv_2] at h2
    exact hne h2

/-! ### Part 4: Concrete Non-Trivial 2-Dimensional Witnesses -/

private def twistCat : GlobTwoCat where
  Obj := Unit
  Cell1 := Unit
  Cell2 := Bool
  src1 _ := ()
  tgt1 _ := ()
  src2 _ := ()
  tgt2 _ := ()
  glob_src _ := rfl
  glob_tgt _ := rfl
  id1 _ := ()
  src1_id1 _ := rfl
  tgt1_id1 _ := rfl
  comp1 _ _ := ()
  src1_comp1 _ _ _ := rfl
  tgt1_comp1 _ _ _ := rfl
  comp1_id_left _ := rfl
  comp1_id_right _ := rfl
  comp1_assoc _ _ _ _ _ := rfl
  id2 _ := false
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  vcomp := xor
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ _ := rfl
  vcomp_id_left a := by cases a <;> rfl
  vcomp_id_right a := by cases a <;> rfl
  vcomp_assoc a b c _ _ := by cases a <;> cases b <;> cases c <;> rfl
  hcomp := xor
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ := rfl
  interchange a1 a2 b1 b2 _ _ _ := by cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def twistMon : StrictMonTwoCat where
  cat := twistCat
  unit := ()
  t0 _ _ := ()
  t0_assoc _ _ _ := rfl
  t0_unit_left _ := rfl
  t0_unit_right _ := rfl
  t1 _ _ := ()
  src1_t1 _ _ := rfl
  tgt1_t1 _ _ := rfl
  t1_id1 _ _ := rfl
  t1_comp1 _ _ _ _ _ _ := rfl
  t1_assoc _ _ _ := rfl
  t1_unit_left _ := rfl
  t1_unit_right _ := rfl
  t2 := xor
  src2_t2 _ _ := rfl
  tgt2_t2 _ _ := rfl
  t2_id2 _ _ := rfl
  t2_vcomp a1 a2 b1 b2 _ _ := by cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  t2_hcomp a1 a2 b1 b2 _ _ := by cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem twist_isIso2 (b : Bool) : IsIso2 twistCat b :=
  ⟨b, rfl, rfl, by cases b <;> rfl, by cases b <;> rfl⟩

private def twistHexModel : WeakBraidedMonTwoCat where
  mon := twistMon
  braid _ _ := ()
  src1_braid _ _ := rfl
  tgt1_braid _ _ := rfl
  braid_equiv _ _ := isEquiv1_id1 twistCat ()
  braidNat _ _ := false
  src2_braidNat _ _ := rfl
  tgt2_braidNat _ _ := rfl
  braidNat_iso _ _ := twist_isIso2 false
  hexL _ _ _ := true
  src2_hexL _ _ _ := rfl
  tgt2_hexL _ _ _ := rfl
  hexL_iso _ _ _ := twist_isIso2 true
  hexR _ _ _ := false
  src2_hexR _ _ _ := rfl
  tgt2_hexR _ _ _ := rfl
  hexR_iso _ _ _ := twist_isIso2 false
  unitL _ := false
  src2_unitL _ := rfl
  tgt2_unitL _ := rfl
  unitL_iso _ := twist_isIso2 false
  unitR _ := false
  src2_unitR _ := rfl
  tgt2_unitR _ := rfl
  unitR_iso _ := twist_isIso2 false

private def cransZ2Cat : GlobTwoCat where
  Obj := Bool
  Cell1 := Bool × Bool
  Cell2 := Bool × Bool × Bool
  src1 f := f.1
  tgt1 f := f.1
  src2 α := (α.1, α.2.1)
  tgt2 α := (α.1, α.2.1)
  glob_src _ := rfl
  glob_tgt _ := rfl
  id1 A := (A, false)
  src1_id1 _ := rfl
  tgt1_id1 _ := rfl
  comp1 f g := (f.1, xor f.2 g.2)
  src1_comp1 _ _ _ := rfl
  tgt1_comp1 f g h := h
  comp1_id_left f := by rcases f with ⟨a, b⟩; cases b <;> rfl
  comp1_id_right f := by rcases f with ⟨a, b⟩; cases b <;> rfl
  comp1_assoc f g h _ _ := by
    rcases f with ⟨a1, b1⟩; rcases g with ⟨a2, b2⟩; rcases h with ⟨a3, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  id2 f := (f.1, f.2, false)
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  vcomp α β := (α.1, α.2.1, xor α.2.2 β.2.2)
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp α β h := h
  vcomp_id_left α := by rcases α with ⟨a, f, b⟩; cases b <;> rfl
  vcomp_id_right α := by rcases α with ⟨a, f, b⟩; cases b <;> rfl
  vcomp_assoc α β γ _ _ := by
    rcases α with ⟨a1, f1, b1⟩; rcases β with ⟨a2, f2, b2⟩; rcases γ with ⟨a3, f3, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  hcomp α β := (α.1, xor α.2.1 β.2.1, xor α.2.2 β.2.2)
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ := rfl
  interchange α1 α2 β1 β2 _ _ _ := by
    rcases α1 with ⟨a1, f1, b1⟩; rcases α2 with ⟨a2, f2, b2⟩
    rcases β1 with ⟨c1, g1, d1⟩; rcases β2 with ⟨c2, g2, d2⟩
    cases b1 <;> cases b2 <;> cases d1 <;> cases d2 <;> rfl

private def cransZ2Mon : StrictMonTwoCat where
  cat := cransZ2Cat
  unit := false
  t0 := xor
  t0_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  t0_unit_left a := by cases a <;> rfl
  t0_unit_right a := by cases a <;> rfl
  t1 f g := (xor f.1 g.1, xor f.2 g.2)
  src1_t1 _ _ := rfl
  tgt1_t1 _ _ := rfl
  t1_id1 _ _ := rfl
  t1_comp1 f1 f2 g1 g2 _ _ := by
    rcases f1 with ⟨a1, b1⟩; rcases f2 with ⟨a2, b2⟩
    rcases g1 with ⟨c1, d1⟩; rcases g2 with ⟨c2, d2⟩
    cases b1 <;> cases b2 <;> cases d1 <;> cases d2 <;> rfl
  t1_assoc f g h := by
    rcases f with ⟨a1, b1⟩; rcases g with ⟨a2, b2⟩; rcases h with ⟨a3, b3⟩
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  t1_unit_left f := by rcases f with ⟨a, b⟩; cases a <;> cases b <;> rfl
  t1_unit_right f := by rcases f with ⟨a, b⟩; cases a <;> cases b <;> rfl
  t2 α β := (xor α.1 β.1, xor α.2.1 β.2.1, xor α.2.2 β.2.2)
  src2_t2 _ _ := rfl
  tgt2_t2 _ _ := rfl
  t2_id2 _ _ := rfl
  t2_vcomp α1 α2 β1 β2 _ _ := by
    rcases α1 with ⟨a1, f1, b1⟩; rcases α2 with ⟨a2, f2, b2⟩
    rcases β1 with ⟨c1, g1, d1⟩; rcases β2 with ⟨c2, g2, d2⟩
    cases b1 <;> cases b2 <;> cases d1 <;> cases d2 <;> rfl
  t2_hcomp α1 α2 β1 β2 _ _ := by
    rcases α1 with ⟨a1, f1, b1⟩; rcases α2 with ⟨a2, f2, b2⟩
    rcases β1 with ⟨c1, g1, d1⟩; rcases β2 with ⟨c2, g2, d2⟩
    cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;>
    cases b1 <;> cases b2 <;> cases d1 <;> cases d2 <;> rfl

private theorem cransZ2_isEquiv1 (f : Bool × Bool) : IsEquiv1 cransZ2Cat f := by
  rcases f with ⟨a, b⟩
  refine ⟨(a, b), (a, false, false), (a, false, false), rfl, rfl,
    isIso2_id2 cransZ2Cat (a, false), rfl, by cases b <;> rfl,
    isIso2_id2 cransZ2Cat (a, false), by cases b <;> rfl, rfl⟩

private def cransZ2Model : CransDoublyDegenerate4Tas where
  mon := cransZ2Mon
  braid A B := (xor A B, A && B)
  src1_braid _ _ := rfl
  tgt1_braid A B := by cases A <;> cases B <;> rfl
  braid_equiv A B := cransZ2_isEquiv1 (xor A B, A && B)
  braidNat f g := (xor f.1 g.1, xor (xor f.2 g.2) (f.1 && g.1), false)
  src2_braidNat _ _ := rfl
  tgt2_braidNat f g := by
    rcases f with ⟨a1, b1⟩; rcases g with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  braidNat_iso f g := isIso2_id2 cransZ2Cat (xor f.1 g.1, xor (xor f.2 g.2) (f.1 && g.1))
  braid_unit_left A := by cases A <;> rfl
  braid_unit_right A := by cases A <;> rfl
  braid_hexL A B C := by cases A <;> cases B <;> cases C <;> rfl
  braid_hexR A B C := by cases A <;> cases B <;> cases C <;> rfl

private theorem part4_witnesses :
    (∃ 𝒞 : WeakBraidedMonTwoCat,
      (∃ α : 𝒞.mon.cat.Cell2, α ≠ 𝒞.mon.cat.id2 (𝒞.mon.cat.src2 α)) ∧
      ¬ ∃ 𝒯 : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso 𝒞 𝒯.toWeak)) ∧
    (∃ 𝒯 : CransDoublyDegenerate4Tas,
      (∃ A B : 𝒯.mon.cat.Obj, 𝒯.braid A B ≠ 𝒯.mon.cat.id1 (𝒯.mon.t0 A B)) ∧
      (∃ α : 𝒯.mon.cat.Cell2, α ≠ 𝒯.mon.cat.id2 (𝒯.mon.cat.src2 α))) := by
  refine ⟨⟨twistHexModel, ⟨true, fun h => Bool.noConfusion h⟩,
    part3_obstruction twistHexModel (Or.inl ⟨(), (), (), fun h => Bool.noConfusion h⟩)⟩,
    ⟨cransZ2Model, ⟨true, true, fun h => Bool.noConfusion (congrArg Prod.snd h)⟩,
     ⟨(false, false, true), fun h => Bool.noConfusion (congrArg (fun x => x.2.2) h)⟩⟩⟩

end OMA.S_mo_513751

theorem OMA.solution : type_of% @OMA.S_mo_513751.main :=
  ⟨OMA.S_mo_513751.part1_yang_baxter,
   ⟨OMA.S_mo_513751.part2_refl,
    OMA.S_mo_513751.part2_symm,
    OMA.S_mo_513751.part2_trans,
    OMA.S_mo_513751.part2_strictify_discrete⟩,
   OMA.S_mo_513751.part3_obstruction,
   OMA.S_mo_513751.part4_witnesses⟩
