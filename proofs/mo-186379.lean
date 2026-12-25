import OMAStatements.S_mo_186379
import Mathlib

open CategoryTheory AlgebraicGeometry Limits
open OMA.S_mo_186379

universe u

namespace OMA_H_S

variable {P : Scheme.{u}} {G : Type} [Group G]

lemma act_mul (ρ : G →* Aut P) (g h : G) (x : P) : (ρ (g*h)).hom x = (ρ g).hom ((ρ h).hom x) := by
  rw [map_mul]; rfl

lemma fix_iff (ρ : G →* Aut P) (g : G) (x : P) :
    FixesPointOver ρ g x ↔ x ∈ Set.range (equalizer.ι (ρ g).hom (𝟙 P)) := by
  constructor
  · rintro ⟨T, t, ⟨z, hz⟩, ht⟩
    have h : t ≫ (ρ g).hom = t ≫ 𝟙 P := by rw [ht, Category.comp_id]
    refine ⟨equalizer.lift t h z, ?_⟩
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
    exact hz
  · intro hx
    refine ⟨_, equalizer.ι (ρ g).hom (𝟙 P), hx, ?_⟩
    rw [equalizer.condition, Category.comp_id]

lemma fix_conj (ρ : G →* Aut P) (g h : G) (x : P) (hx : FixesPointOver ρ g x) :
    FixesPointOver ρ (h * g * h⁻¹) ((ρ h).hom x) := by
  obtain ⟨T, t, ⟨z, hz⟩, ht⟩ := hx
  refine ⟨T, t ≫ (ρ h).hom, ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩, ?_⟩
  have e : (ρ h).hom ≫ (ρ (h*g*h⁻¹)).hom = (ρ g).hom ≫ (ρ h).hom := by
    have : ρ (h*g*h⁻¹) * ρ h = ρ h * ρ g := by
      rw [← map_mul, ← map_mul]; group
    exact congrArg Iso.hom this
  rw [Category.assoc, e, ← Category.assoc, ht]

lemma good [P.IsSeparated] [Finite G] (ρ : G →* Aut P) (hA : AtlasesAreSchemes ρ) (x : P)
    (hx : StabilizerComplemented ρ x) : GoodAt ρ x := by
  classical
  obtain ⟨S, K, hS, hc⟩ := hx
  have hdisj : ∀ k ∈ K, k ∈ S → k = 1 := fun k hk hs =>
    Subgroup.disjoint_def.mp hc.disjoint hs hk
  let F : Set P := ⋃ k ∈ {k : G | k ∈ K ∧ k ≠ 1}, {y | FixesPointOver ρ k y}
  have hF : IsClosed F := by
    refine Set.Finite.isClosed_biUnion (Set.toFinite _) (fun k _ => ?_)
    have : {y | FixesPointOver ρ k y} = Set.range (equalizer.ι (ρ k).hom (𝟙 P)) := by
      ext y; exact fix_iff ρ k y
    rw [this]
    exact (equalizer.ι (ρ k).hom (𝟙 P)).isClosedEmbedding.isClosed_range
  let V : P.Opens := ⟨Fᶜ, hF.isOpen_compl⟩
  have memV : ∀ y, y ∈ V ↔ ∀ k ∈ K, k ≠ 1 → ¬ FixesPointOver ρ k y := by
    intro y
    change y ∈ Fᶜ ↔ _
    simp [F]
  have inv : ∀ k ∈ K, ∀ y, y ∈ V → (ρ k).hom y ∈ V := by
    intro k hk y hy
    rw [memV] at hy ⊢
    intro j hj hj1 hf
    have := fix_conj ρ j k⁻¹ _ hf
    rw [← act_mul, inv_mul_cancel, map_one, inv_inv] at this
    refine hy (k⁻¹ * j * k) (mul_mem (mul_mem (inv_mem hk) hj) hk) ?_ this
    intro h
    apply hj1
    have := congrArg (fun a => k * a * k⁻¹) h
    simpa [mul_assoc] using this
  have hst : Stable ρ K V := by
    intro k hk
    ext y
    constructor
    · intro hy
      have := inv k⁻¹ (inv_mem hk) _ hy
      rwa [← act_mul, inv_mul_cancel, map_one] at this
    · intro hy
      exact inv k hk y hy
  have hfree : FreeOn ρ K V := fun k hk h1 y hy => (memV y).mp hy k hk h1
  obtain ⟨Y, π, hπ, hinv⟩ := hA K V hst hfree
  have orbV : ∀ k ∈ K, (ρ k).hom x ∈ V := by
    intro k hk
    apply inv k hk
    rw [memV]
    intro j hj hj1 hf
    obtain ⟨T, t, ⟨z, hz⟩, ht⟩ := hf
    apply hj1
    apply hdisj j hj
    rw [hS]
    have := congrArg (fun f : T ⟶ P => f z) ht
    simp only [Scheme.Hom.comp_apply] at this
    rwa [hz] at this
  have xV : x ∈ V := by
    have := orbV 1 (one_mem _)
    rwa [map_one] at this
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := π ⟨x, xV⟩) (U := ⊤) trivial
  let U0 : P.Opens := V.ι ''ᵁ (π ⁻¹ᵁ W)
  have hU0 : IsAffineOpen U0 := (hW.preimage π).image_of_isOpenImmersion V.ι
  have orbU : ∀ k ∈ K, (ρ k).hom x ∈ U0 := by
    intro k hk
    let s : Spec (P.residueField x) ⟶ P := P.fromSpecResidueField x
    have hs : Set.range s ⊆ Set.range V.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      simpa [s] using xV
    have ht : Set.range (s ≫ (ρ k).hom) ⊆ Set.range V.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      simpa [s] using orbV k hk
    let s' := IsOpenImmersion.lift V.ι s hs
    let t' := IsOpenImmersion.lift V.ι _ ht
    have e : s' ≫ π = t' ≫ π := by
      apply hinv k hk
      rw [← Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    let z : Spec (P.residueField x) := IsLocalRing.closedPoint (P.residueField x)
    have h1 : s' z = ⟨x, xV⟩ := by
      apply V.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
      simp [s]
    have h2 : V.ι (t' z) = (ρ k).hom x := by
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, Scheme.Hom.comp_apply]
      simp [s]
    refine ⟨t' z, ?_, h2⟩
    change π (t' z) ∈ W
    rw [← Scheme.Hom.comp_apply, ← e, Scheme.Hom.comp_apply, h1]
    exact hxW
  have orbG : ∀ g : G, (ρ g).hom x ∈ U0 := by
    intro g
    obtain ⟨⟨⟨k, hk⟩, ⟨s, hs⟩⟩, h⟩ := (Subgroup.IsComplement'.symm hc).surjective g
    change k * s = g at h
    rw [← h, act_mul, (hS s).mp hs]
    exact orbU k hk
  have : Fintype G := Fintype.ofFinite G
  let U : P.Opens := Finset.univ.inf' Finset.univ_nonempty (fun g : G => (ρ g).hom ⁻¹ᵁ U0)
  have memU : ∀ y, y ∈ U ↔ ∀ g : G, (ρ g).hom y ∈ U0 := by
    intro y
    change y ∈ (U : Set P) ↔ _
    simp only [U, Finset.inf'_eq_inf, TopologicalSpace.Opens.coe_finset_inf]
    simp
  refine ⟨U, (memU x).mpr orbG, ?_, ?_⟩
  · apply Finset.inf'_induction
    · intro a ha b hb
      exact ha.inf hb
    · intro g _
      haveI : IsIso (ρ g).hom := (ρ g).isIso_hom
      exact hU0.preimage_of_isIso (ρ g).hom
  · intro g _
    ext y
    change (ρ g).hom y ∈ U ↔ y ∈ U
    rw [memU, memU]
    constructor
    · intro h a
      have := h (a * g⁻¹)
      rwa [← act_mul, inv_mul_cancel_right] at this
    · intro h a
      rw [← act_mul]
      exact h _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_186379.main := by
  intro P _ _
  constructor
  · intro G _ _ ρ hA
    refine ⟨fun x hx => OMA_H_S.good ρ hA x hx, fun h x => ?_⟩
    obtain ⟨y, hy, hyc⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := {x}))
      ⟨x, subset_closure rfl⟩
    obtain ⟨U, hyU, hU, hs⟩ := OMA_H_S.good ρ hA y (h y hyc)
    exact ⟨U, (specializes_iff_mem_closure.mpr hy).mem_open U.isOpen hyU, hU, hs⟩
  · intro G _ _ _ ρ hA x
    apply OMA_H_S.good ρ hA x
    let S : Subgroup G :=
      { carrier := {g | (ρ g).hom x = x}
        one_mem' := by
          change (ρ 1).hom x = x
          rw [map_one]; rfl
        mul_mem' := by
          intro a b ha hb
          change (ρ (a*b)).hom x = x
          rw [OMA_H_S.act_mul, hb, ha]
        inv_mem' := by
          intro a ha
          change (ρ a⁻¹).hom x = x
          conv_lhs => rw [← ha]
          rw [← OMA_H_S.act_mul, inv_mul_cancel, map_one]; rfl }
    obtain ⟨K, hK⟩ := exists_isCompl S
    refine ⟨S, K, fun g => Iff.rfl, ?_⟩
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hK.disjoint
    rw [← Subgroup.normal_mul, hK.sup_eq_top, Subgroup.coe_top]
