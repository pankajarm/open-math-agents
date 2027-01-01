import OMAStatements.S_mo_335936_c2
import Mathlib

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace SkyPf
open OMA.S_mo_335936_c2 TopCat TopCat.Presheaf

variable {k : Type} [Field k] {X : TopCat.{0}}

/-- The stalk of a sheaf of vector spaces. -/
noncomputable abbrev st (F : Sh k X) (x : X) : ModuleCat.{0} k :=
  (stalkFunctor (ModuleCat.{0} k) x).obj F.1

lemma isZero_of_stalks (F : Sh k X) (h : ∀ x, IsZero (st F x)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  refine TopCat.Presheaf.section_ext F U.unop _ _ fun x hx => ?_
  exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero (h x)) _ _

open Classical in
lemma sky_simple [T1Space X] (x : X) : Simple (sky k X x) := by
  have sx : Simple (st (sky k X x) x) :=
    Simple.of_iso (skyscraperPresheafStalkOfSpecializes x (ModuleCat.of k k) specializes_rfl)
  constructor
  intro G f hf
  constructor
  · intro hi h0
    subst h0
    have hz : IsZero (sky k X x) := by
      rw [IsZero.iff_id_eq_zero]
      have := IsIso.inv_hom_id (0 : G ⟶ sky k X x)
      rw [← this, comp_zero]
    have h1 : IsZero (st (sky k X x) x) := by
      have e := (Sheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x).map_isZero hz
      exact e
    exact Simple.not_isZero _ h1
  · intro h0
    have hm := (mono_iff_stalk_mono f).mp hf
    have hy : ∀ y, y ≠ x → IsZero (st (sky k X x) y) := by
      intro y hy
      have : ¬ x ⤳ y := fun h => hy (specializes_iff_eq.mp h).symm
      exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal x (ModuleCat.of k k) this).isZero
    have hGy : ∀ y, y ≠ x → IsZero (st G y) := fun y h => by
      have := hm y
      exact IsZero.of_mono ((stalkFunctor _ y).map f.1) (hy y h)
    have hGx : ¬ IsZero (st G x) := by
      intro hz
      apply h0
      apply IsZero.eq_zero_of_src
      apply isZero_of_stalks
      intro y
      by_cases h : y = x
      · exact h ▸ hz
      · exact hGy y h
    have : ∀ y, IsIso ((stalkFunctor (ModuleCat.{0} k) y).map f.1) := by
      intro y
      have := hm y
      by_cases h : y = x
      · subst h
        have := sx
        refine isIso_of_mono_of_nonzero (f := (stalkFunctor (ModuleCat.{0} k) y).map f.1) ?_
        intro h'
        exact hGx (IsZero.of_mono_eq_zero _ h')
      · exact isIso_of_source_target_iso_zero _ (hGy y h).isoZero (hy y h).isoZero
    exact isIso_of_stalkFunctor_map_iso f

open Classical in
lemma exists_epi [T1Space X] (F : Sh k X) (hF : ¬ IsZero F) :
    ∃ (x : X) (p : F ⟶ sky k X x), Epi p := by
  obtain ⟨x, hx⟩ : ∃ x, ¬ IsZero (st F x) := by
    by_contra h
    push Not at h
    exact hF (isZero_of_stalks F h)
  have hn : Nontrivial (st F x) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hx (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨v, hv⟩ := exists_ne (0 : st F x)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  let adj := stalkSkyscraperSheafAdjunction (X := X) (C := ModuleCat.{0} k) x
  let g : (Sheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x).obj F ⟶
    ModuleCat.of k k := ModuleCat.ofHom φ
  have := sky_simple (k := k) x
  let p : F ⟶ sky k X x := adj.homEquiv F (ModuleCat.of k k) g
  have hi : HasImage p := (inferInstance : HasImages (Sh k X)).has_image p
  refine ⟨x, p, epi_of_nonzero_to_simple fun h => hφ ?_⟩
  change adj.homEquiv F (ModuleCat.of k k) g = 0 at h
  have h2 : g = 0 := by
    rw [← (adj.homEquiv F (ModuleCat.of k k)).symm_apply_apply g, h, adj.homEquiv_counit]
    have := Functor.preservesZeroMorphisms_of_isLeftAdjoint
      (Sheaf.forget (ModuleCat.{0} k) X ⋙ stalkFunctor (ModuleCat.{0} k) x)
    exact (congrArg (· ≫ _) (Functor.map_zero _ _ _)).trans zero_comp
  exact congrArg (fun q => (ModuleCat.Hom.hom q) v) h2

end SkyPf

open OMA.S_mo_335936_c2 SkyPf in
theorem OMA.solution : type_of% @OMA.S_mo_335936_c2.main := by
  intro k _ X _
  refine ⟨inferInstance, fun F hF => ?_, exists_epi, fun S => ⟨fun hS => ?_, ?_⟩⟩
  · obtain ⟨x, p, hp⟩ := exists_epi F hF
    exact ⟨F, _, 𝟙 F, p, inferInstance, hp, sky_simple x⟩
  · obtain ⟨x, p, hp⟩ := exists_epi S (Simple.not_isZero S)
    have := sky_simple (k := k) x
    have : IsIso p := isIso_of_epi_of_nonzero (fun h => by
      exact Simple.not_isZero (sky k X x) (IsZero.of_epi_eq_zero p h))
    exact ⟨x, ⟨asIso p⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    have := sky_simple (k := k) x
    exact Simple.of_iso e
