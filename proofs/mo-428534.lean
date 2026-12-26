import OMAStatements.S_mo_428534
import Mathlib

namespace OMA_H_S
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_428534

lemma iff_test {X S : Scheme.{0}} (q : X ⟶ S) : test q ↔ bundle q := by
  constructor
  · rintro ⟨𝒰, h⟩
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨z, h1, h2, h3, h4⟩ := h i
    have : IsIso (prod.lift (pullback.snd q (𝒰.f i)) z) :=
      AlgebraicGeometry.Flat.isIso_of_surjective_of_mono _
    exact ⟨asIso (prod.lift (pullback.snd q (𝒰.f i)) z), prod.lift_fst _ _⟩
  · rintro ⟨𝒰, h⟩
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨e, he⟩ := h i
    refine ⟨e.hom ≫ prod.snd, ?_⟩
    have hm : prod.lift (pullback.snd q (𝒰.f i)) (e.hom ≫ prod.snd) = e.hom := by
      apply Limits.prod.hom_ext
      · exact (prod.lift_fst _ _).trans he.symm
      · exact prod.lift_snd _ _
    simp only [hm]
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end OMA_H_S

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_428534 in
theorem OMA.solution : type_of% @OMA.S_mo_428534.main := by
  refine ⟨fun X S q => OMA_H_S.iff_test q, ?_, ?_, ?_⟩
  · intro X e he
    have w : e ≫ e = e ≫ 𝟙 X := by simpa using he
    have h1 : equalizer.lift e w ≫ equalizer.ι e (𝟙 X) = e := equalizer.lift_ι _ _
    have hc : equalizer.ι e (𝟙 X) ≫ e = equalizer.ι e (𝟙 X) := by
      simpa using equalizer.condition e (𝟙 X)
    have h2 : equalizer.ι e (𝟙 X) ≫ equalizer.lift e w = 𝟙 _ := by
      apply equalizer.hom_ext
      rw [Category.assoc, h1, hc, Category.id_comp]
    refine ⟨equalizer.lift e w, h1, h2, ⟨?_, ?_⟩, OMA_H_S.iff_test _⟩
    · apply equalizer.hom_ext
      rw [Category.assoc, Category.assoc, h1, he, Category.id_comp]
    · intro W h hh
      rw [Category.id_comp] at hh
      refine ⟨equalizer.ι e (𝟙 X) ≫ h, ?_, ?_⟩
      · show equalizer.lift e w ≫ equalizer.ι e (𝟙 X) ≫ h = h
        rw [← Category.assoc, h1, hh]
      · intro g hg
        rw [← hg, ← Category.assoc, h2, Category.id_comp]
  · intro X S q _ _ _
    refine ⟨pullback.condition, fun W h hh => ?_⟩
    have hd : ∀ {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ X), g₁ ≫ q = g₂ ≫ q → g₁ ≫ h = g₂ ≫ h := by
      intro Z g₁ g₂ hg
      have := congrArg (fun t => pullback.lift g₁ g₂ hg ≫ t) hh
      rwa [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at this
    exact ⟨EffectiveEpi.desc q h hd, EffectiveEpi.fac q h hd,
      fun g hg => EffectiveEpi.uniq q h hd g hg⟩
  · intro X R S T a b q p hq hp
    obtain ⟨g, hg, -⟩ := hq.2 T p hp.1
    obtain ⟨g', hg', -⟩ := hp.2 S q hq.1
    have i1 : g ≫ g' = 𝟙 S :=
      (hq.2 S q hq.1).unique (by rw [← Category.assoc, hg, hg']) (Category.comp_id q)
    have i2 : g' ≫ g = 𝟙 T :=
      (hp.2 T p hp.1).unique (by rw [← Category.assoc, hg', hg]) (Category.comp_id p)
    refine ⟨⟨g, g', i1, i2⟩, hg, fun e' he' => ?_⟩
    apply Iso.ext
    exact (hq.2 T p hp.1).unique he' hg
