import OMAStatements.S_mo_371697
import Mathlib
-- Credit: @pankajarm

open CategoryTheory DualNumber

namespace OMA.S_mo_371697_pf

open OMA.S_mo_371697

theorem compare_surj {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) : Function.Surjective (compare f) := by
  rintro ⟨⟨a, w⟩, hy⟩
  obtain ⟨a', ha'⟩ := hf w.snd
  have hy' : f a = w.fst := hy
  refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr a', ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · show TrivSqZeroExt.fst (TrivSqZeroExt.inl a + TrivSqZeroExt.inr a' : A[ε]) = a
    simp
  · show ((f (TrivSqZeroExt.fst (TrivSqZeroExt.inl a + TrivSqZeroExt.inr a' : A[ε])),
        f (TrivSqZeroExt.snd (TrivSqZeroExt.inl a + TrivSqZeroExt.inr a' : A[ε]))) : B[ε]) = w
    apply TrivSqZeroExt.ext
    · show f (TrivSqZeroExt.fst (TrivSqZeroExt.inl a + TrivSqZeroExt.inr a' : A[ε])) = w.fst
      simp [hy']
    · show f (TrivSqZeroExt.snd (TrivSqZeroExt.inl a + TrivSqZeroExt.inr a' : A[ε])) = w.snd
      simp [ha']

theorem compare_sqz {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) : ∀ x y : A[ε], compare f x = 0 → compare f y = 0 → x * y = 0 := by
  intro x y hx _ 
  have h1 : x.fst = 0 := by
    have := congrArg (fun z => z.1.1) hx
    exact this
  have h2 : y.fst = 0 := by
    have := congrArg (fun z => z.1.1) ‹compare f y = 0›
    exact this
  apply TrivSqZeroExt.ext
  · simp [h1]
  · simp [h1, h2]

end OMA.S_mo_371697_pf

open CategoryTheory DualNumber OMA.S_mo_371697 OMA.S_mo_371697_pf in
theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  refine ⟨compare_surj f hf, ?_⟩
  intro F hF U V r s q c hglue x HA HB restrict classA classB hrep hinv hcompat h
  obtain ⟨z, i, rfl⟩ := hrep h
  obtain ⟨p, a, b, hab⟩ := hglue x z i
  obtain ⟨d, ⟨e⟩⟩ := hF (joint f) (compare f) (compare_surj f hf) (compare_sqz f) p
  refine ⟨classA d (U.mapIso e ≪≫ a), ?_⟩
  rw [hcompat]
  apply hinv _ _ _ _ (V.mapIso e ≪≫ b)
  have hn := c.hom.naturality e.hom
  apply Iso.ext
  have hab' := congrArg Iso.hom hab
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc] at hab' ⊢
  rw [hab']
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc]
  simp only [Iso.app_hom]
  rw [hn, Category.assoc]
