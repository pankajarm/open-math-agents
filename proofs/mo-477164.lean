import OMAStatements.S_mo_477164
import Mathlib

-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.S_mo_477164.additive_part {T : Type*} [Category T] [Preadditive T]
    [HasBinaryBiproducts T] {B C : T} (f : B ⟶ C) :
    OMA.S_mo_477164.IsSummandInclusion f ↔
      ∃ (r : C ⟶ B) (D : T) (i : D ⟶ C) (p : C ⟶ D),
        f ≫ r = 𝟙 B ∧ i ≫ p = 𝟙 D ∧ p ≫ i = 𝟙 C - r ≫ f := by
  constructor
  · rintro ⟨D, e, hf⟩
    have hf' : f = biprod.inl ≫ e.inv := by rw [← hf]; simp
    refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hf]; simp
    · simp
    · rw [eq_sub_iff_add_eq, hf']
      simp only [Category.assoc]
      rw [← Preadditive.comp_add, ← Category.assoc biprod.snd, ← Category.assoc biprod.fst,
        ← Preadditive.add_comp, add_comm, biprod.total]
      simp
  · rintro ⟨r, D, i, p, h1, h2, h3⟩
    have hfp : f ≫ p = 0 := by
      have : f ≫ p = f ≫ (p ≫ i) ≫ p := by simp [h2]
      rw [h3, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        Category.assoc, reassoc_of% h1, sub_self] at this
      exact this
    have hir : i ≫ r = 0 := by
      have : i ≫ r = i ≫ (p ≫ i) ≫ r := by rw [← Category.assoc, ← Category.assoc, h2,
        Category.id_comp]
      rw [h3, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp] at this
      simp only [Category.assoc, h1, Category.comp_id, sub_self] at this
      exact this
    refine ⟨D, ⟨biprod.lift r p, biprod.desc f i, ?_, ?_⟩, ?_⟩
    · rw [biprod.lift_desc, h3, add_sub_cancel]
    · ext <;> simp [h1, h2, hfp, hir]
    · ext <;> simp [h1, hfp]

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  refine ⟨fun f => OMA.S_mo_477164.additive_part f, ?_⟩
  intro T _ _ _ _ _ _ t ht
  have hsplit : t.mor₃ = 0 → OMA.S_mo_477164.IsSummandInclusion t.mor₁ := by
    intro h0
    obtain ⟨e, he, -⟩ := exists_iso_binaryBiproduct_of_distTriang t ht h0
    exact ⟨t.obj₃, e, he⟩
  refine ⟨⟨fun ⟨D, e, he⟩ => ?_, hsplit⟩, ?_⟩
  · apply Triangle.mor₃_eq_zero_of_mono₁ t ht
    refine ⟨fun g h hgh => ?_⟩
    have := congrArg (fun k => k ≫ e.hom ≫ biprod.fst) hgh
    simpa [reassoc_of% he] using this
  · intro n r hr hiso
    apply hsplit
    apply Triangle.mor₃_eq_zero_of_mono₁ t ht
    refine ⟨fun g h hgh => ?_⟩
    have := congrArg (fun k => k ≫ r ≫ inv (n • 𝟙 t.obj₁)) hgh
    simpa [reassoc_of% hr] using this
