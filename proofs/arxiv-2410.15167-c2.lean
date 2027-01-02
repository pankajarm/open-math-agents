import OMAStatements.S_arxiv_2410_15167_c2
import Mathlib.CategoryTheory.Equivalence

open OMA.S_arxiv_2410_15167_c2

open CategoryTheory

private theorem cut {C : Type} [Category C] {a b x y : C}
    (i : a ⟶ x) (p : x ⟶ a) (j : b ⟶ y) (q : y ⟶ b)
    (hi : i ≫ p = 𝟙 a) (hj : j ≫ q = 𝟙 b) (f : a ⟶ b) :
    i ≫ (p ≫ f ≫ j) ≫ q = f := by
  rw [Category.assoc p, Category.assoc f, hj, Category.comp_id,
    ← Category.assoc, hi, Category.id_comp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167_c2.main := by
  intro C D _ _ F X bend bend' compat
  constructor
  · intro h a b m n i p j q hi hj
    have step : Function.Bijective (fun f : X m ⟶ X n => F.map f) := by
      constructor
      · intro f g e
        apply (bend m n).injective
        apply (h (m+n)).injective
        exact (compat m n f).symm.trans
          ((congrArg (bend' m n) e).trans (compat m n g))
      · intro y
        obtain ⟨t,ht⟩ := (h (m+n)).surjective (bend' m n y)
        obtain ⟨f,rfl⟩ := (bend m n).surjective t
        exact ⟨f, (bend' m n).injective ((compat m n f).trans ht)⟩
    constructor
    · intro f g e
      change F.map f = F.map g at e
      have lift : p ≫ f ≫ j = p ≫ g ≫ j := by
        apply step.injective
        simp only [F.map_comp, e]
      exact (cut i p j q hi hj f).symm.trans
        ((congrArg (fun k => i ≫ k ≫ q) lift).trans (cut i p j q hi hj g))
    · intro y
      obtain ⟨t,ht⟩ := step.surjective (F.map p ≫ y ≫ F.map j)
      change F.map t = _ at ht
      refine ⟨i ≫ t ≫ q, ?_⟩
      simp only [F.map_comp, ht]
      exact cut (F.map i) (F.map p) (F.map j) (F.map q)
        (by rw [← F.map_comp, hi, F.map_id]) (by rw [← F.map_comp, hj, F.map_id]) y
  · intro h k
    exact h _ _ 0 k (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp)
