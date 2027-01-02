import OMAStatements.S_arxiv_2003_10984_c2
import Mathlib.CategoryTheory.Equivalence

open OMA.S_arxiv_2003_10984_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10984_c2.main := by
  intro A D I cA cD F G P η ε hg hf hd ha hm
  let tr (d : D) (a : A) : (d ⟶ F.obj a) ≃ (G.obj d ⟶ a) :=
    { toFun := fun f => G.map f ≫ ε.app a
      invFun := fun g => η.app d ≫ F.map g
      left_inv := by
        intro f
        change η.app d ≫ F.map (G.map f ≫ ε.app a) = f
        have h : f ≫ η.app (F.obj a) = η.app d ≫ F.map (G.map f) := η.naturality f
        rw [F.map_comp, ← Category.assoc, ← h, Category.assoc, hf, Category.comp_id]
      right_inv := by
        intro g
        change G.map (η.app d ≫ F.map g) ≫ ε.app a = g
        have h : G.map (F.map g) ≫ ε.app a = ε.app (G.obj d) ≫ g := ε.naturality g
        rw [G.map_comp, Category.assoc, h, ← Category.assoc, hg]
        exact Category.id_comp g }
  have hu : ∀ d, IsIso (η.app d) := by
    intro d
    apply hd
    intro i
    have h : (fun f : P i ⟶ d => f ≫ η.app d) =
        (tr (P i) (G.obj d)).symm ∘ (fun f : P i ⟶ d => G.map f) := by
      funext f
      exact η.naturality f
    have h' := (tr (P i) (G.obj d)).symm.bijective.comp (hm i d)
    exact (congrArg Function.Bijective h).mpr h'
  have he : ∀ a, IsIso (ε.app a) := by
    intro a
    apply ha
    intro i
    apply (Function.Bijective.of_comp_iff _ (hm i (F.obj a))).mp
    exact (tr (P i) a).bijective
  have : IsIso η := NatIso.isIso_of_isIso_app η
  have : IsIso ε := NatIso.isIso_of_isIso_app ε
  let e := CategoryTheory.Equivalence.mk G F (asIso η) (asIso ε)
  exact e.isEquivalence_inverse
