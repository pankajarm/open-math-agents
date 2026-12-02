import OMAStatements.S_mo_173664
import Mathlib

universe v₂ u₂

namespace OMA.W255E
open CategoryTheory CategoryTheory.Limits

variable {C : Type u₂} [Category.{v₂} C] [Abelian C] {X : C}

lemma factors_of_epi {T T' : C} (π : T' ⟶ T) [Epi π] (x : T ⟶ X) (S : Subobject X)
    (h : S.Factors (π ≫ x)) : S.Factors x := by
  have hz : x ≫ cokernel.π S.arrow = 0 := by
    rw [← cancel_epi π, comp_zero, ← Category.assoc, ← Subobject.factorThru_arrow _ _ h,
      Category.assoc, cokernel.condition, comp_zero]
  rw [← Abelian.monoLift_comp S.arrow x hz]
  exact Subobject.factors_comp_arrow _

lemma modular (A B D : Subobject X) (hBD : B ≤ D) : (A ⊔ B) ⊓ D ≤ (A ⊓ D) ⊔ B := by
  let f : (A : C) ⊞ (B : C) ⟶ X := biprod.desc A.arrow B.arrow
  let U := imageSubobject f
  have hAU : A ≤ U := by
    apply Subobject.le_of_factors
    have : A.arrow = (biprod.inl ≫ factorThruImageSubobject f) ≫ U.arrow := by
      rw [Category.assoc, imageSubobject_arrow_comp]; simp [f]
    rw [this]; exact Subobject.factors_comp_arrow _
  have hBU : B ≤ U := by
    apply Subobject.le_of_factors
    have : B.arrow = (biprod.inr ≫ factorThruImageSubobject f) ≫ U.arrow := by
      rw [Category.assoc, imageSubobject_arrow_comp]; simp [f]
    rw [this]; exact Subobject.factors_comp_arrow _
  have hSU : (A ⊔ B) ⊓ D ≤ U := inf_le_left.trans (sup_le hAU hBU)
  set S := (A ⊔ B) ⊓ D with hS
  apply Subobject.le_of_factors
  have hfac : U.Factors S.arrow := Subobject.factors_of_le _ hSU (Subobject.factors_self S)
  let g := U.factorThru S.arrow hfac
  obtain ⟨P, π, hπ, y, hy⟩ := surjective_up_to_refinements_of_epi
    (factorThruImageSubobject f) g
  apply factors_of_epi π
  let a : P ⟶ X := (y ≫ biprod.fst) ≫ A.arrow
  let b : P ⟶ X := (y ≫ biprod.snd) ≫ B.arrow
  have hab : π ≫ S.arrow = a + b := by
    have e1 : π ≫ S.arrow = y ≫ f := by
      rw [← Subobject.factorThru_arrow U S.arrow hfac, ← Category.assoc, hy, Category.assoc,
        imageSubobject_arrow_comp]
    rw [e1]
    have hd : biprod.desc A.arrow B.arrow =
        (biprod.fst ≫ A.arrow + biprod.snd ≫ B.arrow : (A : C) ⊞ (B : C) ⟶ X) := by
      ext <;> simp
    simp only [a, b, f, hd, Preadditive.comp_add, Category.assoc]
  have hDS : D.Factors (π ≫ S.arrow) :=
    Subobject.factors_of_factors_right π
      (Subobject.factors_of_le _ inf_le_right (Subobject.factors_self S))
  have hb : D.Factors b := Subobject.factors_of_le _ hBD (Subobject.factors_comp_arrow _)
  rw [hab] at hDS ⊢
  have ha : D.Factors a := Subobject.factors_left_of_factors_add a b hDS hb
  refine Subobject.factors_add a b ?_ ?_
  · apply Subobject.sup_factors_of_factors_left
    rw [Subobject.inf_factors]
    exact ⟨Subobject.factors_comp_arrow _, ha⟩
  · apply Subobject.sup_factors_of_factors_right
    exact Subobject.factors_comp_arrow _

end OMA.W255E

theorem OMA.solution : type_of% @OMA.S_mo_173664.main := by
  intro C _ _ X M' M N' N _ hN
  have hB : M ⊓ N' ≤ N := inf_le_right.trans hN
  apply le_antisymm (OMA.W255E.modular M' (M ⊓ N') N hB)
  exact sup_le (inf_le_inf_right _ le_sup_left) (le_inf le_sup_right hB)
