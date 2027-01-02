import OMAStatements.S_mo_446075_c2
import Mathlib

namespace GpdAvg446075

open CategoryTheory OMA.S_mo_446075_c2

/-- Post-composition with an arrow of a groupoid is a bijection of hom sets. -/
def postEquiv {C : Type} [Groupoid C] {x y z : C} (b : y ⟶ z) : (x ⟶ y) ≃ (x ⟶ z) where
  toFun a := a ≫ b
  invFun c := c ≫ Groupoid.inv b
  left_inv a := by simp
  right_inv c := by simp

lemma numInto_eq {C : Type} [Groupoid C] [Fintype C] [∀ x y : C, Fintype (x ⟶ y)] {y z : C} (b : y ⟶ z) :
    numInto y = numInto z := by
  unfold numInto
  exact Finset.sum_congr rfl fun x _ => Fintype.card_congr (postEquiv b)

lemma numInto_pos {C : Type} [Groupoid C] [Fintype C] [∀ x y : C, Fintype (x ⟶ y)] (y : C) :
    0 < numInto y := by
  unfold numInto
  have : 0 < Fintype.card (y ⟶ y) := Fintype.card_pos_iff.mpr ⟨𝟙 y⟩
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun x => Fintype.card (x ⟶ y))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))

end GpdAvg446075

open CategoryTheory OMA.S_mo_446075_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_446075_c2.main := by
  intro C _ _ _ V _ _ act hid hcomp s
  have inv : ∀ (y z : C) (b : y ⟶ z), act y z b (avg act s y) = avg act s z := by
    intro y z b
    unfold avg
    rw [map_smul, map_sum, GpdAvg446075.numInto_eq b]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum]
    simp_rw [← hcomp]
    exact Fintype.sum_equiv (GpdAvg446075.postEquiv b) _ _ (fun a => rfl)
  have hN : ∀ y : C, (numInto y : ℝ) ≠ 0 := fun y => by
    have := GpdAvg446075.numInto_pos y
    positivity
  have const : ∀ (t : ∀ x, V x), (∀ (y z : C) (b : y ⟶ z), act y z b (t y) = t z) →
      avg act t = t := by
    intro t ht
    funext y
    unfold avg
    simp_rw [ht]
    simp only [Finset.sum_const, Finset.card_univ]
    rw [← Finset.sum_smul, ← numInto, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (hN y), one_smul]
  refine ⟨inv, fun y => by rw [const (avg act s) inv], ⟨const s, fun h => ?_⟩⟩
  intro y z b
  rw [← h]
  exact inv y z b
