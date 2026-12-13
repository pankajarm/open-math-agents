import OMAStatements.S_mo_181718
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_181718

open OMA.S_mo_181718

theorem unitEq {R : Type} [CommRing R] (I : Ideal R) (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (x : R) (hx : x ∈ I) : (1 + x) * (1 - x) = 1 := by
  have := hI x hx x hx
  linear_combination -this

def toU {R : Type} [CommRing R] (I : Ideal R) (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (x : I) : onePlusSubgroup R I :=
  ⟨⟨1 + x.1, 1 - x.1, unitEq I hI x.1 x.2, by rw [mul_comm]; exact unitEq I hI x.1 x.2⟩,
    show (1 + x.1) - 1 ∈ I by simp⟩

def equiv {R : Type} [CommRing R] (I : Ideal R) (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) :
    Multiplicative I ≃* onePlusSubgroup R I where
  toFun x := toU I hI (Multiplicative.toAdd x)
  invFun u := Multiplicative.ofAdd ⟨((u.1 : Rˣ) : R) - 1, u.2⟩
  left_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp [toU]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    simp [toU]
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    have := hI _ (Multiplicative.toAdd x).2 _ (Multiplicative.toAdd y).2
    simp only [toU, toAdd_mul, Subgroup.coe_mul, Units.val_mul, Submodule.coe_add]
    linear_combination -this

end OMA.X217w1_181718

theorem OMA.solution : type_of% @OMA.S_mo_181718.main := by
  intro R _ I hI
  exact ⟨OMA.X217w1_181718.unitEq I hI, OMA.X217w1_181718.equiv I hI, fun x => rfl⟩
