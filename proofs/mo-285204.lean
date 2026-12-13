import OMAStatements.S_mo_285204
import Mathlib
-- Credit: @pankajarm

namespace OMA.X285204

open OMA.S_mo_285204

lemma hopf_ext {X : Type} (H1 H2 : CommHopfType X) (hm : H1.m = H2.m) (he : H1.e = H2.e)
    (hd : H1.Δ = H2.Δ) (hs : H1.S = H2.S) : H1 = H2 := by
  have hε : H1.ε = H2.ε := funext fun _ => Subsingleton.elim _ _
  cases H1; cases H2
  simp only at hm he hd hs hε
  subst hm he hd hs hε
  rfl

lemma delta_eq {X : Type} (H : CommHopfType X) (x : X) : H.Δ x = (x, x) :=
  Prod.ext (H.counit_left x) (H.counit_right x)

lemma S_mul {X : Type} (H : CommHopfType X) (x : X) : H.m (H.S x) x = H.e := by
  have := H.antipode_left x
  rwa [delta_eq] at this

def toCommGroup {X : Type} (H : CommHopfType X) : CommGroup X where
  mul := H.m
  one := H.e
  inv := H.S
  mul_assoc := H.mul_assoc
  one_mul := H.one_mul
  mul_one := H.mul_one
  inv_mul_cancel := S_mul H
  mul_comm := H.mul_comm

def ofCommGroup (X : Type) [CommGroup X] : CommHopfType X where
  m := (· * ·)
  e := 1
  Δ := fun x => (x, x)
  ε := fun _ => PUnit.unit
  S := fun x => x⁻¹
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  counit_left := fun _ => rfl
  counit_right := fun _ => rfl
  antipode_left := inv_mul_cancel
  antipode_right := mul_inv_cancel

theorem sol : type_of% @OMA.S_mo_285204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    refine ⟨(fun x => (x, x), fun _ => PUnit.unit), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rintro ⟨d, e⟩ ⟨h1, h2⟩
    refine Prod.ext (funext fun x => Prod.ext (h1 x) (h2 x)) (funext fun _ => Subsingleton.elim _ _)
  · intro X H
    exact ⟨delta_eq H, toCommGroup H, fun _ _ => rfl, rfl, fun _ => rfl⟩
  · intro X _
    refine ⟨ofCommGroup X, ⟨fun _ _ => rfl, rfl⟩, ?_⟩
    rintro H ⟨hm, he⟩
    apply hopf_ext
    · funext x y; exact hm x y
    · exact he
    · funext x; exact delta_eq H x
    · funext x
      have h := S_mul H x
      rw [hm, he] at h
      exact eq_inv_of_mul_eq_one_left h

end OMA.X285204

theorem OMA.solution : type_of% @OMA.S_mo_285204.main := OMA.X285204.sol
