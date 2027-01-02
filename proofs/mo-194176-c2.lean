import OMAStatements.S_mo_194176_c2
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Ring

open OMA.S_mo_194176_c2

namespace UnitaryPlane

private lemma vanishing {E : Type} [Field E] [CharZero E] (σ : E ≃+* E) (x : E × E)
    (hx : plane σ x x = 0) (hs : plane σ (shear E x) (shear E x) = 0) :
    x.2 = 0 := by
  have h : 2 * (σ x.2 * x.2) = 0 := by
    calc
      _ = plane σ (shear E x) (shear E x) - plane σ x x := by
        change _ = σ (x.1 + x.2) * x.2 + σ x.2 * (x.1 + x.2) -
          (σ x.1 * x.2 + σ x.2 * x.1)
        rw [map_add]
        ring
      _ = 0 := by rw [hs, hx, sub_zero]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero) with hz | hz
  · exact σ.injective (hz.trans (map_zero σ).symm)
  · exact hz

end UnitaryPlane

theorem OMA.solution : type_of% @OMA.S_mo_194176_c2.main := by
  constructor
  · intro E V _ _ _ B g h
    constructor
    · rintro ⟨u, v, hu, hv, he⟩
      exact ⟨v, hv, fun x y => by rw [he x, he y, hu]⟩
    · rintro ⟨v, hv, he⟩
      let t := v.trans g
      refine ⟨t.symm.trans h, v, ?_, hv, ?_⟩
      · intro x y
        change B (h (t.symm x)) (h (t.symm y)) = _
        rw [he]
        change B (t (t.symm x)) (t (t.symm y)) = _
        rw [t.apply_symm_apply, t.apply_symm_apply]
      · intro x
        change h x = h (t.symm (t x))
        rw [t.symm_apply_apply]
  · intro E _ _ σ d a b hd
    rintro ⟨u, v, hu, hv, he⟩
    have vanish (x : E × E) (hx : plane σ x x = 0) (hD : plane σ (d x) (d x) = 0) :
        (v x).2 = 0 := by
      apply UnitaryPlane.vanishing σ (v x) ((hv x x).trans hx)
      rw [he, hu] at hD
      exact hD
    have h₁ := vanish (1,0) (by simp [plane]) (by rw [hd]; simp [plane])
    have h₂ := vanish (0,1) (by simp [plane]) (by rw [hd]; simp [plane])
    have h := hv (1,0) (0,1)
    simp [plane, h₁, h₂] at h
