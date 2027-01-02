import OMAStatements.S_mo_488278_c2
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Group

open OMA.S_mo_488278_c2

theorem OMA.solution : type_of% @OMA.S_mo_488278_c2.main := by
  intro X Γ G _ _ o
  constructor
  · intro ρ
    refine ⟨⟨fun _ _ g => ρ g, fun _ => map_one ρ,
      fun _ _ _ g h => (map_mul ρ g h).symm⟩, ?_⟩
    rfl
  intro T U
  have get (u : X → G) (hu : gauge T U u) (g : Γ) :
      hol o U g = u o * hol o T g * (u o)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact hu o o g
  have ext (c : G) : (∃! u, gauge T U u ∧ u o = c) ↔
      ∀ g, hol o U g = c * hol o T g * c⁻¹ := by
    constructor
    · rintro ⟨u,⟨hu,rfl⟩,_⟩
      exact get u hu
    intro h
    let u := fun x => U.go o x 1 * c * (T.go o x 1)⁻¹
    refine ⟨u,⟨?_,by simp [u, U.unit, T.unit]⟩,?_⟩
    · intro x y g
      have e : U.go o o g * c = c * T.go o o g :=
        eq_mul_inv_iff_mul_eq.mp (h g)
      apply mul_right_cancel (b := T.go o x 1)
      calc
        _ = U.go x y g * U.go o x 1 * c := by dsimp [u]; group
        _ = U.go o y g * c := by rw [U.comp, mul_one]
        _ = U.go o y 1 * (U.go o o g * c) := by rw [← mul_assoc, U.comp, one_mul]
        _ = U.go o y 1 * c * T.go o o g := by rw [e, mul_assoc]
        _ = u y * T.go o y g := by
          rw [show T.go o y g = T.go o y 1 * T.go o o g by rw [T.comp, one_mul]]
          dsimp [u]
          group
        _ = u y * T.go x y g * T.go o x 1 := by rw [mul_assoc (u y) (T.go x y g), T.comp, mul_one]
    · rintro v ⟨hv,hc⟩
      funext x
      apply eq_mul_inv_iff_mul_eq.mpr
      rw [← hc]
      exact (hv o x 1).symm
  refine ⟨ext,?_,?_⟩
  · constructor
    · rintro ⟨u,hu⟩
      exact ⟨u o,get u hu⟩
    · rintro ⟨c,hc⟩
      obtain ⟨u,⟨hu,_⟩,_⟩ := (ext c).mpr hc
      exact ⟨u,hu⟩
  · constructor
    · rintro ⟨u,hu,hc⟩
      apply MonoidHom.ext
      intro g
      simpa [hc] using get u hu g
    · intro h
      exact ((ext 1).mpr (fun g => by simp [h])).exists
