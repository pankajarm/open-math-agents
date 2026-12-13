import OMAStatements.S_mo_482270
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_482270

theorem actSome {X Y : Type} {x0 : X} (f : ActiveMap X (Option Y) x0 none)
    (x : {x : X // x ≠ x0}) : (f.toFun x.1).isSome := by
  rcases h : f.toFun x.1 with _ | y
  · exact absurd (f.active x.1 h) x.2
  · rfl

def fwd (X Y : Type) (x0 : X) (f : ActiveMap X (Option Y) x0 none) :
    {x : X // x ≠ x0} → Y :=
  fun x => Option.get (f.toFun x.1) (actSome f x)

open Classical in
noncomputable def bwd (X Y : Type) (x0 : X) (g : {x : X // x ≠ x0} → Y) :
    ActiveMap X (Option Y) x0 none where
  toFun := fun x => if h : x = x0 then none else some (g ⟨x, h⟩)
  map_pt := by simp
  active := fun x hx => by
    by_contra h
    simp [h] at hx

theorem ActiveMap.ext' {X Y : Type} {x0 : X} {y0 : Y} (f g : ActiveMap X Y x0 y0)
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem fwd_spec (X Y : Type) (x0 : X) (f : ActiveMap X (Option Y) x0 none)
    (x : {x : X // x ≠ x0}) : f.toFun x.1 = some (fwd X Y x0 f x) := by
  simp [fwd]

noncomputable def eqv (X Y : Type) (x0 : X) :
    ActiveMap X (Option Y) x0 none ≃ ({x : X // x ≠ x0} → Y) where
  toFun := fwd X Y x0
  invFun := bwd X Y x0
  left_inv := fun f => by
    apply ActiveMap.ext'
    funext x
    by_cases h : x = x0
    · subst h; simp [bwd, f.map_pt]
    · simp only [bwd, dif_neg h]
      exact (fwd_spec X Y x0 f ⟨x, h⟩).symm
  right_inv := fun g => by
    funext x
    have := fwd_spec X Y x0 (bwd X Y x0 g) x
    simp only [bwd, dif_neg x.2] at this
    exact (Option.some_injective _ this).symm

end OMA.S_mo_482270

open OMA.S_mo_482270 in
theorem OMA.solution : type_of% @OMA.S_mo_482270.main := by
  refine ⟨eqv, ?_, ?_, ?_⟩
  · intro X Y x0 f x
    exact fwd_spec X Y x0 f x
  · intro X Y Z x0 g f
    funext x
    apply Option.some_injective
    show some (fwd X Z x0 (compActive (optionMapActive g) f) x) = some (g (fwd X Y x0 f x))
    rw [← fwd_spec X Z x0 (compActive (optionMapActive g) f) x]
    show Option.map g (f.toFun x.1) = _
    rw [fwd_spec X Y x0 f x]
    rfl
  · intro X₁ X₂ Y x₁ x₂ h f
    funext x
    apply Option.some_injective
    show some (fwd X₁ Y x₁ (compActive f h) x) = some (fwd X₂ Y x₂ f (restrictActive h x))
    rw [← fwd_spec X₁ Y x₁ (compActive f h) x]
    show f.toFun (h.toFun x.1) = _
    exact fwd_spec X₂ Y x₂ f (restrictActive h x)
