import OMAStatements.S_mo_491711_c2
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_491711_c2

namespace DiscretePush

variable {X Y Z : Type}

private def sections (f : Y → X) (G : Y → Type) :
    (∀ x, Push f G x) ≃ (∀ y, G y) where
  toFun s y := s (f y) y rfl
  invFun s _ y _ := s y
  left_inv s := by
    funext x y h
    cases h
    rfl
  right_inv _ := rfl

private def iterate (f : Y → X) (g : Z → Y) (H : Z → Type) (x : X) :
    Push f (Push g H) x ≃ Push (f ∘ g) H x where
  toFun u z h := u (g z) h z rfl
  invFun v _ h z e := v z ((congrArg f e).trans h)
  left_inv u := by
    funext y h z e
    cases e
    rfl
  right_inv _ := rfl

private theorem globalSections (F : X → Type) (G : Y → Type) (h : Below F G) :
    Nonempty ((∀ x, F x) ≃ (∀ y, G y)) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(Equiv.piCongrRight fun x => Classical.choice (hf x)).trans (sections f G)⟩

end DiscretePush

open DiscretePush

theorem OMA.solution : type_of% @OMA.S_mo_491711_c2.main := by
  refine ⟨?_, ?_, fun _ _ => globalSections, ?_⟩
  · intro X F
    refine ⟨id, fun x => ⟨{
      toFun := fun u y h => (show x = y from h.symm) ▸ u
      invFun := fun s => s x rfl
      left_inv := fun _ => rfl
      right_inv := ?_ }⟩⟩
    intro s
    funext y h
    change y = x at h
    cases h
    rfl
  · rintro X Y Z F G H ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f ∘ g, fun x => ?_⟩
    let e : Push f G x ≃ Push f (Push g H) x :=
      Equiv.piCongrRight fun y =>
        Equiv.piCongrRight fun _ : f y = x => Classical.choice (hg y)
    exact ⟨((Classical.choice (hf x)).trans e).trans (iterate f g H x)⟩
  · intro X Y x A G
    constructor
    · intro h
      let e : A ≃ (∀ z, Sky x A z) := {
        toFun := fun a _ _ => a
        invFun := fun s => s x rfl
        left_inv := fun _ => rfl
        right_inv := by
          intro s
          funext z hz
          cases hz
          rfl }
      obtain ⟨u⟩ := globalSections _ _ h
      exact ⟨e.trans u⟩
    · rintro ⟨u⟩
      refine ⟨fun _ => x, fun z => ⟨{
        toFun := fun s y h => u (s h) y
        invFun := fun t h => u.symm (fun y => t y h)
        left_inv := ?_
        right_inv := ?_ }⟩⟩
      · intro s
        funext h
        exact u.symm_apply_apply (s h)
      · intro t
        funext y h
        exact congrFun (u.apply_symm_apply (fun a => t a h)) y
