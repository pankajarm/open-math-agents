import OMAStatements.S_mo_304958_c2
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_304958_c2

private theorem join_section {S X : Type} (hs : ∀ a b : S, a = b) (z : T S (T S X)) :
    unitT (joinT z) = z := by
  funext a
  apply Prod.ext
  · exact hs _ _
  · change joinT z = (z a).2
    funext b
    change (z b).2 (z b).1 = (z a).2 b
    rw [hs (z b).1 b,hs b a]

theorem OMA.solution : type_of% @OMA.S_mo_304958_c2.main := by
  intro S
  constructor
  · let e (X : Type) : T S X ≃ ((S → S) × (S → X)) :=
      { toFun := fun v => (fun s => (v s).1, fun s => (v s).2)
        invFun := fun p s => (p.1 s,p.2 s)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨e,fun _ _ _ _ => rfl⟩
  constructor
  · rintro ⟨hu,_⟩
    obtain ⟨s,⟨_,he⟩,_⟩ := hu S Unit (fun _ => ()) () (fun t => (t,t)) rfl
    exact ⟨s,fun t => (congrArg Prod.snd (congrFun he t)).symm⟩
  · rintro ⟨s,hs⟩
    have eqs : ∀ a b : S, a = b := fun a b => (hs a).trans (hs b).symm
    constructor
    · intro X Y f y v h
      refine ⟨(v s).2,⟨?_,?_⟩,?_⟩
      · exact congrArg Prod.snd (congrFun h s)
      · funext t
        apply Prod.ext
        · exact eqs _ _
        · change (v s).2 = (v t).2
          rw [hs t]
      · intro x hx
        exact congrArg Prod.snd (congrFun hx.2 s)
    · intro X Y f w v h
      refine ⟨unitT v,⟨?_,rfl⟩,?_⟩
      · change unitT (act f v) = w
        rw [h,join_section eqs]
      · intro z hz
        rw [← hz.2,join_section eqs]
