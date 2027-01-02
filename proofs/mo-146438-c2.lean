import OMAStatements.S_mo_146438_c2
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Embedding.Basic

open OMA.S_mo_146438_c2

variable {I K R : Type}

private theorem action (x : Placement I K R) (g h : Equiv.Perm I) :
    move (move x g) h = move x (g * h) := rfl

private theorem same (x : Placement I K R) (g : Equiv.Perm I) :
    Set.range (move (move x g)) = Set.range (move x) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨g*h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨g⁻¹*h, by rw [action, mul_inv_cancel_left]⟩

private noncomputable def base (x : Placement I K R) : Placement I K R :=
  Classical.choose (show (Set.range (move x)).Nonempty from ⟨move x 1,1,rfl⟩)

private theorem inBase (x : Placement I K R) : ∃ g, move (base x) g = x := by
  have h : base x ∈ Set.range (move x) :=
    Classical.choose_spec (show (Set.range (move x)).Nonempty from ⟨move x 1,1,rfl⟩)
  obtain ⟨u,hu⟩ := h
  refine ⟨u⁻¹, ?_⟩
  rw [← hu, action, mul_inv_cancel]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_146438_c2.main := by
  intro I K R hK
  obtain ⟨k⟩ := hK
  have free : ∀ x : Placement I K R, Function.Injective (move x) := by
    intro x g h e
    apply Equiv.ext
    intro i
    have b : x (g i,k) = x (h i,k) := congrArg (fun f : Placement I K R => f (i,k)) e
    exact congrArg Prod.fst (x.injective b)
  let s := fun x : Placement I K R => Classical.choose (inBase x)
  have hs (x) : move (base x) (s x) = x := Classical.choose_spec (inBase x)
  have eqv (x) (g) : s (move x g) = s x * g := by
    have b : base (move x g) = base x := by
      unfold base
      congr 1
      exact same x g
    apply free (base (move x g))
    rw [hs, b, ← action, hs]
  refine ⟨free,s,eqv,?_⟩
  intro D x p t
  refine ⟨rfl,rfl,?_,?_,fun C f => rfl⟩
  · funext d
    simp [slide]
  · intro g
    funext d
    simp [slide, eqv, ite_mul]
