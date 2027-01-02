import OMAStatements.S_mo_453509_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_453509_c2

private theorem diff (g f : J) : gradient (g-f) = gradient g - gradient f := rfl

private theorem pick (x : A) (g : J) :
    gradient (phase (x + gradient g)) = gradient (phase x) + gradient g := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i j k l
  · rfl
  · cases i <;> rfl
  · cases i <;> cases j <;> rfl
  cases i <;> cases j <;> cases k <;> rfl

private theorem splitJ (x : A) :
    encode (params x) = x - gradient (phase x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i j k l
  · exact (sub_self (x.1 i j k l)).symm
  · cases i with
    | zero => exact (sub_self (x.2.1 0 j k l)).symm
    | succ => rfl
  · cases i with
    | zero =>
      cases j with
      | zero => exact (sub_self (x.2.2.1 0 0 k l)).symm
      | succ => rfl
    | succ => rfl
  cases i <;> cases j <;> cases k
  · exact (sub_self (x.2.2.2 0 0 0 l)).symm
  all_goals rfl

private theorem noShift {M : Type} [AddCommGroup M] (x : M) : x - 0 = x := sub_zero x

private theorem undo {M : Type} [AddCommGroup M] (x y a b : M)
    (h : x - a = y - b) : x = y + (a-b) := by
  calc
    x = (x-a) + a := (sub_add_cancel x a).symm
    _ = y + (a-b) := by rw [h]; abel

private theorem cancelG {M : Type} [AddCommGroup M] (x y a : M) :
    x + a - (y + a) = x - y := by abel

theorem OMA.solution : type_of% @OMA.S_mo_453509_c2.main := by
  have split (x : A) : x = encode (params x) + gradient (phase x) := by
    rw [splitJ,sub_add_cancel]
  refine ⟨?_,split,?_,?_⟩
  · intro p
    have z : phase (encode p) = 0 := by
      funext i j k l
      cases i <;> cases j <;> cases k <;> cases l <;> rfl
    refine ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩,?_⟩
    rw [params,z,show gradient 0 = 0 by rfl]
    exact congrArg readOut (noShift (encode p))
  · intro x y
    constructor
    · intro h
      refine ⟨phase x - phase y,?_⟩
      rw [diff]
      have e := congrArg encode h
      rw [splitJ,splitJ] at e
      exact undo x y (gradient (phase x)) (gradient (phase y)) e
    rintro ⟨g,rfl⟩
    unfold params
    rw [pick]
    exact congrArg readOut (cancelG y (gradient (phase y)) (gradient g))
  intro g
  constructor
  · intro h i j k l hi
    cases i with
    | succ i => exact congrArg (fun x : A => x.1 i j k l) h
    | zero =>
      cases j with
      | succ j => exact congrArg (fun x : A => x.2.1 0 j k l) h
      | zero =>
        cases k with
        | succ k => exact congrArg (fun x : A => x.2.2.1 0 0 k l) h
        | zero =>
          cases l with
          | succ l => exact congrArg (fun x : A => x.2.2.2 0 0 0 l) h
          | zero => omega
  intro h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i j k l
  · exact h (i+1) j k l (by omega)
  · exact h i (j+1) k l (by omega)
  · exact h i j (k+1) l (by omega)
  exact h i j k (l+1) (by omega)
