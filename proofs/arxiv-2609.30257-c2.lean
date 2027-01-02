import OMAStatements.S_arxiv_2609_30257_c2
import Mathlib.Data.List.Basic

open OMA.S_arxiv_2609_30257_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30257_c2.main := by
  have respect : ∀ x y, deletion x y → x.filterMap id = y.filterMap id := by
    rintro x y ⟨l, r, rfl, rfl⟩
    simp
  let φ : James → List Nat := Quot.lift (fun x => x.filterMap id) respect
  have reduce (x : Word) : φ (cell x) = x.filterMap id := rfl
  have normal (x l : Word) : cell (l ++ x) = cell (l ++ (x.filterMap id).map some) := by
    induction x generalizing l with
    | nil => rfl
    | cons a t ih =>
      cases a with
      | none =>
        have e : cell (l ++ none :: t) = cell (l ++ t) :=
          Quot.sound (show deletion _ _ from ⟨l, t, rfl, rfl⟩)
        exact e.trans (by simpa using ih l)
      | some n =>
        simpa using ih (l ++ [some n])
  have inverse (z : James) : cell ((φ z).map some) = z := by
    refine Quot.inductionOn z ?_
    intro x
    change cell ((x.filterMap id).map some) = cell x
    simpa using (normal x []).symm
  have split (v : List Nat) : φ (cell (v.map some)) = v := by
    rw [reduce]
    induction v with
    | nil => rfl
    | cons n t _ => simp
  refine ⟨φ, ⟨rfl, fun _ => rfl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    simp [reduce]
  · intro x y h
    exact (inverse x).symm.trans ((congrArg (fun v => cell (v.map some)) h).trans (inverse y))
  · intro v
    exact ⟨cell (v.map some), split v⟩
  · rintro ψ ⟨unit, gen, mul⟩
    have single (v : List Nat) : ψ (cell (v.map some)) = v := by
      induction v with
      | nil => exact unit
      | cons n t ih =>
        change ψ (cell ([some n] ++ t.map some)) = n :: t
        rw [mul, gen, ih]
        rfl
    funext z
    exact (congrArg ψ (inverse z)).symm.trans (single (φ z))
