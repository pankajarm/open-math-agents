import OMAStatements.S_mo_355655
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_355655 in
theorem OMA.avoid_aux (K : Type) (hK : ∀ seq : Nat → Nat → K, ∃ a : K, ∀ i j, a ≠ seq i j) :
    ∀ (n : Nat) (V : Nat → Coeff K n → Prop),
      (∀ i, thin n (V i)) → (∀ i, ∃ x, ¬V i x) → ∃ x, ∀ i, ¬V i x := by
  intro n
  induction n with
  | zero =>
    intro V _ hV
    refine ⟨(), fun i => ?_⟩
    obtain ⟨x, hx⟩ := hV i
    cases x
    exact hx
  | succ n ih =>
    intro V hthin hV
    choose y hy using hV
    let W : Nat → Coeff K n → Prop := fun i x => V i ((y i).1, x)
    obtain ⟨x', hx'⟩ := ih W (fun i => (hthin i).1 (y i).1) (fun i => ⟨(y i).2, hy i⟩)
    have hr : ∀ i, ∃ roots : Nat → K, ∀ t : K, V i (t, x') → ∃ j, t = roots j :=
      fun i => (hthin i).2 x' ⟨(y i).1, hx' i⟩
    choose roots hroots using hr
    obtain ⟨a, ha⟩ := hK roots
    refine ⟨(a, x'), fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := hroots i a hi
    exact ha i j hj

theorem OMA.solution : type_of% @OMA.S_mo_355655.main := by
  intro K hK
  refine ⟨OMA.avoid_aux K hK, fun n S => ⟨S.1, rfl, ?_⟩⟩
  obtain ⟨b, hb⟩ := hK (fun _ _ => S.1)
  exact ⟨(b, S.2), hb 0 0⟩
