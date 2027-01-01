import OMAStatements.S_mo_488289_c2
import Mathlib

namespace LeastBranchAux

open OMA.S_mo_488289_c2

variable {T : ℕ → Type} (parent : ∀ n, T (n + 1) → T n) (code : ∀ n, T n → ℕ)

private lemma ex (hP : Pruned parent) (n : ℕ) (x : T n) :
    ∃ m, ∃ y : T (n + 1), parent n y = x ∧ code (n + 1) y = m := by
  obtain ⟨y, hy⟩ := hP n x
  exact ⟨_, y, hy, rfl⟩

open Classical in
/-- The child of `x` with the least code. -/
private noncomputable def step (hP : Pruned parent) (n : ℕ) (x : T n) : T (n + 1) :=
  Classical.choose (Nat.find_spec (ex parent code hP n x))

open Classical in
private lemma step_parent (hP : Pruned parent) (n : ℕ) (x : T n) :
    parent n (step parent code hP n x) = x :=
  (Classical.choose_spec (Nat.find_spec (ex parent code hP n x))).1

open Classical in
private lemma step_min (hP : Pruned parent) (n : ℕ) (x : T n) (y : T (n + 1))
    (hy : parent n y = x) : code (n + 1) (step parent code hP n x) ≤ code (n + 1) y := by
  have h1 := (Classical.choose_spec (Nat.find_spec (ex parent code hP n x))).2
  unfold step
  rw [h1]
  exact Nat.find_min' _ ⟨y, hy, rfl⟩

/-- The branch that always moves to the least-coded child. -/
private noncomputable def br (hP : Pruned parent) (root : T 0) : ∀ n, T n
  | 0 => root
  | n + 1 => step parent code hP n (br hP root n)

end LeastBranchAux

open LeastBranchAux in
theorem OMA.solution : type_of% @OMA.S_mo_488289_c2.main := by
  intro T parent code hinj hP root
  refine ⟨br parent code hP root, ⟨rfl, fun n => ⟨step_parent parent code hP n _,
    fun y hy => step_min parent code hP n _ y hy⟩⟩, ?_⟩
  rintro c ⟨hc0, hc⟩
  have key : ∀ n, c n = br parent code hP root n := by
    intro n
    induction n with
    | zero => exact hc0
    | succ n ih =>
      have h1 := (hc n).1
      have h2 := (hc n).2 (br parent code hP root (n + 1))
        (by rw [ih]; exact step_parent parent code hP n _)
      have h3 := step_min parent code hP n (br parent code hP root n) (c (n + 1)) (by rw [h1, ih])
      exact hinj (n + 1) (le_antisymm h2 h3)
  funext n
  exact key n
