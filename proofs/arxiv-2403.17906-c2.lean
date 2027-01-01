import OMAStatements.S_arxiv_2403_17906_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2403_17906_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_17906_c2.main := by
  intro G _ n _ Z V δ _ hc
  have step (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < n) :
      level Z V (k+1) j + δ ≤ level Z V k j ∧
      level Z V k j + δ ≤ level Z V (k+1) (j+1) := by
    obtain ⟨a, b⟩ := hc k j hj hjk hk
    rw [map_sub] at a b
    unfold level
    constructor <;> linarith
  dsimp only
  constructor
  · intro k i hi hk
    obtain ⟨a,b⟩ := step k (k-i) (by omega) (by omega) hk
    have e₁ : k+1-(i+1) = k-i := by omega
    have e₂ : k+1-i = k-i+1 := by omega
    simp only [minor, e₁, e₂]
    constructor <;> linarith
  · intro k j d hj hjk hkd
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have h₁ := (step (k+d) j hj (by omega) (by omega)).1
      have h₂ := (step (k+d) (j+d) (by omega) (by omega) (by omega)).2
      rw [Nat.cast_succ, Nat.add_succ k d, Nat.add_succ j d]
      constructor <;> linarith
