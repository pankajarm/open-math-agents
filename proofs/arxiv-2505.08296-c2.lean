import OMAStatements.S_arxiv_2505_08296_c2
import Mathlib.Init

open OMA.S_arxiv_2505_08296_c2

namespace TwoStrand

private lemma swap (n : Nat) (i j : Int) : lg n i j = lg n j i := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp [lg, unitCoeff, and_comm]
    | 2 =>
      have symm (a b : Int) : unitCoeff a b = unitCoeff b a := by
        simp [unitCoeff, and_comm]
      rw [lg, lg, symm (i-1) j, symm i (j-1), symm i j, symm (i-1) (j-1)]
      omega
    | n+3 =>
      have h := ih (n+2) (by omega)
      have k := ih (n+1) (by omega)
      have l := ih n (by omega)
      rw [lg]
      conv => rhs; rw [lg]
      rw [h (i-1) j, h i (j-1), h i j,
        k (i-1) j, k i (j-1), k (i-1) (j-1), l (i-1) (j-1)]
      omega

private lemma top (n : Nat) (i j : Int) (hd : (n : Int) ≤ i-j+1) :
    lg n i j = if 0 < n ∧ i+1 = (n : Int) ∧ j = 0 then 1 else 0 := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    match n with
    | 0 => simp [lg]
    | 1 => rw [lg]; unfold unitCoeff; split <;> split <;> omega
    | 2 =>
      have hz (x y : Int) (h : 0 < x-y) : unitCoeff x y = 0 := by
        unfold unitCoeff
        exact if_neg (by omega)
      rw [lg, hz i (j-1) (by omega), hz i j (by omega), hz (i-1) (j-1) (by omega)]
      unfold unitCoeff
      split <;> split <;> omega
    | n+3 =>
      have h := ih (n+2) (by omega)
      have hz (m : Nat) (hm : m < n + 3) (x y : Int) (hh : (m : Int) < x-y+1) :
          lg m x y = 0 := by
        rw [ih m hm x y (by omega)]
        exact if_neg (by omega)
      rw [lg, h (i-1) j (by omega), hz (n+2) (by omega) i (j-1) (by omega),
        hz (n+2) (by omega) i j (by omega), hz (n+1) (by omega) (i-1) j (by omega),
        hz (n+1) (by omega) i (j-1) (by omega), hz (n+1) (by omega) (i-1) (j-1) (by omega),
        hz n (by omega) (i-1) (j-1) (by omega)]
      split <;> split <;> omega

private lemma extremes (g : Nat) (i j : Int)
    (h : 2*(g : Int) ≤ i-j ∨ 2*(g : Int) ≤ j-i) :
    lg (2*g+1) i j =
      if (i = 2*(g : Int) ∧ j = 0) ∨ (i = 0 ∧ j = 2*(g : Int)) then 1 else 0 := by
  rcases h with h | h
  · rw [top _ _ _ (by omega)]
    split <;> split <;> omega
  · rw [swap, top _ _ _ (by omega)]
    split <;> split <;> omega

end TwoStrand

open TwoStrand

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08296_c2.main := by
  intro g
  refine ⟨?_, extremes g⟩
  refine ⟨2*(g : Int), 0, 0, 2*(g : Int), ?_, ?_, by omega, ?_⟩
  · rw [extremes _ _ _ (by omega), if_pos (by omega)]
    decide
  · rw [extremes _ _ _ (by omega), if_pos (by omega)]
    decide
  · intro i j hn
    by_cases h : 2*(g : Int) ≤ i-j ∨ 2*(g : Int) ≤ j-i
    · rw [extremes _ _ _ h] at hn
      split at hn <;> omega
    · omega
