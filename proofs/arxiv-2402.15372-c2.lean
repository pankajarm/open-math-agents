import OMAStatements.S_arxiv_2402_15372_c2
import Mathlib

namespace Lane5Kf0Sandpile

open OMA.S_arxiv_2402_15372_c2 MvPolynomial

/-- The exponent pairs of the CTI polynomial. -/
def statsC (n d : ℕ) : List (ℕ × ℕ) :=
  (sortedRec n d).map fun c => (level n d c, ctiW n d (n + d + 1) 1 (sinkTop c) - (n + d))

/-- The exponent pairs of the ITC polynomial. -/
def statsI (n d : ℕ) : List (ℕ × ℕ) :=
  (sortedRec n d).map fun c => (level n d c, itcW n d (n + d + 1) 1 (sinkTop c) - (n + d))

theorem perm_stats (n d : ℕ) (h : n + d ≤ 5) : (statsC n d).Perm (statsI n d) := by
  have hn : n ≤ 5 := by omega
  have hd : d ≤ 5 - n := by omega
  interval_cases n <;> interval_cases d <;> decide

theorem FCTI_eq (n d : ℕ) :
    FCTI n d = ((statsC n d).map fun e => (X 0 ^ e.1 * X 1 ^ e.2 : MvPolynomial (Fin 2) ℤ)).sum := by
  simp only [FCTI, statsC, List.map_map]
  rfl

theorem FITC_eq (n d : ℕ) :
    FITC n d = ((statsI n d).map fun e => (X 0 ^ e.1 * X 1 ^ e.2 : MvPolynomial (Fin 2) ℤ)).sum := by
  simp only [FITC, statsI, List.map_map]
  rfl

end Lane5Kf0Sandpile

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372_c2.main := by
  intro n d h
  rw [Lane5Kf0Sandpile.FCTI_eq, Lane5Kf0Sandpile.FITC_eq]
  exact ((Lane5Kf0Sandpile.perm_stats n d h).map _).sum_eq
