import OMAStatements.S_oeis_a064386_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a064386_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a064386_c2.main := by
  have stride : ∀ n, 3 ≤ n → a (n+6) - 6*a (n+3) + 8*a n = 3 := by
    intro n hn
    have e3 : (n+3-1)/3 = (n-1)/3+1 := by omega
    have e6 : (n+6-1)/3 = (n-1)/3+2 := by omega
    have m3 : (n+3-1)%3 = (n-1)%3 := by omega
    have m6 : (n+6-1)%3 = (n-1)%3 := by omega
    unfold a
    simp only [if_neg (show ¬n+6 ≤ 2 by omega), if_neg (show ¬n+3 ≤ 2 by omega),
      if_neg (show ¬n ≤ 2 by omega), e3, e6, m3, m6]
    split
    · ring
    · split <;> ring
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  have h := stride n hn
  have h' := stride (n+1) (by omega)
  rw [show n+1+6 = n+7 by omega, show n+1+3 = n+4 by omega] at h'
  unfold residual
  omega
