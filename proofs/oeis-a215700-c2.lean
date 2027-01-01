import OMAStatements.S_oeis_a215700_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a215700_c2

private theorem forbid (b d r : Nat) (h : qualifies b)
    (hd : 2 ≤ d) (hd' : d ≤ 376037377) (hr : (1 + r^1024) % d = 0) :
    b % d ≠ r := by
  intro e
  have low : 376037377 < 1 + 2^1024 := by decide +kernel
  have hb := Nat.pow_le_pow_left (show 2 ≤ b from h.1) 1024
  have hk : (1 + b^1024) % d = 0 := by
    rw [Nat.add_mod, Nat.pow_mod b, e, ← Nat.add_mod, hr]
  apply (Nat.prime_def_lt'.mp h.2).2 d hd (by omega)
  exact Nat.dvd_of_mod_eq_zero hk

theorem OMA.solution : type_of% @OMA.S_oeis_a215700_c2.main := by
  have exclude (b : Nat) (h : qualifies b) :
      b % 2 = 0 ∧ b % 45592577 ≠ 2 ∧ b % 319489 ≠ 4 ∧
      b % 376037377 ≠ 6 ∧ b % 12289 ≠ 8 := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · have hodd := forbid b 2 1 h (by decide) (by decide) (by decide +kernel)
      omega
    · exact forbid b _ _ h (by decide) (by decide) (by decide +kernel)
    · exact forbid b _ _ h (by decide) (by decide) (by decide +kernel)
    · exact forbid b _ _ h (by decide) (by decide) (by decide +kernel)
    · exact forbid b _ _ h (by decide) (by decide) (by decide +kernel)
  refine ⟨exclude,?_⟩
  intro b h
  have h₀ := h.1
  obtain ⟨h1,h2,h3,h4,h5⟩ := exclude b h
  by_contra hn
  have hs : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact h2 (by decide)
  · exact h3 (by decide)
  · exact h4 (by decide)
  · exact h5 (by decide)
