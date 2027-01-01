import OMAStatements.S_oeis_a177260_c2
import Mathlib.Init

open OMA.S_oeis_a177260_c2

private theorem inserted (n x : Nat) (f : Nat → Nat) (hx : x < n)
    (hf : deranged n f) : deranged (n+1) (splice n x f) := by
  have fx := hf.1 x hx
  constructor
  · intro i hi
    have fi := hf.1 i
    unfold splice
    grind
  · intro i j hi hj he
    have fi := hf.1 i
    have fj := hf.1 j
    have hinj := hf.2
    unfold splice at he
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a177260_c2.main := by
  intro n x f hn hx hf ha
  refine ⟨inserted n x f hx hf, ?_⟩
  constructor
  · rintro h ⟨hl,h₀,h₁,h₂⟩
    apply h (n-3) (by omega)
    rw [show n-3+1 = n-2 by omega, show n-3+2 = n-1 by omega,
        show n-3+3 = n by omega]
    unfold splice
    grind
  · intro ok i hi bad
    obtain ⟨a,b,c,d⟩ := bad
    have old (y : Nat) (hy : y < n) (hb : splice n x f y < n) :
        splice n x f y = f y := by
      unfold splice at hb ⊢
      grind
    rw [old i (by omega) (by omega)] at a
    rw [old (i+1) (by omega) (by omega)] at b
    by_cases h : i+3 < n
    · rw [old (i+2) (by omega) (by omega)] at c
      rw [old (i+3) h (by omega)] at d
      exact ha i h ⟨a,b,c,d⟩
    · have := hf.1 (i+2) (by omega)
      unfold splice at c d
      grind
