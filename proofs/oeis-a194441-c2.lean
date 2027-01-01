import OMAStatements.S_oeis_a194441_c2
import Mathlib.Init

open OMA.S_oeis_a194441_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a194441_c2.main := by
  constructor
  · intro k h
    have hx : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hx with t|t|t|t|t|t <;> subst k <;> unfold laws <;> decide +kernel
  · intro f hf k hk
    have h1 : 1 ≤ k := by omega
    let p := 2^k
    have hp : 4 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have ha := hf (p-2) (p-1) (by omega)
    have hb := hf (p-1) p (by omega)
    have hc := hf p (p+1) (by omega)
    have hd := hf (p+1) (p+2) (by omega)
    have he := hf (p+2) (p+3) (by omega)
    simp only [laws, growth, added, hk, h1, true_implies, Nat.sub_sub,
      Nat.add_sub_cancel, show 1 + 1 = 2 by decide,
      show 2^k+3-1 = 2^k+2 by omega, show 2^k+2-1 = 2^k+1 by omega]
    omega
