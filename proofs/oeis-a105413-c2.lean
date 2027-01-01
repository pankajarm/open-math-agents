import OMAStatements.S_oeis_a105413_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a105413_c2

private theorem possible (p : Nat) (hp : Nat.Prime p) (hl : 3 < p) :
    p%6 = 1 ∨ p%6 = 5 := by
  have h₂ : ¬2 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 2 hd
    omega
  have h₃ : ¬3 ∣ p := by
    intro hd
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  have h : p%6 < 6 := Nat.mod_lt _ (by decide)
  have hh : p%6 = 0 ∨ p%6 = 1 ∨ p%6 = 2 ∨ p%6 = 3 ∨ p%6 = 4 ∨ p%6 = 5 := by omega
  rcases hh with h|h|h|h|h|h <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a105413_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d e f g hl h
    obtain ⟨ha,hb,hc,hd,he,hf,hg,h₁,h₂,h₃,h₄,h₅,h₆,hu,hv⟩ := h
    have r₁ := possible a ha hl
    have rt := possible (a+2) hu (by omega)
    have ra : a%6 = 5 := by omega
    have rb := possible b hb (by omega)
    have rc := possible c hc (by omega)
    have lc : a+6 ≤ c := by omega
    have rd := possible d hd (by omega)
    have re := possible e he (by omega)
    have le : a+12 ≤ e := by omega
    have rf := possible f hf (by omega)
    have rg := possible g hg (by omega)
    have rs := possible (g-2) hv (by omega)
    omega
  · unfold block
    decide +kernel
  · have checked : ∀ p : Fin 32, 11 ≤ p.val → Nat.Prime p.val →
        p.val ∈ [11,13,17,19,23,29,31] := by decide +kernel
    exact fun p h hl => checked ⟨p,by omega⟩ h
