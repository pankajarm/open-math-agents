import OMAStatements.S_oeis_a063140_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a063140_c2

private theorem dataAtLevel :
    volume 72 = 144 ∧ cusps 72 = 16 ∧ e2 72 = 0 ∧ e3 72 = 0 := by
  decide +kernel

private theorem reduce (d : Nat → Nat) (hd : law 72 d) (n : Nat) (hn : 1 ≤ n) :
    12*d n + 6*16 = (2*n-1)*144 + (if n = 1 then 12 else 0) := by
  obtain ⟨hv,hc,h₂,h₃⟩ := dataAtLevel
  have h := hd h₂ h₃ n hn
  rw [hv,hc] at h
  exact h

private theorem tailTerm (d : Nat → Nat) (hd : law 72 d) (n : Nat) (hn : 2 ≤ n) :
    d n + 20 = 24*n := by
  have h := reduce d hd n (by omega)
  rw [if_neg (by omega)] at h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a063140_c2.main := by
  refine ⟨dataAtLevel, ?_⟩
  intro d hd
  constructor
  · funext n
    rcases n with _ | n
    · rfl
    · cases n with
      | zero =>
        have h := reduce d hd 1 (by decide)
        have hh : d 1 = 5 := by simp at h; omega
        simp [dimSeries, mulX, scalar, expX, hh]
      | succ n =>
        have h := tailTerm d hd (n+1+1) (by omega)
        simp [dimSeries, mulX, scalar, expX]
        omega
  · intro n hn
    have h₁ := tailTerm d hd n (by omega)
    have h₂ := tailTerm d hd (n-1) (by omega)
    have h₃ := tailTerm d hd (n-2) (by omega)
    omega
