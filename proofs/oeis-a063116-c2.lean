import OMAStatements.S_oeis_a063116_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

open OMA.S_oeis_a063116_c2

private theorem dataAtLevel :
    volume 48 = 96 ∧ cusps 48 = 12 ∧ e2 48 = 0 ∧ e3 48 = 0 := by
  decide +kernel

private theorem reduce (d : Nat → Nat) (hd : law 48 d) (n : Nat) (hn : 1 ≤ n) :
    12*d n + 6*12 = (2*n-1)*96 + (if n = 1 then 12 else 0) := by
  obtain ⟨hv,hc,h₂,h₃⟩ := dataAtLevel
  have h := hd h₂ h₃ n hn
  rw [hv,hc] at h
  exact h

private theorem oddTri (i : Nat) :
    tri (4*i+1) = 8*i^2 + 6*i + 1 ∧ tri (4*i+2) = 8*i^2 + 10*i + 3 := by
  unfold tri
  rw [show (4*i+1)*(4*i+1+1) = 2*(8*i^2+6*i+1) by ring,
      show (4*i+2)*(4*i+2+1) = 2*(8*i^2+10*i+3) by ring]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a063116_c2.main := by
  refine ⟨dataAtLevel, ?_⟩
  intro d hd
  constructor
  · have hh := reduce d hd 1 (by decide)
    simp at hh
    omega
  · intro i
    have hh := reduce d hd (i+2) (by omega)
    rw [if_neg (by omega)] at hh
    rw [(oddTri i).1, (oddTri i).2, (oddTri (i+1)).2]
    rw [show (i+1)^2 = i^2+2*i+1 by ring]
    omega
