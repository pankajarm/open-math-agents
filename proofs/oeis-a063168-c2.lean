import OMAStatements.S_oeis_a063168_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a063168_c2

private theorem dataAtLevel :
    volume 100 = 180 ∧ cusps 100 = 18 ∧ e2 100 = 0 ∧ e3 100 = 0 := by
  decide +kernel

private theorem reduce (d : Nat → Nat) (hd : law 100 d) (n : Nat) (hn : 1 ≤ n) :
    12*d n + 6*18 = (2*n-1)*180 + (if n = 1 then 12 else 0) := by
  obtain ⟨hv,hc,h₂,h₃⟩ := dataAtLevel
  have h := hd h₂ h₃ n hn
  rw [hv,hc] at h
  exact h

private theorem value (d : Nat → Nat) (hd : law 100 d) (n : Nat) (hn : 2 ≤ n) :
    d n + 24 = 30*n := by
  have h := reduce d hd n (by omega)
  rw [if_neg (by omega)] at h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a063168_c2.main := by
  refine ⟨dataAtLevel, ?_⟩
  intro d hd
  have diff : ∀ n : Nat, 2 < n → d n = d (n-1) + 30 := by
    intro n hn
    have h := value d hd n (by omega)
    have hp := value d hd (n-1) (by omega)
    omega
  have second : ∀ n : Nat, 3 < n → d n + d (n-2) = 2*d (n-1) := by
    intro n hn
    have h := diff n (by omega)
    have hp := diff (n-1) (by omega)
    rw [Nat.sub_sub, show (1 : Nat)+1=2 by rfl] at hp
    omega
  refine ⟨diff, second, ?_⟩
  intro n
  by_cases hn : 3 < n
  · simpa [coeff, numerator, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 0 by omega, show n-1 ≠ 0 by omega,
      show n-2 ≠ 0 by omega] using second n hn
  · have h := reduce d hd 1 (by decide)
    simp at h
    have h₁ : d 1 = 7 := by omega
    have h₂ : d 2 = 36 := by have := value d hd 2 (by decide); omega
    have h₃ : d 3 = 66 := by have := value d hd 3 (by decide); omega
    have hn' : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases hn' with rfl | rfl | rfl | rfl <;>
      simp [coeff, numerator, h₁, h₂, h₃]
