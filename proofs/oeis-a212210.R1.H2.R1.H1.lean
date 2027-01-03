import OMAReductions.R_oeis_a212210_R1_H2_R1

/-!
OEIS A212210 (N. J. A. Sloane), https://oeis.org/A212210.
Statement by @Cameron-Lyons, reductions by @ptc-prover-bot and @thread3d.

The parent reduction uses a residue bound for short intervals. For length
61 we can avoid a table of starting residues. Split after 59 terms and use
Mathlib's totient estimate with moduli 30 and 6 respectively.
-/

theorem OMA.solution : OMA.R_oeis_a212210_R1_H2_R1.H1 := by
  intro x y _ hy he
  subst y
  have h₁ := Nat.primeCounting_add_le (a := 30) (k := x) (by decide) (by omega) 59
  have h₂ := Nat.primeCounting_add_le (a := 6) (k := x + 59) (by decide) (by omega) 2
  have t₁ : Nat.totient 30 * (59 / 30 + 1) = 16 := by decide +kernel
  have t₂ : Nat.totient 6 * (2 / 6 + 1) = 2 := by decide +kernel
  have hπ : Nat.primeCounting 61 = 18 := by decide +kernel
  rw [t₁] at h₁
  rw [t₂] at h₂
  rw [hπ]
  exact h₂.trans (Nat.add_le_add_right h₁ 2)
