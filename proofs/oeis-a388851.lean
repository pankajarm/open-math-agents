import OMAStatements.S_oeis_a388851
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a388851.main := by
  constructor
  · intro a n ha hlt
    set k := OMA.S_oeis_a388851.kernelFactor a with hk
    have hmem : k ∈ {m | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2} := by
      apply Nat.sInf_mem
      exact ⟨a.factorial, Nat.factorial_pos a, a.factorial, by ring⟩
    obtain ⟨-, z, hz⟩ := hmem
    set c := k * n ^ 2 with hc
    refine ⟨a, c - 1, z * n * (c - 1).factorial, ha, by omega, by omega, ?_⟩
    have hc1 : c = (c - 1) + 1 := by omega
    have hcf : c.factorial = c * (c - 1).factorial := by
      conv_lhs => rw [hc1]
      rw [Nat.factorial_succ, ← hc1]
    rw [hcf]
    calc a.factorial * (c - 1).factorial * (c * (c - 1).factorial)
        = (a.factorial * k) * n ^ 2 * ((c - 1).factorial) ^ 2 := by rw [hc]; ring
      _ = (z * n * (c - 1).factorial) ^ 2 := by rw [hz]; ring
  · intro a u v x y ha hf hxy hlt
    set c := v * y ^ 2 + 1 with hc
    refine ⟨a, c - 2, u * v * x * y * (c - 2).factorial, ha, by omega, by omega, ?_⟩
    have e1 : c = (c - 2) + 1 + 1 := by omega
    have hcf : c.factorial = c * (c - 1) * (c - 2).factorial := by
      conv_lhs => rw [e1]
      rw [Nat.factorial_succ, Nat.factorial_succ]
      have : c - 2 + 1 = c - 1 := by omega
      have h2 : c - 1 + 1 = c := by omega
      rw [this, h2]; ring
    have hc1 : c - 1 = v * y ^ 2 := by omega
    rw [hcf, hc1, hf]
    have : c = u * x ^ 2 := hxy.symm
    rw [this]; ring
