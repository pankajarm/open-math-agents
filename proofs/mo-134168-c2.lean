import OMAStatements.S_mo_134168_c2
import Mathlib.Init

private theorem firstTerms (u k : Nat) :
    u ^ (k + 1) + (k + 1) * u ^ k ≤ (u + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (u ^ (k + 1) + (k + 1) * u ^ k) * (u + 1) := by
        simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        omega
      _ ≤ _ := by
        rw [Nat.pow_succ (u + 1) (k + 1)]
        exact Nat.mul_le_mul_right _ ih

private theorem exponentBound {u v n r : Nat} (hu : 0 < u) (huv : u < v)
    (hn : 0 < n) (h : v ^ n ≤ u ^ n + r * u ^ n) : n ≤ r * u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h₁ := Nat.le_trans (firstTerms u k) (Nat.le_trans (Nat.pow_le_pow_left huv (k+1)) h)
  have h₂ := Nat.le_of_add_le_add_left h₁
  rw [Nat.pow_succ, Nat.mul_comm (u ^ k), ← Nat.mul_assoc] at h₂
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos_iff.mpr (Or.inl hu))

theorem OMA.solution : type_of% @OMA.S_mo_134168_c2.main := by
  intro a b c d n ha hb hc _ hn
  constructor
  · intro hac hbc heq
    have hcd : c < d := by
      apply Nat.lt_of_not_ge
      intro hdc
      have h := Nat.pow_le_pow_left hdc n
      have hpos : 0 < a ^ n := Nat.pow_pos_iff.mpr (Or.inl ha)
      omega
    apply exponentBound hc hcd (by omega)
    have h₁ := Nat.pow_le_pow_left hac n
    have h₂ := Nat.pow_le_pow_left hbc n
    omega
  · intro hab hbd heq
    have h := Nat.pow_le_pow_left hab n
    have h₂ : d ^ n ≤ b ^ n + 1 * b ^ n := by omega
    simpa using exponentBound hb hbd (by omega) h₂
