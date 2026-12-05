import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1

/-- Multiply corresponding inequalities for the factors indexed by `0 ≤ i < k`.
Both descending factorials carry the same factor `k!`, which cancels. -/
private theorem choose_product_bound (x y a b k : ℕ)
    (factors : ∀ i < k, x * (a - i) ≤ y * (b - i)) :
    x ^ k * a.choose k ≤ y ^ k * b.choose k := by
  have bounds : ∀ j ≤ k, x ^ j * a.descFactorial j ≤ y ^ j * b.descFactorial j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have next := factors j (by omega)
      calc
        x ^ (j + 1) * a.descFactorial (j + 1)
            = (x ^ j * a.descFactorial j) * (x * (a - j)) := by
                rw [pow_succ, Nat.descFactorial_succ]
                ac_rfl
        _ ≤ (y ^ j * b.descFactorial j) * (y * (b - j)) := Nat.mul_le_mul prev next
        _ = y ^ (j + 1) * b.descFactorial (j + 1) := by
              rw [pow_succ, Nat.descFactorial_succ]
              ac_rfl
  apply (Nat.mul_le_mul_left_iff (Nat.factorial_pos k)).mp
  simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_left_comm] using bounds k le_rfl

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1.H2 := by
  intro k a b hka hab
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le hab
  constructor
  · apply choose_product_bound
    intro i hi
    have hs : a + gap - i = a - i + gap := by omega
    rw [hs]
    nlinarith only [Nat.mul_le_mul_right gap (Nat.sub_le a i)]
  · apply choose_product_bound
    intro i hi
    have hs : a + gap - i = a - i + gap := by omega
    have ht : a + gap + 1 - k = (a + 1 - k) + gap := by omega
    rw [hs, ht]
    nlinarith only [Nat.mul_le_mul_right gap (show a + 1 - k ≤ a - i by omega)]
