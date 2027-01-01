import OMAStatements.S_oeis_a189117_c2
import Mathlib.Init

private theorem commonPower (a b k n : Nat) (ha : 0 < a) (hn : 0 < n)
    (h : b^(k+2) = a^(k+2)+n) : 4*a^(k+2) < n^2 := by
  have hab : a+1 ≤ b := by
    by_cases hba : b ≤ a
    · have := Nat.pow_le_pow_left hba (k+2)
      omega
    · omega
  have hp : 1 ≤ a^k := Nat.one_le_pow k a ha
  have h₁ : a^(k+2) + 2*(a^k*a) + a^k ≤ b^(k+2) := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left hab (k+2))
    rw [Nat.pow_add, Nat.pow_add]
    have ht := Nat.mul_le_mul_right ((a+1)^2) (Nat.pow_le_pow_left (Nat.le_succ a) k)
    rw [show a^k*a^2 + 2*(a^k*a) + a^k = a^k*(a+1)^2 by grind]
    exact ht
  have h₂ : 2*(a^k*a) < n := by omega
  have h₃ : 4*a^(k+2) ≤ (2*(a^k*a))^2 := by
    have hmul := Nat.mul_le_mul_left (4*a^(k+2)) hp
    rw [Nat.mul_one] at hmul
    apply Nat.le_trans hmul
    apply Nat.le_of_eq
    rw [Nat.pow_add]
    grind
  exact Nat.lt_of_le_of_lt h₃ (Nat.pow_lt_pow_left h₂ (by decide))

theorem OMA.solution : type_of% @OMA.S_oeis_a189117_c2.main := by
  intro a b e f n ha _ _ _ hn h hg
  let g := Nat.gcd e f
  have he : g ∣ e := Nat.gcd_dvd_left _ _
  have hf : g ∣ f := Nat.gcd_dvd_right _ _
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := hf
  have eg : g = g-2+2 := by unfold g; omega
  have ea : a^e = (a^u)^(g-2+2) := by
    rw [← eg, ← Nat.pow_mul,Nat.mul_comm u g, ← hu]
  have eb : b^f = (b^v)^(g-2+2) := by
    rw [← eg, ← Nat.pow_mul,Nat.mul_comm v g, ← hv]
  rw [ea,eb] at h
  rw [ea]
  exact commonPower _ _ _ _ (Nat.one_le_pow u a ha) hn h
