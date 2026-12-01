import OMAStatements.S_oeis_a380038
import Mathlib

theorem OMA.zero_entry_aux (s : ℕ) : ∀ n k : ℕ, n + k = s → 1 ≤ n →
    OMA.S_oeis_a380038.entry (fun _ => 0) n k = 0 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n k hs hn
    rw [OMA.S_oeis_a380038.entry]
    by_cases hk : k = 0
    · simp [hk]; omega
    · simp only [hk, if_false]
      by_cases hnk : n < k
      · simp [hnk]
      · simp only [hnk, if_false]
        have h2 : OMA.S_oeis_a380038.entry (fun _ => 0) (n - k + 1) (k - 1) = 0 :=
          ih _ (by omega) _ _ rfl (by omega)
        rw [h2]
        by_cases h0 : n - k = 0
        · rw [h0, OMA.S_oeis_a380038.entry]
          have hk1 : (0:ℕ) < k := Nat.pos_of_ne_zero hk
          simp [hk, hk1]
        · rw [ih _ (by omega) _ _ rfl (by omega)]; simp

theorem OMA.zero_entry (n k : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a380038.entry (fun _ => 0) n k = 0 :=
  OMA.zero_entry_aux _ n k rfl hn

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380038.main) := by
  rintro ⟨N, hN⟩
  have hle : N ≤ N * (3 * N + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith [Nat.le_mul_self N]
  have h := hN (N * (3 * N + 1) / 2 + 1) (by omega) (fun _ => 0)
  have hz : OMA.S_oeis_a380038.rowNorm (fun _ => 0) (N * (3 * N + 1) / 2 + 1) = 0 := by
    unfold OMA.S_oeis_a380038.rowNorm
    apply Finset.sum_eq_zero
    intro k _
    rw [OMA.zero_entry _ _ (by omega)]; rfl
  rw [hz] at h
  have hpos : OMA.S_oeis_a380038.entry OMA.S_oeis_a380038.pentagonalCoefficient
      (N * (3 * N + 1) / 2 + 1) 0 ≠ 0 := by
    rw [OMA.S_oeis_a380038.entry]
    simp only [if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    unfold OMA.S_oeis_a380038.pentagonalCoefficient
    have hex : ∃ m : ℤ, m * (3 * m + 1) / 2 = ((N * (3 * N + 1) / 2 : ℕ) : ℤ) :=
      ⟨N, by push_cast; omega⟩
    rw [dif_pos hex]
    exact pow_ne_zero _ (by norm_num)
  have : OMA.S_oeis_a380038.rowNorm OMA.S_oeis_a380038.pentagonalCoefficient
      (N * (3 * N + 1) / 2 + 1) = 0 := by omega
  unfold OMA.S_oeis_a380038.rowNorm at this
  have := (Finset.sum_eq_zero_iff.mp this) 0 (by simp)
  exact hpos (Int.natAbs_eq_zero.mp this)
