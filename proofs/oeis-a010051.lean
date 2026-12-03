import OMAStatements.S_oeis_a010051
import Mathlib

namespace OMA.W214

theorem H1 (m : ℕ) : ∃ A, OMA.S_oeis_a010051.H (m + 1) = (m + 1) * A + m.factorial := by
  unfold OMA.S_oeis_a010051.H
  rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ,
    Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨∑ k ∈ Finset.Icc 1 m, m.factorial / k, ?_⟩
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact Nat.mul_div_assoc _ (Nat.dvd_factorial hk.1 hk.2)

theorem H2 (m : ℕ) : ∃ B, OMA.S_oeis_a010051.H (m + 2) = (m + 1) * B + m.factorial := by
  unfold OMA.S_oeis_a010051.H
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  have e1 : (m + 2).factorial / (m + 1 + 1) = (m + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.mul_div_cancel_left _ (by omega), Nat.factorial_succ]
  have e2 : (m + 2).factorial / (m + 1) = (m + 2) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.mul_left_comm,
      Nat.mul_div_cancel_left _ (by omega)]
  rw [e1, e2]
  refine ⟨(∑ k ∈ Finset.Icc 1 m, (m + 2) * (m.factorial / k)) + m.factorial + m.factorial, ?_⟩
  have : ∑ k ∈ Finset.Icc 1 m, (m + 2).factorial / k =
      ∑ k ∈ Finset.Icc 1 m, (m + 1) * ((m + 2) * (m.factorial / k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc,
      Nat.mul_div_assoc _ (Nat.dvd_factorial hk.1 hk.2)]
    ring
  rw [this, ← Finset.mul_sum]
  ring

theorem key (m : ℕ) : (OMA.S_oeis_a010051.H (m + 1) * OMA.S_oeis_a010051.H (m + 1 + 1)) % (m + 1)
    = (m.factorial * m.factorial) % (m + 1) := by
  obtain ⟨A, hA⟩ := H1 m
  obtain ⟨B, hB⟩ := H2 m
  rw [hA, hB]
  have : ((m + 1) * A + m.factorial) * ((m + 1) * B + m.factorial) =
      m.factorial * m.factorial + (m + 1) * (A * ((m + 1) * B + m.factorial) + m.factorial * B) := by
    ring
  rw [this, Nat.add_mul_mod_self_left]

theorem wil (m : ℕ) : OMA.S_oeis_a010051.a (m + 1) = (m.factorial * m.factorial) % (m + 1) := by
  unfold OMA.S_oeis_a010051.a
  split_ifs with hp
  · have := Fact.mk hp
    have hw := @ZMod.wilsons_lemma (m + 1) _
    simp only [Nat.add_sub_cancel] at hw
    have h1 : ((m.factorial * m.factorial : ℕ) : ZMod (m + 1)) = 1 := by
      push_cast; rw [hw]; ring
    have := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at this
    exact this.symm
  · rcases Nat.lt_or_ge m 1 with h | h
    · interval_cases m; simp
    · obtain ⟨a, ha, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      obtain ⟨b, hab⟩ := ha
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · subst h0; simp at hab
        · exact h0
      have hblt : b ≤ m := by
        have : a * b ≥ 2 * b := Nat.mul_le_mul_right _ ha2
        omega
      have hd : a * b ∣ m.factorial * m.factorial :=
        Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
          (Nat.dvd_factorial hb1 hblt)
      rw [hab]
      exact (Nat.mod_eq_zero_of_dvd hd).symm

end OMA.W214

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [OMA.W214.key, OMA.W214.wil]

