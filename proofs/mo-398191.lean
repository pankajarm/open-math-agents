import OMAStatements.S_mo_398191
import Mathlib

-- Credit: @pankajarm


theorem x216a_dvd (P t : ℕ) (hP : 8 ≤ P) (ht : 1 ≤ t) (hodd : Odd (P * t - 1))
    (hpow : ∃ j, 2 * P = 2 ^ j) : ¬ (P * t - 1) ∣ 2 * (P * (t + 2)) := by
  intro h
  obtain ⟨j, hj⟩ := hpow
  have h2 : 2 * (P * (t + 2)) = 2 ^ j * (t + 2) := by rw [← hj]; ring
  rw [h2] at h
  have hc : Nat.Coprime (P * t - 1) (2 ^ j) := by
    apply Nat.Coprime.pow_right
    have := Nat.odd_iff.mp hodd
    exact Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.2 (by omega))
  have h3 := hc.dvd_of_dvd_mul_left h
  have h4 := Nat.le_of_dvd (by omega) h3
  have : 8 * t ≤ P * t := Nat.mul_le_mul_right t hP
  omega

theorem OMA.solution : type_of% @OMA.S_mo_398191.main := by
  refine ⟨⟨by norm_num, fun k => ⟨by omega, by omega⟩⟩, ⟨by norm_num, fun k => ⟨by omega, by omega⟩⟩, ?_, ?_⟩
  · intro n a b _ _ _
    constructor
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, by rw [← hk]; ring⟩
      · exact ⟨2 * k, by rw [← hk]; ring⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, Or.inl (by rw [hc]; ring)⟩
  · intro n m hn hm
    intro a b
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    have hP : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have ht : 1 ≤ t := by omega
    have hPt : 8 ≤ 2 ^ m * t := by nlinarith
    have ha : a = 2 ^ m * t - 1 := by simp [a]
    have hb : b = 2 ^ m * (t + 2) := rfl
    have hodd : Odd (2 ^ m * t - 1) := by
      have : Even (2 ^ m * t) := by
        apply Even.mul_right
        exact (Nat.even_pow.2 ⟨even_two, by omega⟩)
      obtain ⟨r, hr⟩ := this
      exact ⟨r - 1, by omega⟩
    have hnd := x216a_dvd (2 ^ m) t hP ht hodd ⟨m + 1, by ring⟩
    rw [ha, hb]
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]
      have e : (t + 2) * (2 ^ m * t - 1) + (t + 2) = (t + 2) * (2 ^ m * t) := by
        rw [← Nat.mul_succ]; congr 1; omega
      nlinarith
    · intro k
      constructor
      · intro hk; exact hnd ⟨k, by rw [← hk]; ring⟩
      · intro hk; exact hnd ⟨2 * k, by rw [← hk]; ring⟩
