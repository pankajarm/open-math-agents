import OMAStatements.S_mo_456836
import Mathlib.Tactic.Ring

open OMA.S_mo_456836

private lemma dvd_of_emod_zero {a p : ℤ} (h : a % p = 0) : p ∣ a :=
  Int.dvd_of_emod_eq_zero h

private lemma emod_zero_of_dvd {a p : ℤ} (h : p ∣ a) : a % p = 0 :=
  Int.emod_eq_zero_of_dvd h

theorem OMA.solution : type_of% @OMA.S_mo_456836.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A k x y
    unfold det2 handleSlide12 linkingNum2
    constructor <;> ring
  · intro m eps x y heps
    unfold det2 blowUp1 linkingNum2
    refine ⟨by ring, ?_, by ring, ?_⟩
    · calc
        eps * (m * eps - 0 * 0) = (eps * eps) * m := by ring
        _ = 1 * m := by rw [heps]
        _ = m := by ring
    · calc
        eps * (x * (eps * y - 0 * 0) + 0 * (-0 * y + m * 0)) = (eps * eps) * (x * y) := by ring
        _ = 1 * (x * y) := by rw [heps]
        _ = x * y := by ring
  · intro p q1 q2 h
    rcases h with h | h | h | h
    · refine ⟨q2, Or.inl (emod_zero_of_dvd ?_)⟩
      rcases dvd_of_emod_zero h with ⟨t, ht⟩
      refine ⟨t * q2, ?_⟩
      calc
        q1 * q2 - q2 * q2 = (q1 - q2) * q2 := by ring
        _ = (p * t) * q2 := by rw [ht]
        _ = p * (t * q2) := by ring
    · refine ⟨q2, Or.inr (emod_zero_of_dvd ?_)⟩
      rcases dvd_of_emod_zero h with ⟨t, ht⟩
      refine ⟨t * q2, ?_⟩
      calc
        q1 * q2 + q2 * q2 = (q1 + q2) * q2 := by ring
        _ = (p * t) * q2 := by rw [ht]
        _ = p * (t * q2) := by ring
    · exact ⟨1, Or.inl (by simpa using h)⟩
    · exact ⟨1, Or.inr (by simpa using h)⟩
  · intro p q1 q2 q3 u
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨q1, Or.inl (by simp)⟩
    · rintro ⟨k, hk | hk⟩
      · exact ⟨k, Or.inl (by simpa [Int.mul_comm] using hk)⟩
      · exact ⟨k, Or.inr (by simpa [Int.mul_comm] using hk)⟩
    · intro hu h12 h23
      rcases dvd_of_emod_zero hu with ⟨tu, htu⟩
      rcases h12 with ⟨k1, h12 | h12⟩ <;> rcases h23 with ⟨k2, h23 | h23⟩
      · rcases dvd_of_emod_zero h12 with ⟨t1, ht1⟩
        rcases dvd_of_emod_zero h23 with ⟨t2, ht2⟩
        refine ⟨u * k1 * k2, Or.inl (emod_zero_of_dvd ?_)⟩
        refine ⟨tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) + t2 * (u * u * k1 * k1), ?_⟩
        calc
          q1 * q3 - u * k1 * k2 * (u * k1 * k2)
              = (q2 * u - 1) * (-q1 * q3 * (q2 * u + 1))
                + (q1 * q2 - k1 * k1) * (u * u * (q2 * q3))
                + (q2 * q3 - k2 * k2) * (u * u * k1 * k1) := by ring
          _ = p * tu * (-q1 * q3 * (q2 * u + 1))
                + p * t1 * (u * u * (q2 * q3))
                + p * t2 * (u * u * k1 * k1) := by rw [htu, ht1, ht2]
          _ = p * (tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) + t2 * (u * u * k1 * k1)) := by ring
      · rcases dvd_of_emod_zero h12 with ⟨t1, ht1⟩
        rcases dvd_of_emod_zero h23 with ⟨t2, ht2⟩
        refine ⟨u * k1 * k2, Or.inr (emod_zero_of_dvd ?_)⟩
        refine ⟨tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) + t2 * (u * u * k1 * k1), ?_⟩
        calc
          q1 * q3 + u * k1 * k2 * (u * k1 * k2)
              = (q2 * u - 1) * (-q1 * q3 * (q2 * u + 1))
                + (q1 * q2 - k1 * k1) * (u * u * (q2 * q3))
                + (q2 * q3 + k2 * k2) * (u * u * k1 * k1) := by ring
          _ = p * tu * (-q1 * q3 * (q2 * u + 1))
                + p * t1 * (u * u * (q2 * q3))
                + p * t2 * (u * u * k1 * k1) := by rw [htu, ht1, ht2]
          _ = p * (tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) + t2 * (u * u * k1 * k1)) := by ring
      · rcases dvd_of_emod_zero h12 with ⟨t1, ht1⟩
        rcases dvd_of_emod_zero h23 with ⟨t2, ht2⟩
        refine ⟨u * k1 * k2, Or.inr (emod_zero_of_dvd ?_)⟩
        refine ⟨tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) - t2 * (u * u * k1 * k1), ?_⟩
        calc
          q1 * q3 + u * k1 * k2 * (u * k1 * k2)
              = (q2 * u - 1) * (-q1 * q3 * (q2 * u + 1))
                + (q1 * q2 + k1 * k1) * (u * u * (q2 * q3))
                - (q2 * q3 - k2 * k2) * (u * u * k1 * k1) := by ring
          _ = p * tu * (-q1 * q3 * (q2 * u + 1))
                + p * t1 * (u * u * (q2 * q3))
                - p * t2 * (u * u * k1 * k1) := by rw [htu, ht1, ht2]
          _ = p * (tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) - t2 * (u * u * k1 * k1)) := by ring
      · rcases dvd_of_emod_zero h12 with ⟨t1, ht1⟩
        rcases dvd_of_emod_zero h23 with ⟨t2, ht2⟩
        refine ⟨u * k1 * k2, Or.inl (emod_zero_of_dvd ?_)⟩
        refine ⟨tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) - t2 * (u * u * k1 * k1), ?_⟩
        calc
          q1 * q3 - u * k1 * k2 * (u * k1 * k2)
              = (q2 * u - 1) * (-q1 * q3 * (q2 * u + 1))
                + (q1 * q2 + k1 * k1) * (u * u * (q2 * q3))
                - (q2 * q3 + k2 * k2) * (u * u * k1 * k1) := by ring
          _ = p * tu * (-q1 * q3 * (q2 * u + 1))
                + p * t1 * (u * u * (q2 * q3))
                - p * t2 * (u * u * k1 * k1) := by rw [htu, ht1, ht2]
          _ = p * (tu * (-q1 * q3 * (q2 * u + 1)) + t1 * (u * u * (q2 * q3)) - t2 * (u * u * k1 * k1)) := by ring
  · refine ⟨⟨3, Or.inl (by decide)⟩, by unfold lensHomeoEquiv; decide, by decide, ?_⟩
    intro x y
    unfold linkingNum2 chain2
    refine emod_zero_of_dvd ⟨x * y, ?_⟩
    ring
  · refine ⟨by decide, ?_⟩
    rintro ⟨k, hk | hk⟩
    · have hr : k = 5 * (k / 5) + k % 5 := by omega
      have h0 : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
      have h5 : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
      set r := k % 5
      set q := k / 5
      have hmod : (1 * 2 - k * k) % 5 = (2 - r * r) % 5 := by
        rw [hr]
        have : 1 * 2 - (5 * q + r) * (5 * q + r) = (2 - r * r) + 5 * (-5 * q * q - 2 * q * r) := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [hmod] at hk
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] at hk <;> simp at hk
    · have hr : k = 5 * (k / 5) + k % 5 := by omega
      have h0 : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
      have h5 : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
      set r := k % 5
      set q := k / 5
      have hmod : (1 * 2 + k * k) % 5 = (2 + r * r) % 5 := by
        rw [hr]
        have : 1 * 2 + (5 * q + r) * (5 * q + r) = (2 + r * r) + 5 * (5 * q * q + 2 * q * r) := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [hmod] at hk
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h] at hk <;> simp at hk
