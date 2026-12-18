import OMAStatements.S_mo_501508
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_501508

theorem OMA.x244w3_lift (a b : ℤ) (k : ℕ) (hk : 1 ≤ k) (h : (5 : ℤ) ^ k ∣ a - b) :
    (5 : ℤ) ^ (k + 1) ∣ a ^ 5 - b ^ 5 := by
  have h5 : (5 : ℤ) ∣ a - b := (dvd_pow_self 5 (by omega)).trans h
  have e : a ^ 5 - b ^ 5 = (a - b) * (5 * (b ^ 4 + 2 * b ^ 3 * (a - b) + 2 * b ^ 2 * (a - b) ^ 2
      + b * (a - b) ^ 3) + (a - b) ^ 4) := by ring
  rw [e, pow_succ]
  exact mul_dvd_mul h (dvd_add (dvd_mul_right _ _) (dvd_pow h5 (by norm_num)))

theorem OMA.x244w3_iter (c d : ℤ) (h : (5 : ℤ) ∣ c - d) :
    ∀ n : ℕ, (5 : ℤ) ^ (n + 1) ∣ c ^ (5 ^ n) - d ^ (5 ^ n) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := OMA.x244w3_lift _ _ (n + 1) (by omega) ih
    simpa only [← pow_mul, ← pow_succ] using this

theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ h
    simp only [plus] at h
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    simp [hx, hy, hz]
  · refine ⟨(3, 4, 5), by simp, ?_⟩
    simp only [minus]; norm_num
  · refine ⟨fun n => 2 ^ (5 ^ n), by norm_num, ?_⟩
    intro n
    refine ⟨?_, ?_⟩
    · have := OMA.x244w3_iter (2 ^ 5) 2 (by norm_num) n
      rw [← pow_mul, ← pow_succ'] at this
      exact this
    · intro A _ h5 a p
      have hdiv : (5 : ℤ) ^ (n + 1) ∣ (2 ^ (5 ^ n)) ^ 2 + 1 := by
        have := OMA.x244w3_iter 4 (-1) (by norm_num) n
        have hodd : Odd (5 ^ n) := Odd.pow (by decide)
        have e : ((2 : ℤ) ^ (5 ^ n)) ^ 2 + 1 = 4 ^ (5 ^ n) - (-1) ^ (5 ^ n) := by
          rw [hodd.neg_one_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
        rw [e]; exact this
      obtain ⟨c, hc⟩ := hdiv
      have ha : a ^ 2 + 1 = 0 := by
        have := congrArg (fun t : ℤ => (t : A)) hc
        simp only [Int.cast_add, Int.cast_pow, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at this
        rw [h5, zero_mul] at this
        simpa [a] using this
      obtain ⟨x, y, z⟩ := p
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [scaleZ]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show -a * (a * z) = z
        linear_combination (-z) * ha
      · simp only [scaleZ]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show a * (-a * z) = z
        linear_combination (-z) * ha
      · simp only [scaleZ, plus, minus]
        linear_combination (-z ^ 2) * ha
      · simp only [scaleZ, plus, minus]
        linear_combination (z ^ 2) * ha
