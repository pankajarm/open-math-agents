import OMAStatements.S_mo_328561

namespace OMA.S_mo_328561.Sol1

open OMA.S_mo_328561

theorem factAdd (n m : ℕ) :
    ((n + m).factorial : ℚ) = n.factorial * ∏ j ∈ Finset.range m, ((n : ℚ) + j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast
    ring

theorem gauss (m k : ℕ) (hm : 0 < m) :
    (m : ℚ) ^ (m * k) * (∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) k) =
      (Nat.factorial (m * k) : ℚ) := by
  induction k with
  | zero => simp [pochQ]
  | succ k ih =>
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [pochQ]
    rw [Finset.prod_mul_distrib, show m * (k + 1) = m * k + m by ring, factAdd, ← ih, pow_add]
    have : (m : ℚ) ^ m = ∏ j ∈ Finset.range m, (m : ℚ) := by simp
    rw [this]
    have h2 : (∏ j ∈ Finset.range m, (m : ℚ)) * ∏ j ∈ Finset.range m, (((j : ℚ) + 1) / m + k)
        = ∏ j ∈ Finset.range m, (((m * k : ℕ) : ℚ) + j + 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      field_simp
      ring
    rw [← h2]
    ring

theorem p1 (k : ℕ) : pochQ 1 k = (k.factorial : ℚ) := by
  have := gauss 1 k one_pos
  simpa using this

theorem p2 (k : ℕ) : (4 : ℚ) ^ k * pochQ (1/2) k * pochQ 1 k = ((2 * k).factorial : ℚ) := by
  have := gauss 2 k two_pos
  rw [← this]
  simp [Finset.prod_range_succ, pow_mul]
  norm_num
  ring

theorem p3 (k : ℕ) : (27 : ℚ) ^ k * pochQ (1/3) k * pochQ (2/3) k * pochQ 1 k
    = ((3 * k).factorial : ℚ) := by
  have := gauss 3 k (by norm_num)
  rw [← this]
  simp [Finset.prod_range_succ, pow_mul]
  norm_num
  ring

theorem p4 (k : ℕ) : (256 : ℚ) ^ k * pochQ (1/4) k * pochQ (1/2) k * pochQ (3/4) k * pochQ 1 k
    = ((4 * k).factorial : ℚ) := by
  have := gauss 4 k (by norm_num)
  rw [← this]
  simp [Finset.prod_range_succ, pow_mul]
  norm_num
  ring

theorem p6 (k : ℕ) : (46656 : ℚ) ^ k * pochQ (1/6) k * pochQ (1/3) k * pochQ (1/2) k *
    pochQ (2/3) k * pochQ (5/6) k * pochQ 1 k = ((6 * k).factorial : ℚ) := by
  have := gauss 6 k (by norm_num)
  rw [← this]
  simp [Finset.prod_range_succ, pow_mul]
  norm_num
  ring

theorem pos (a : ℚ) (ha : 0 < a) (k : ℕ) : 0 < pochQ a k := by
  induction k with
  | zero => simp [pochQ]
  | succ k ih => simp only [pochQ]; positivity

end OMA.S_mo_328561.Sol1

theorem OMA.S_mo_328561.Sol1.pw (x y : ℚ) (a b k : ℕ) : (x ^ a * y ^ b) ^ k = (x ^ k) ^ a * (y ^ k) ^ b := by
  ring

open OMA.S_mo_328561.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_328561.main := by
  refine ⟨fun m k hm => gauss m k hm, ?_, ?_, ?_⟩
  · intro k
    unfold OMA.S_mo_328561.coeffA
    push_cast
    rw [← p6, ← p4, ← p2, ← p1]
    have e1 : (46656 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 6 * ((3:ℚ) ^ k) ^ 6 := by rw [← pw]; norm_num
    have e2 : (256 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 8 * ((3:ℚ) ^ k) ^ 0 := by rw [← pw]; norm_num
    have e3 : (4 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 2 * ((3:ℚ) ^ k) ^ 0 := by rw [← pw]; norm_num
    have e4 : (4 / 729 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 2 / ((3:ℚ) ^ k) ^ 6 := by
      have e5 : (729 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 0 * ((3:ℚ) ^ k) ^ 6 := by rw [← pw]; norm_num
      rw [div_pow, e3, e5]; ring
    rw [e1, e2, e3, e4, mul_comm 6 k, mul_comm 12 k, pow_mul, pow_mul]
    have := pos (1/3) (by norm_num) k
    have := pos (2/3) (by norm_num) k
    have := pos (1/4) (by norm_num) k
    have := pos (3/4) (by norm_num) k
    have := pos (1/6) (by norm_num) k
    have := pos (5/6) (by norm_num) k
    have := pos (1/2) (by norm_num) k
    have := pos 1 (by norm_num) k
    field_simp
  · intro k
    unfold OMA.S_mo_328561.coeffB
    push_cast
    rw [← p6, ← p3, ← p2, ← p1]
    have e1 : (46656 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 6 * ((3:ℚ) ^ k) ^ 6 := by rw [← pw]; norm_num
    have e2 : (27 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 0 * ((3:ℚ) ^ k) ^ 3 := by rw [← pw]; norm_num
    have e3 : (4 : ℚ) ^ k = ((2:ℚ) ^ k) ^ 2 * ((3:ℚ) ^ k) ^ 0 := by rw [← pw]; norm_num
    have e4 : (-1 / 4 : ℚ) ^ k = (-1) ^ k / ((2:ℚ) ^ k) ^ 2 := by
      rw [div_pow, e3]; ring
    rw [e1, e2, e3, e4, mul_comm 3 k, pow_mul]
    have := pos (1/3) (by norm_num) k
    have := pos (2/3) (by norm_num) k
    have := pos (1/6) (by norm_num) k
    have := pos (5/6) (by norm_num) k
    have := pos (1/2) (by norm_num) k
    have := pos 1 (by norm_num) k
    field_simp
  · simp [OMA.S_mo_328561.cycDeg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
