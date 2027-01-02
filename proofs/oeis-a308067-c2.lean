import OMAStatements.S_oeis_a308067_c2
import Mathlib

-- Problem: OEIS A308067, the triangle count of the name, Barker's g.f. and recurrence, and
-- Bofill Janer's identities with A001840.
-- Statement: statements/oeis-a308067-c2.lean (declaration OMA.S_oeis_a308067_c2.main)
-- Credit: conjunct (i) and the lemmas a_eq, step3 are the merged parent proof by @ivillar
-- (PR #24354), copied verbatim below apart from the opened namespace and the final theorem.
-- Then (ii) is a bijection, (iii) a coefficient comparison using (i), (iv) an induction in steps of 12.


open OMA.S_oeis_a308067_c2 Finset

-- Group the triangles by their smallest side k. Shifting all sides up
-- by one flips parity and admits one new triangle for each formerly
-- degenerate triple of the right parity.
def triRow (p r k : ℕ) := ∑ u ∈ range ((r-k)/2+1-k),
  if r-(k+u)-k < k+u+k then (r-(k+u)-k+p)%2 else 0

def T (p r : ℕ) := ∑ j ∈ range (r/3), triRow p r (1+j)

lemma shift (p q r k : ℕ) (hp : p+q = 1) (hk : 0 < k) :
    triRow p (r+3) (k+1) = triRow q r k +
      (if r%4 = 2*p ∧ 4*k ≤ r then 1 else 0) := by
  have e : (if r%4 = 2*p ∧ 4*k ≤ r then 1 else 0) =
      ∑ u ∈ range ((r-k)/2+1-k), if r%4 = 2*p ∧ r = 4*k+2*u then 1 else 0 := by
    rw [sum_eq_single (r/2-2*k)]
    · split_ifs <;> omega
    · intro b _ h; split_ifs <;> omega
    · rw [mem_range]; intro h; split_ifs <;> omega
  unfold triRow
  rw [show (r+3-(k+1))/2+1-(k+1) = (r-k)/2+1-k by omega, e, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> omega

lemma step3 (p q r : ℕ) (hp : p+q = 1) :
    T p (r+3) = T q r + (if r%4 = 2*p then r/4+1 else 0) := by
  have one : triRow p (r+3) 1 = if r%4 = 2*p then 1 else 0 := by
    unfold triRow
    rw [sum_eq_single (r/2)]
    · split_ifs <;> omega
    · intro b hb h; rw [mem_range] at hb; split_ifs <;> omega
    · rw [mem_range]; omega
  have h (m : ℕ) : (∑ j ∈ range m, triRow p (r+3) (1+(j+1))) =
      (∑ j ∈ range m, triRow q r (1+j)) + if r%4 = 2*p then min m (r/4) else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih, ← add_assoc 1 m, shift p q r _ hp (by omega)]
      split_ifs <;> omega
  unfold T
  rw [show (r+3)/3 = r/3+1 by omega, sum_range_succ', h, Nat.add_zero, one]
  split_ifs <;> omega

lemma a_eq (n : ℕ) : a n = T 0 n := by
  have conv (k x : ℕ) (f : ℕ → ℕ) :
      ∑ i ∈ Icc k x, f i = ∑ j ∈ range (x+1-k), f (k+j) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  unfold a T
  rw [conv, Nat.add_sub_cancel]
  refine sum_congr rfl fun s _ => ?_
  unfold triRow
  rw [conv]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> omega

lemma mixed (r : ℕ) : a (r+10) + a r = a (r+6) + a (r+4) +
    (if r % 4 = 1 ∨ r % 4 = 2 then 1 else 0) := by
  simp only [a_eq]
  rw [step3 0 1 (r+7) rfl, step3 1 0 (r+4) rfl, step3 0 1 (r+3) rfl, step3 1 0 r rfl]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem parent_main : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 4) - a (n - 5) + 2 * a (n - 6) -
      2 * a (n - 7) + a (n - 8) - a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) +
      a (n - 13) := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+13 := ⟨n-13,by omega⟩
  have h := mixed m
  have h1 := mixed (m+1)
  have h2 := mixed (m+2)
  have h3 := mixed (m+3)
  norm_num [Nat.add_assoc, Nat.add_sub_assoc] at *
  split_ifs at * <;> omega

namespace A308067c2Proof

open OMA.S_oeis_a308067_c2 Finset PowerSeries

/-- (ii): the double sum counts the triangles, by the bijection `(k, i) ↦ (k, i, n - i - k)`. -/
theorem count (n : ℕ) : (triangles n).card = a n := by
  have h1 : a n = ∑ k ∈ Icc 1 (n / 3),
      ((Icc k ((n - k) / 2)).filter (fun i => n - i - k < i + k ∧ (n - i - k) % 2 = 1)).card := by
    unfold a
    refine sum_congr rfl fun k _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  rw [h1, ← card_sigma]
  symm
  refine card_nbij' (fun x => (x.1, x.2, n - x.2 - x.1)) (fun t => ⟨t.1, t.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc, coe_filter,
      Set.mem_ofPred_eq, triangles, mem_product, mem_Icc] at h ⊢
    rw [Nat.odd_iff]
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc, coe_filter,
      Set.mem_ofPred_eq, triangles, mem_product, mem_Icc] at h ⊢
    rw [Nat.odd_iff] at h
    omega
  · rintro ⟨k, i⟩ _
    rfl
  · rintro ⟨x, y, z⟩ h
    simp only [triangles, mem_coe, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega

theorem vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 0 ∧ a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 2 ∧
    a 8 = 1 ∧ a 9 = 1 ∧ a 10 = 0 ∧ a 11 = 3 ∧ a 12 = 2 ∧ a 13 = 2 := by
  decide


/-- (iii): Barker's generating function, by comparing coefficients with (i). -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 3 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) :
      ℚ⟦X⟧) = 1 - X ^ 1 + X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 - (X ^ 6 + X ^ 6) + (X ^ 7 + X ^ 7) -
        X ^ 8 + X ^ 9 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 by ring,
    show (X ^ 3 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) : ℚ⟦X⟧) =
      X ^ 3 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow]
  rcases lt_or_ge n 14 with h | h
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := vals
    interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  · have hr := congrArg (Int.cast : ℤ → ℚ) (parent_main n (by omega))
    push_cast at hr
    have hle : ∀ j, j ≤ 13 → j ≤ n := fun j hj => by omega
    simp only [hle _ (by norm_num : (1:ℕ) ≤ 13), hle _ (by norm_num : (2:ℕ) ≤ 13),
      hle _ (by norm_num : (3:ℕ) ≤ 13), hle _ (by norm_num : (4:ℕ) ≤ 13),
      hle _ (by norm_num : (5:ℕ) ≤ 13), hle _ (by norm_num : (6:ℕ) ≤ 13),
      hle _ (by norm_num : (7:ℕ) ≤ 13), hle _ (by norm_num : (8:ℕ) ≤ 13),
      hle _ (by norm_num : (9:ℕ) ≤ 13), hle _ (by norm_num : (10:ℕ) ≤ 13),
      hle _ (by norm_num : (11:ℕ) ≤ 13), hle _ (by norm_num : (12:ℕ) ≤ 13),
      hle _ (by norm_num : (13:ℕ) ≤ 13), if_true, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, if_false]
    linarith

/-- Two applications of the parent's `step3`. -/
theorem step6 (m : ℕ) : a (m + 6) = a m + (if (m + 3) % 4 = 0 then (m + 3) / 4 + 1 else 0) +
    (if m % 4 = 2 then m / 4 + 1 else 0) := by
  rw [a_eq, a_eq, show m + 6 = (m + 3) + 3 by ring, step3 0 1 (m + 3) rfl, step3 1 0 m rfl]
  split_ifs <;> omega

/-- `c k = k(k+1)/6`; below, A001840(k) = c(k+1). -/
def c (k : ℕ) : ℕ := k * (k + 1) / 6

theorem c_step (k : ℕ) : c (k + 3) = c k + (k + 2) := by
  unfold c
  rw [show (k + 3) * (k + 3 + 1) = k * (k + 1) + (k + 2) * 6 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]

theorem four (n : ℕ) : a (4 * n + 4) = c (n + 1) ∧ a (4 * n + 5) = c (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := vals
    match n, ih with
    | 0, _ => exact ⟨by rw [v4]; rfl, by rw [v5]; rfl⟩
    | 1, _ => exact ⟨by rw [v8]; rfl, by rw [v9]; rfl⟩
    | 2, _ => exact ⟨by rw [v12]; rfl, by rw [v13]; rfl⟩
    | k + 3, ih =>
      obtain ⟨i1, i2⟩ := ih k (by omega)
      rw [show k + 3 + 1 = (k + 1) + 3 by ring, c_step]
      constructor
      · rw [show 4 * (k + 3) + 4 = 4 * k + 10 + 6 by ring, step6, step6, i1]
        split_ifs <;> omega
      · rw [show 4 * (k + 3) + 5 = 4 * k + 11 + 6 by ring, step6,
          show 4 * k + 11 = 4 * k + 5 + 6 by ring, step6, i2]
        split_ifs <;> omega

/-- A001840(k) = (k+1)(k+2)/6, from its g.f. -/
theorem A001840_eq (k : ℕ) : A001840 k = (c (k + 1) : ℚ) := by
  have h : PowerSeries.mk (fun k => (c (k + 1) : ℚ)) =
      (X : ℚ⟦X⟧) * ((1 - X) ^ 2 * (1 - X ^ 3))⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    rw [show ((1 - X) ^ 2 * (1 - X ^ 3) : ℚ⟦X⟧) =
        1 - (X ^ 1 + X ^ 1) + X ^ 2 - X ^ 3 + (X ^ 4 + X ^ 4) - X ^ 5 by ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk,
      coeff_X]
    rcases lt_or_ge n 5 with h | h
    · interval_cases n <;> norm_num [c]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
      have e1 := c_step (j + 3)
      have e2 := c_step (j + 2)
      have e3 := c_step (j + 1)
      simp only [show 1 ≤ j + 5 by omega, show 2 ≤ j + 5 by omega, show 3 ≤ j + 5 by omega,
        show 4 ≤ j + 5 by omega, show 5 ≤ j + 5 by omega, if_true,
        show j + 5 ≠ 1 by omega, if_false, show j + 5 - 1 + 1 = j + 5 by omega,
        show j + 5 - 2 + 1 = j + 4 by omega, show j + 5 - 3 + 1 = j + 3 by omega,
        show j + 5 - 4 + 1 = j + 2 by omega, show j + 5 - 5 + 1 = j + 1 by omega,
        show j + 3 + 3 = j + 5 + 1 by omega, show j + 2 + 3 = j + 5 by omega,
        show j + 1 + 3 = j + 4 by omega] at *
      rw [e1, e2, e3]
      push_cast
      ring
  unfold A001840
  rw [← h, coeff_mk]

end A308067c2Proof

open A308067c2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a308067_c2.main := by
  refine ⟨parent_main, count, gf, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, h2⟩ := four k
    have h3 := step6 (4 * k + 4)
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, show 4 * k + 4 + 1 = 4 * k + 5 by ring,
      show 4 * k + 4 + 6 = 4 * k + 10 by ring, Nat.add_sub_cancel, A001840_eq] at *
    refine ⟨by rw [h1, h2], ?_, ?_⟩
    · rw [h3, h1, h2]; split_ifs <;> omega
    · rw [h3]; split_ifs <;> first | omega | (push_cast; rw [h1]; simp)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h2 := (four (k + 1)).2
    have h3 := step6 (4 * k + 3)
    rw [show 4 * (k + 2) - 5 = 4 * k + 3 by omega, show k + 2 - 1 = k + 1 by omega,
      A001840_eq]
    rw [show 4 * (k + 1) + 5 = 4 * k + 3 + 6 by ring, h3] at h2
    have : a (4 * k + 3) = c (k + 1 + 1) := by
      revert h2; split_ifs <;> omega
    rw [this]
