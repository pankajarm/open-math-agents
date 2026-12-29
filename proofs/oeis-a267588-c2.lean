import OMAStatements.S_oeis_a267588_c2
import Mathlib

/-!
Proof outline. Rows 1 to 5 of Rule 169 are written out on the whole line (each is all ON except
for three or four listed cells), every row being derived from the one before by cutting the line
into zones in which the three cells involved are determined. From row 5 on, every cell at a
position i ≥ 0 is ON: a cell with ON neighbours on both sides stays ON, and the cell at 0 stays ON
whatever its left neighbour is, because Rule 169 sends both 011 and 111 to ON. So the middle
column is 1, 0, 1, 0, 0 and then 1 for ever, the sequence satisfies a(n+1) = 10 a(n) + 1 for
n ≥ 4, and the recurrence and the g.f. follow.
-/

namespace OMA.P_oeis_a267588_c2
open OMA.S_oeis_a267588_c2 PowerSeries

lemma step (n : ℕ) (i : ℤ) : row (n + 1) i = rule (row n (i - 1)) (row n i) (row n (i + 1)) := rfl

lemma bv (b : Bool) (p : Prop) (h : b = true ↔ p) : (p → b = true) ∧ (¬p → b = false) :=
  ⟨h.2, fun hp => by
    cases b
    · rfl
    · exact absurd (h.1 rfl) hp⟩

lemma zones (i : ℤ) : i ≤ -8 ∨ i = -7 ∨ i = -6 ∨ i = -5 ∨ i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ 8 ≤ i := by omega

lemma r0 (i : ℤ) : row 0 i = true ↔ i = 0 := by
  show decide (i = 0) = true ↔ i = 0
  exact decide_eq_true_iff

lemma r1 (i : ℤ) : row 1 i = true ↔ ¬(i = -1 ∨ i = 0 ∨ i = 1) := by
  rw [step]
  have hl := bv _ _ (r0 (i - 1))
  have hc := bv _ _ (r0 i)
  have hr := bv _ _ (r0 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r2 (i : ℤ) : row 2 i = true ↔ ¬(i = -2 ∨ i = -1 ∨ i = 1) := by
  rw [step]
  have hl := bv _ _ (r1 (i - 1))
  have hc := bv _ _ (r1 i)
  have hr := bv _ _ (r1 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r3 (i : ℤ) : row 3 i = true ↔ ¬(i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0) := by
  rw [step]
  have hl := bv _ _ (r2 (i - 1))
  have hc := bv _ _ (r2 i)
  have hr := bv _ _ (r2 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r4 (i : ℤ) : row 4 i = true ↔ ¬(i = -4 ∨ i = -3 ∨ i = 0) := by
  rw [step]
  have hl := bv _ _ (r3 (i - 1))
  have hc := bv _ _ (r3 i)
  have hr := bv _ _ (r3 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r5 (i : ℤ) : row 5 i = true ↔ ¬(i = -5 ∨ i = -4 ∨ i = -3 ∨ i = -1) := by
  rw [step]
  have hl := bv _ _ (r4 (i - 1))
  have hc := bv _ _ (r4 i)
  have hr := bv _ _ (r4 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

/-- From row 5 on, every cell at a position i ≥ 0 is ON. -/
lemma right (t : ℕ) (ht : 5 ≤ t) : ∀ i : ℤ, 0 ≤ i → row t i = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    exact (r5 i).2 (by omega)
  | succ n hn ih =>
    intro i hi
    rw [step]
    rcases eq_or_lt_of_le hi with h | h
    · subst h
      rw [ih 0 (le_refl 0), ih (0 + 1) (by omega)]
      cases row n (0 - 1) <;> decide
    · rw [ih (i - 1) (by omega), ih i hi, ih (i + 1) (by omega)]
      decide

lemma mid (t : ℕ) (ht : 5 ≤ t) : row t 0 = true := right t ht 0 (le_refl 0)

lemma m0 : row 0 0 = true := (r0 0).2 rfl
lemma m1 : row 1 0 = false := (bv _ _ (r1 0)).2 (by omega)
lemma m2 : row 2 0 = true := (bv _ _ (r2 0)).1 (by omega)
lemma m3 : row 3 0 = false := (bv _ _ (r3 0)).2 (by omega)
lemma m4 : row 4 0 = false := (bv _ _ (r4 0)).2 (by omega)

lemma a_succ (n : ℕ) : a (n + 1) = 10 * a n + (if row (n + 1) 0 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have e : n + 1 - t = (n - t) + 1 := by
      have := Finset.mem_range.1 ht
      omega
    by_cases h : row t 0 = true
    · rw [if_pos h, if_pos h, e, pow_succ]
      ring
    · rw [if_neg h, if_neg h, Nat.mul_zero]
  · rw [Nat.sub_self, pow_zero]

lemma v0 : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, m0]
  rfl
lemma v1 : a 1 = 10 := by
  have h := a_succ 0
  rw [m1, v0] at h
  exact h.trans (by norm_num)
lemma v2 : a 2 = 101 := by
  have h := a_succ 1
  rw [m2, v1] at h
  exact h.trans (by norm_num)
lemma v3 : a 3 = 1010 := by
  have h := a_succ 2
  rw [m3, v2] at h
  exact h.trans (by norm_num)
lemma v4 : a 4 = 10100 := by
  have h := a_succ 3
  rw [m4, v3] at h
  exact h.trans (by norm_num)
lemma v5 : a 5 = 101001 := by
  have h := a_succ 4
  rw [mid 5 (le_refl 5), v4] at h
  exact h.trans (by norm_num)

lemma big (m : ℕ) (hm : 4 ≤ m) : a (m + 1) = 10 * a m + 1 := by
  have h := a_succ m
  rw [mid (m + 1) (by omega), if_pos rfl] at h
  exact h

lemma recF : ∀ n : ℕ, 5 < n → (a n : ℤ) = 11 * a (n - 1) - 10 * a (n - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show (a (m + 1 + 1) : ℤ) = 11 * a (m + 1) - 10 * a m
  rw [big (m + 1) (by omega), big m (by omega)]
  push_cast
  ring

theorem main' :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 11 * a (n - 1) - 10 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X)) = 1 - X + X ^ 2 - X ^ 3 + X ^ 5 := by
  refine ⟨recF, ?_⟩
  have hD : ((1 - X) * (1 - 10 * X) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (11 : ℤ) * X ^ 1 + C (10 : ℤ) * X ^ 2 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 - X + X ^ 2 - X ^ 3 + X ^ 5 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 - C (1 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, v0]; norm_num
  have w1 : z 1 = 10 := by rw [hz, v1]; norm_num
  have w2 : z 2 = 101 := by rw [hz, v2]; norm_num
  have w3 : z 3 = 1010 := by rw [hz, v3]; norm_num
  have w4 : z 4 = 10100 := by rw [hz, v4]; norm_num
  have w5 : z 5 = 101001 := by rw [hz, v5]; norm_num
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    simp [i1, i2, j0, j1, j2, j3, j5]
    linarith

end OMA.P_oeis_a267588_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267588_c2.main :=
  OMA.P_oeis_a267588_c2.main'
