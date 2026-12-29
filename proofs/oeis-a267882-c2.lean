import OMAStatements.S_oeis_a267882_c2
import Mathlib

/-!
Proof outline. Rows 1 to 4 of Rule 233 are written out on the whole line: row 1 is ON except at
-1, 0, 1, row 2 except at -1 and 1, row 3 except at 0, and row 4 is ON everywhere; each row is
derived from the one before by cutting the line into zones in which the three cells involved are
determined. Since Rule 233 sends 111 to ON, every row from the fourth on is ON everywhere, so row
t has 2t+1 ON cells among its middle 2t+1 cells for t ≥ 4, and a(n) = n^2 + 2n - 5 for n ≥ 3.
The recurrence and the g.f. follow, and the e.g.f. is checked coefficient by coefficient.
-/

namespace OMA.P_oeis_a267882_c2
open OMA.S_oeis_a267882_c2 PowerSeries

lemma step (n : ℕ) (i : ℤ) :
    row (n + 1) i = rule (row n (i - 1)) (row n i) (row n (i + 1)) := rfl

lemma bv (b : Bool) (p : Prop) (h : b = true ↔ p) : (p → b = true) ∧ (¬p → b = false) :=
  ⟨h.2, fun hp => by
    cases b
    · rfl
    · exact absurd (h.1 rfl) hp⟩

lemma zones (i : ℤ) : i ≤ -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega

lemma r0 (i : ℤ) : row 0 i = true ↔ i = 0 := by
  show decide (i = 0) = true ↔ i = 0
  exact decide_eq_true_iff

lemma r1 (i : ℤ) : row 1 i = true ↔ ¬(i = -1 ∨ i = 0 ∨ i = 1) := by
  rw [step]
  have hl := bv _ _ (r0 (i - 1))
  have hc := bv _ _ (r0 i)
  have hr := bv _ _ (r0 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r2 (i : ℤ) : row 2 i = true ↔ ¬(i = -1 ∨ i = 1) := by
  rw [step]
  have hl := bv _ _ (r1 (i - 1))
  have hc := bv _ _ (r1 i)
  have hr := bv _ _ (r1 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r3 (i : ℤ) : row 3 i = true ↔ ¬(i = 0) := by
  rw [step]
  have hl := bv _ _ (r2 (i - 1))
  have hc := bv _ _ (r2 i)
  have hr := bv _ _ (r2 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => by omega, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

lemma r4 (i : ℤ) : row 4 i = true ↔ True := by
  rw [step]
  have hl := bv _ _ (r3 (i - 1))
  have hc := bv _ _ (r3 i)
  have hr := bv _ _ (r3 (i + 1))
  rcases zones i with h | h | h | h | h | h | h | h | h
  all_goals (
    first | have el := hl.1 (by omega) | have el := hl.2 (by omega)
    first | have ec := hc.1 (by omega) | have ec := hc.2 (by omega)
    first | have er := hr.1 (by omega) | have er := hr.2 (by omega)
    rw [el, ec, er]
    first
      | exact ⟨fun _ => trivial, fun _ => by decide⟩
      | exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩)

/-- From row 4 on, every cell is ON. -/
lemma allOn (t : ℕ) (ht : 4 ≤ t) : ∀ i : ℤ, row t i = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i
    exact (r4 i).2 trivial
  | succ n hn ih =>
    intro i
    rw [step, ih (i - 1), ih i, ih (i + 1)]
    decide

lemma on_big (t : ℕ) (ht : 4 ≤ t) : on t = 2 * t + 1 := by
  unfold on
  simp only [allOn t ht, if_true]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma o0 : on 0 = 1 := by decide
lemma o1 : on 1 = 0 := by decide
lemma o2 : on 2 = 3 := by decide
lemma o3 : on 3 = 6 := by decide

lemma a_succ (n : ℕ) : a (n + 1) = a n + on (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ _ (n + 1)]

lemma v0 : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, o0]
lemma v1 : a 1 = 1 := by rw [a_succ 0, v0, o1]
lemma v2 : a 2 = 4 := by rw [a_succ 1, v1, o2]
lemma v3 : a 3 = 10 := by rw [a_succ 2, v2, o3]

lemma closed : ∀ n : ℕ, 3 ≤ n → (a n : ℤ) = (n : ℤ) ^ 2 + 2 * n - 5 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [v3]; norm_num
  | succ n hn ih =>
    rw [a_succ, on_big (n + 1) (by omega)]
    push_cast
    rw [ih]
    ring

lemma v4 : a 4 = 19 := by
  have h := closed 4 (by norm_num)
  norm_num at h
  exact_mod_cast h
lemma v5 : a 5 = 30 := by
  have h := closed 5 (by norm_num)
  norm_num at h
  exact_mod_cast h

lemma recF : ∀ n : ℕ, 5 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  show (a (m + 3) : ℤ) = 3 * a (m + 2) - 3 * a (m + 1) + a m
  rw [closed (m + 3) (by omega), closed (m + 2) (by omega), closed (m + 1) (by omega),
    closed m (by omega)]
  push_cast
  ring

lemma egf : PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := by
  have e1 : (PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 : ℚ⟦X⟧)
      = PowerSeries.exp ℚ * X ^ 2 + C (3 : ℚ) * (PowerSeries.exp ℚ * X ^ 1)
        - C (5 : ℚ) * PowerSeries.exp ℚ + C (1 / 2 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 1 + C (6 : ℚ) := by
    simp only [map_ofNat]
    ring
  rw [e1]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_exp, coeff_X_pow,
    coeff_C]
  rcases n with _ | _ | _ | m
  · simp [v0]
    norm_num
  · simp [v1]
    norm_num
  · simp [v2, Nat.factorial]
    norm_num
  · have hc : (a (m + 3) : ℚ) = ((m : ℚ) + 3) ^ 2 + 2 * ((m : ℚ) + 3) - 5 := by
      have h := closed (m + 3) (by omega)
      have h2 : ((a (m + 3) : ℤ) : ℚ) = (((m + 3 : ℕ) : ℤ) : ℚ) ^ 2 + 2 * (((m + 3 : ℕ) : ℤ) : ℚ) - 5 := by
        exact_mod_cast h
      push_cast at h2
      exact h2
    rw [hc]
    have f1 : ((m + 1).factorial : ℚ) = (m + 1) * m.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f2 : ((m + 2).factorial : ℚ) = (m + 2) * ((m + 1) * m.factorial) := by
      rw [Nat.factorial_succ, ← f1]; push_cast; ring
    have f3 : ((m + 3).factorial : ℚ) = (m + 3) * ((m + 2) * ((m + 1) * m.factorial)) := by
      rw [Nat.factorial_succ, ← f2]; push_cast; ring
    have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have g1 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
    have g2 : m + 1 + 1 + 1 - 1 = m + 2 := by omega
    have g3 : m + 1 + 1 + 1 = m + 3 := by omega
    simp [g1, g2, g3, f1, f2, f3]
    field_simp
    ring
lemma ogf :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  have hD : ((1 - X) ^ 3 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (3 : ℤ) * X ^ 1 + C (3 : ℤ) * X ^ 2 - C (1 : ℤ) * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (2 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 - C (1 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, v0]; norm_num
  have w1 : z 1 = 1 := by rw [hz, v1]; norm_num
  have w2 : z 2 = 4 := by rw [hz, v2]; norm_num
  have w3 : z 3 = 10 := by rw [hz, v3]; norm_num
  have w4 : z 4 = 19 := by rw [hz, v4]; norm_num
  have w5 : z 5 = 30 := by rw [hz, v5]; norm_num
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    simp [i1, i2, i3, j0, j1, j2, j5]
    linarith

theorem main' :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 ∧
    PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := ⟨recF, ogf, egf⟩

end OMA.P_oeis_a267882_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267882_c2.main :=
  OMA.P_oeis_a267882_c2.main'
