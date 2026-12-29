import OMAStatements.S_oeis_a267876_c2
import Mathlib

/-!
Proof outline. Rows 1 to 4 of Rule 233 are written out on the whole line: row 1 is ON except at
-1, 0, 1, row 2 except at -1 and 1, row 3 except at 0, and row 4 is ON everywhere; each row is
derived from the one before by cutting the line into zones in which the three cells involved are
determined. Since Rule 233 sends 111 to ON, every row from the fourth on is ON everywhere. So for
n ≥ 4 the term a(n) is the number with 2n+1 digits 1 in base 10, which gives
a(n+1) = 100 a(n) + 11, and the recurrence and the g.f. follow. The terms a(0) to a(3) are
evaluated directly.
-/

namespace OMA.P_oeis_a267876_c2
open OMA.S_oeis_a267876_c2 PowerSeries

lemma step (n : ℕ) (i : ℤ) :
    state (n + 1) i = eca 233 (state n (i - 1)) (state n i) (state n (i + 1)) := rfl

lemma bv (b : Bool) (p : Prop) (h : b = true ↔ p) : (p → b = true) ∧ (¬p → b = false) :=
  ⟨h.2, fun hp => by
    cases b
    · rfl
    · exact absurd (h.1 rfl) hp⟩

lemma zones (i : ℤ) : i ≤ -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega

lemma r0 (i : ℤ) : state 0 i = true ↔ i = 0 := by
  show decide (i = 0) = true ↔ i = 0
  exact decide_eq_true_iff

lemma r1 (i : ℤ) : state 1 i = true ↔ ¬(i = -1 ∨ i = 0 ∨ i = 1) := by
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

lemma r2 (i : ℤ) : state 2 i = true ↔ ¬(i = -1 ∨ i = 1) := by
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

lemma r3 (i : ℤ) : state 3 i = true ↔ ¬(i = 0) := by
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

lemma r4 (i : ℤ) : state 4 i = true ↔ True := by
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
lemma allOn (t : ℕ) (ht : 4 ≤ t) : ∀ i : ℤ, state t i = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i
    exact (r4 i).2 trivial
  | succ n hn ih =>
    intro i
    rw [step, ih (i - 1), ih i, ih (i + 1)]
    decide

/-- The number with m digits 1 in base 10. -/
def rep (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, 10 ^ k

lemma rep_succ (m : ℕ) : rep (m + 1) = 10 * rep m + 1 := by
  unfold rep
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

lemma a_rep (n : ℕ) (hn : 4 ≤ n) : a n = rep (2 * n + 1) := by
  unfold a rep
  rw [← Finset.sum_range_reflect (fun k => 10 ^ k) (2 * n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [allOn n hn, if_pos rfl]
  congr 1

lemma big (n : ℕ) (hn : 4 ≤ n) : a (n + 1) = 100 * a n + 11 := by
  rw [a_rep (n + 1) (by omega), a_rep n hn]
  have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
  rw [e, rep_succ, rep_succ]
  ring

lemma v0 : a 0 = 1 := by decide
lemma v1 : a 1 = 0 := by decide
lemma v2 : a 2 = 10101 := by decide
lemma v3 : a 3 = 1110111 := by decide
lemma v4 : a 4 = 111111111 := by
  rw [a_rep 4 (le_refl 4)]
  decide
lemma v5 : a 5 = 11111111111 := by
  have h := big 4 (le_refl 4)
  rw [v4] at h
  exact h

lemma recF : ∀ n : ℕ, 5 < n → (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show (a (m + 1 + 1) : ℤ) = 101 * a (m + 1) - 100 * a m
  rw [big (m + 1) (by omega), big m (by omega)]
  push_cast
  ring

theorem main' :
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X)) =
      (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ) := by
  refine ⟨recF, ?_⟩
  have hD : ((1 - X) * (1 - 100 * X) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (101 : ℤ) * X ^ 1 + C (100 : ℤ) * X ^ 2 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (101 : ℤ) * X ^ 1 + C (10201 : ℤ) * X ^ 2 + C (89910 : ℤ) * X ^ 3 - C (100000 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, v0]; norm_num
  have w1 : z 1 = 0 := by rw [hz, v1]; norm_num
  have w2 : z 2 = 10101 := by rw [hz, v2]; norm_num
  have w3 : z 3 = 1110111 := by rw [hz, v3]; norm_num
  have w4 : z 4 = 111111111 := by rw [hz, v4]; norm_num
  have w5 : z 5 = 11111111111 := by rw [hz, v5]; norm_num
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

end OMA.P_oeis_a267876_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267876_c2.main :=
  OMA.P_oeis_a267876_c2.main'
