import OMAStatements.S_oeis_a122047_c2
import Mathlib

namespace A122047c2

open Polynomial OMA.S_oeis_a122047_c2

/-! ### Rational functions with positive leading coefficients

`Good f d`: `f = p/q` with `p`, `q` polynomials over ℚ with positive leading coefficients and
`d = deg p - deg q`. This class is closed under `*`, `/` and `+`, and in a sum no cancellation of leading
terms can happen, so the degree of a sum is the maximum of the degrees. -/

def Good (f : RatFunc ℚ) (d : ℤ) : Prop :=
  ∃ p q : ℚ[X], 0 < p.leadingCoeff ∧ 0 < q.leadingCoeff ∧
    f = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q ∧
    d = (p.natDegree : ℤ) - q.natDegree

lemma ne_zero_of_pos {p : ℚ[X]} (h : 0 < p.leadingCoeff) : p ≠ 0 := by
  rintro rfl
  simp at h

lemma map_ne_zero_of_pos {p : ℚ[X]} (h : 0 < p.leadingCoeff) :
    algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := by
  simpa using ne_zero_of_pos h

lemma pos_add_aux {p q : ℚ[X]} (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff)
    (h : p.natDegree ≤ q.natDegree) :
    0 < (p + q).leadingCoeff ∧ (p + q).natDegree = max p.natDegree q.natDegree := by
  rcases lt_or_eq_of_le h with h | h
  · have hd : p.degree < q.degree := degree_lt_degree h
    rw [leadingCoeff_add_of_degree_lt hd, natDegree_add_eq_right_of_natDegree_lt h]
    exact ⟨hq, (max_eq_right h.le).symm⟩
  · have hc : (p + q).coeff q.natDegree = p.leadingCoeff + q.leadingCoeff := by
      rw [coeff_add, leadingCoeff, leadingCoeff, h]
    have hle : (p + q).natDegree ≤ q.natDegree := by
      refine (natDegree_add_le _ _).trans ?_
      simp [h]
    have hge : q.natDegree ≤ (p + q).natDegree :=
      le_natDegree_of_ne_zero (by rw [hc]; exact (add_pos hp hq).ne')
    have he := le_antisymm hle hge
    refine ⟨?_, by rw [he, h, max_self]⟩
    rw [leadingCoeff, he, hc]
    exact add_pos hp hq

lemma pos_add {p q : ℚ[X]} (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff) :
    0 < (p + q).leadingCoeff ∧ (p + q).natDegree = max p.natDegree q.natDegree := by
  rcases le_total p.natDegree q.natDegree with h | h
  · exact pos_add_aux hp hq h
  · rw [add_comm, max_comm]
    exact pos_add_aux hq hp h

lemma Good.one : Good 1 0 := ⟨1, 1, by simp, by simp, by simp, by simp⟩

lemma Good.X_zpow (k : ℤ) : Good (RatFunc.X ^ k) k := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨X ^ m, 1, by simp, by simp, ?_, by simp⟩
    simp [RatFunc.algebraMap_X]
  · refine ⟨1, X ^ m, by simp, by simp, ?_, by simp⟩
    simp [RatFunc.algebraMap_X]

lemma Good.mul {f g : RatFunc ℚ} {d e : ℤ} (hf : Good f d) (hg : Good g e) :
    Good (f * g) (d + e) := by
  obtain ⟨p1, q1, hp1, hq1, rfl, rfl⟩ := hf
  obtain ⟨p2, q2, hp2, hq2, rfl, rfl⟩ := hg
  refine ⟨p1 * p2, q1 * q2, ?_, ?_, ?_, ?_⟩
  · rw [leadingCoeff_mul]; exact mul_pos hp1 hp2
  · rw [leadingCoeff_mul]; exact mul_pos hq1 hq2
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [natDegree_mul (ne_zero_of_pos hp1) (ne_zero_of_pos hp2),
      natDegree_mul (ne_zero_of_pos hq1) (ne_zero_of_pos hq2)]
    push_cast
    ring

lemma Good.div {f g : RatFunc ℚ} {d e : ℤ} (hf : Good f d) (hg : Good g e) :
    Good (f / g) (d - e) := by
  obtain ⟨p1, q1, hp1, hq1, rfl, rfl⟩ := hf
  obtain ⟨p2, q2, hp2, hq2, rfl, rfl⟩ := hg
  refine ⟨p1 * q2, q1 * p2, ?_, ?_, ?_, ?_⟩
  · rw [leadingCoeff_mul]; exact mul_pos hp1 hq2
  · rw [leadingCoeff_mul]; exact mul_pos hq1 hp2
  · rw [map_mul, map_mul, div_div_div_eq]
  · rw [natDegree_mul (ne_zero_of_pos hp1) (ne_zero_of_pos hq2),
      natDegree_mul (ne_zero_of_pos hq1) (ne_zero_of_pos hp2)]
    push_cast
    ring

lemma Good.add {f g : RatFunc ℚ} {d e : ℤ} (hf : Good f d) (hg : Good g e) :
    Good (f + g) (max d e) := by
  obtain ⟨p1, q1, hp1, hq1, rfl, rfl⟩ := hf
  obtain ⟨p2, q2, hp2, hq2, rfl, rfl⟩ := hg
  have h1 : 0 < (p1 * q2).leadingCoeff := by rw [leadingCoeff_mul]; exact mul_pos hp1 hq2
  have h2 : 0 < (p2 * q1).leadingCoeff := by rw [leadingCoeff_mul]; exact mul_pos hp2 hq1
  obtain ⟨h3, h4⟩ := pos_add h1 h2
  refine ⟨p1 * q2 + p2 * q1, q1 * q2, h3, by rw [leadingCoeff_mul]; exact mul_pos hq1 hq2, ?_, ?_⟩
  · have hq1' := map_ne_zero_of_pos hq1
    have hq2' := map_ne_zero_of_pos hq2
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  · rw [h4, natDegree_mul (ne_zero_of_pos hp1) (ne_zero_of_pos hq2),
      natDegree_mul (ne_zero_of_pos hp2) (ne_zero_of_pos hq1),
      natDegree_mul (ne_zero_of_pos hq1) (ne_zero_of_pos hq2)]
    push_cast
    omega

lemma Good.intDegree {f : RatFunc ℚ} {d : ℤ} (hf : Good f d) : f.intDegree = d := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hf
  rw [div_eq_mul_inv, RatFunc.intDegree_mul (map_ne_zero_of_pos hp)
    (inv_ne_zero (map_ne_zero_of_pos hq)), RatFunc.intDegree_inv, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]
  ring

/-! ### The correction term and the degree formula -/

/-- `r n = n(n+1)(n+5) mod 30`; it depends only on `n mod 5`. -/
def r (n : ℤ) : ℤ := if n % 5 = 1 ∨ n % 5 = 2 then 12 else if n % 5 = 3 then 6 else 0

lemma r_sub5 (n : ℤ) : r (n - 5) = r n := by
  have h : (n - 5) % 5 = n % 5 := by omega
  unfold r
  rw [h]

lemma r_add5 (n : ℤ) : r (n + 5) = r n := by
  have h : (n + 5) % 5 = n % 5 := by omega
  unfold r
  rw [h]

lemma r_ineq (n : ℤ) (h : 1 ≤ n) : r (n - 1) + r n ≤ r (n - 2) + r (n - 4) + 48 * (n - 1) := by
  unfold r
  split_ifs <;> omega

lemma P_neg (n : ℤ) (h : n < 0) : P n = 1 := by
  rw [P, dif_pos h]

lemma P_step (n : ℤ) (h : 0 ≤ n) :
    P n = (RatFunc.X ^ (n - 1) * P (n - 1) * P (n - 5) + P (n - 2) * P (n - 4)) / P (n - 6) := by
  rw [P, dif_neg (not_lt.mpr h)]

/-- The degree of `P n`: `30 * deg = n(n+1)(n+5) - r n` for `n ≥ -5` (for `-5 ≤ n < 0` both sides are 0). -/
lemma key : ∀ m : ℕ, ∀ n : ℤ, -5 ≤ n → n < m →
    ∃ d : ℤ, Good (P n) d ∧ 30 * d = n * (n + 1) * (n + 5) - r n := by
  intro m
  induction m with
  | zero =>
    intro n h1 h2
    have h2' : n < 0 := by simpa using h2
    refine ⟨0, ?_, ?_⟩
    · rw [P_neg n h2']; exact Good.one
    · interval_cases n <;> decide
  | succ m ih =>
    intro n h1 h2
    rcases lt_or_ge n (m : ℤ) with h | h
    · exact ih n h1 h
    · have hn : n = m := by push_cast at h2; omega
      have hn0 : 0 ≤ n := by omega
      rcases eq_or_lt_of_le hn0 with h0 | hpos
      · -- n = 0: P 0 = (x⁻¹ + 1)/1
        subst h0
        refine ⟨max ((0 - 1) + 0 + 0) (0 + 0) - 0, ?_, by decide⟩
        rw [P_step 0 le_rfl, P_neg (0 - 1) (by norm_num), P_neg (0 - 5) (by norm_num),
          P_neg (0 - 2) (by norm_num), P_neg (0 - 4) (by norm_num), P_neg (0 - 6) (by norm_num)]
        exact ((((Good.X_zpow (0 - 1)).mul Good.one).mul Good.one).add (Good.one.mul Good.one)).div
          Good.one
      · obtain ⟨d1, g1, e1⟩ := ih (n - 1) (by omega) (by omega)
        obtain ⟨d2, g2, e2⟩ := ih (n - 2) (by omega) (by omega)
        obtain ⟨d4, g4, e4⟩ := ih (n - 4) (by omega) (by omega)
        obtain ⟨d5, g5, e5⟩ := ih (n - 5) (by omega) (by omega)
        obtain ⟨d6, g6, e6⟩ := ih (n - 6) (by omega) (by omega)
        have h5 : r (n - 5) = r n := r_sub5 n
        have h6 : r (n - 6) = r (n - 1) := by
          have := r_sub5 (n - 1)
          rwa [show n - 1 - 5 = n - 6 by ring] at this
        have hr := r_ineq n (by omega)
        have hmax : d2 + d4 ≤ (n - 1) + d1 + d5 := by linarith
        refine ⟨max ((n - 1) + d1 + d5) (d2 + d4) - d6, ?_, ?_⟩
        · rw [P_step n hn0]
          exact ((((Good.X_zpow (n - 1)).mul g1).mul g5).add (g2.mul g4)).div g6
        · rw [max_eq_left hmax]
          linarith

lemma a_formula (n : ℕ) : 30 * a n = (n : ℤ) * (n + 1) * (n + 5) - r n := by
  obtain ⟨d, g, e⟩ := key (n + 1) n (by omega) (by push_cast; omega)
  rw [a, g.intDegree]
  exact e

/-! ### Mathar's recurrence -/

lemma rec8 (m : ℕ) : a (m + 8) = 3 * a (m + 7) - 3 * a (m + 6) + a (m + 5) + a (m + 3) -
    3 * a (m + 2) + 3 * a (m + 1) - a m := by
  have f0 := a_formula m
  have f1 := a_formula (m + 1)
  have f2 := a_formula (m + 2)
  have f3 := a_formula (m + 3)
  have f5 := a_formula (m + 5)
  have f6 := a_formula (m + 6)
  have f7 := a_formula (m + 7)
  have f8 := a_formula (m + 8)
  push_cast at f1 f2 f3 f5 f6 f7 f8
  have r5 : r ((m : ℤ) + 5) = r m := r_add5 _
  have r6 : r ((m : ℤ) + 6) = r ((m : ℤ) + 1) := by
    rw [← r_add5 ((m : ℤ) + 1)]; congr 1
  have r7 : r ((m : ℤ) + 7) = r ((m : ℤ) + 2) := by
    rw [← r_add5 ((m : ℤ) + 2)]; congr 1
  have r8 : r ((m : ℤ) + 8) = r ((m : ℤ) + 3) := by
    rw [← r_add5 ((m : ℤ) + 3)]; congr 1
  linarith

lemma a_vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 6 ∧ a 5 = 10 ∧ a 6 = 15 ∧ a 7 = 22 := by
  have f0 := a_formula 0
  have f1 := a_formula 1
  have f2 := a_formula 2
  have f3 := a_formula 3
  have f4 := a_formula 4
  have f5 := a_formula 5
  have f6 := a_formula 6
  have f7 := a_formula 7
  have e0 : r ((0 : ℕ) : ℤ) = 0 := by decide
  have e1 : r ((1 : ℕ) : ℤ) = 12 := by decide
  have e2 : r ((2 : ℕ) : ℤ) = 12 := by decide
  have e3 : r ((3 : ℕ) : ℤ) = 6 := by decide
  have e4 : r ((4 : ℕ) : ℤ) = 0 := by decide
  have e5 : r ((5 : ℕ) : ℤ) = 0 := by decide
  have e6 : r ((6 : ℕ) : ℤ) = 12 := by decide
  have e7 : r ((7 : ℕ) : ℤ) = 12 := by decide
  rw [e0] at f0; rw [e1] at f1; rw [e2] at f2; rw [e3] at f3
  rw [e4] at f4; rw [e5] at f5; rw [e6] at f6; rw [e7] at f7
  push_cast at f0 f1 f2 f3 f4 f5 f6 f7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The generating function -/

lemma gf : PowerSeries.mk (fun n => (a n : ℚ)) *
    ((PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1) *
      (PowerSeries.X - 1) ^ 4) = PowerSeries.X ^ 2 := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have hD : A * ((PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1) *
      (PowerSeries.X - 1) ^ 4) = A - 3 • (A * PowerSeries.X ^ 1) + 3 • (A * PowerSeries.X ^ 2) -
      A * PowerSeries.X ^ 3 - A * PowerSeries.X ^ 5 + 3 • (A * PowerSeries.X ^ 6) -
      3 • (A * PowerSeries.X ^ 7) + A * PowerSeries.X ^ 8 := by
    ring
  rw [hD]
  ext n
  simp only [map_add, map_sub, map_nsmul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, hA,
    PowerSeries.coeff_mk]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := a_vals
  rcases lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hrec := rec8 m
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 5 = m + 3 by omega,
      show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega,
      show m + 8 - 8 = m by omega, hrec]
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    ring

/-! ### Mathar's third formula -/

lemma b_add5 (n : ℕ) : A099443 (n + 5) = - A099443 n := by
  have h1 : A099443 (n + 1 + 4) = A099443 (n + 1 + 3) - A099443 (n + 1 + 2) + A099443 (n + 1 + 1) -
      A099443 (n + 1) := by rw [A099443]
  have h2 : A099443 (n + 4) = A099443 (n + 3) - A099443 (n + 2) + A099443 (n + 1) - A099443 n := by
    rw [A099443]
  have h3 : A099443 (n + 5) = A099443 (n + 1 + 4) := rfl
  have h4 : A099443 (n + 1 + 3) = A099443 (n + 4) := rfl
  have h5 : A099443 (n + 1 + 2) = A099443 (n + 3) := rfl
  have h6 : A099443 (n + 1 + 1) = A099443 (n + 2) := rfl
  linarith

lemma b_period (t i : ℕ) : A099443 (5 * t + i) = (-1) ^ t * A099443 i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 5 * (t + 1) + i = 5 * t + i + 5 by ring, b_add5, ih, pow_succ]
    ring

lemma tet_cast (n : ℕ) : (A000292 (n + 1) : ℚ) = ((n : ℚ) + 1) * (n + 2) * (n + 3) / 6 := by
  have h1 : (n + 3).choose 3 * 3 = (n + 3) * (n + 2).choose 2 := by
    have := Nat.add_one_mul_choose_eq (n + 2) 2
    linarith
  have h2 : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
    have := Nat.add_one_mul_choose_eq (n + 1) 1
    rw [Nat.choose_one_right] at this
    linarith
  have h1' : ((n + 3).choose 3 : ℚ) * 3 = ((n : ℚ) + 3) * ((n + 2).choose 2 : ℚ) := by
    exact_mod_cast h1
  have h2' : ((n + 2).choose 2 : ℚ) * 2 = ((n : ℚ) + 2) * (n + 1) := by exact_mod_cast h2
  show (((n + 1 + 2).choose 3 : ℕ) : ℚ) = _
  linear_combination (1 / 3 : ℚ) * h1' + (((n : ℚ) + 3) / 6) * h2'

lemma s_val (n : ℕ) :
    (-1 : ℚ) ^ ⌊((n : ℚ) - 1) / 5⌋ * (A099443 (n + 1) : ℚ) = (r n : ℚ) / 6 - 1 := by
  obtain ⟨t, j, hj, rfl⟩ : ∃ t j, j < 5 ∧ n = 5 * t + j :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have hs : ((-1 : ℚ) ^ t) * ((-1 : ℚ) ^ t) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hz : (-1 : ℚ) ^ ((t : ℤ) - 1) = -((-1 : ℚ) ^ t) := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_natCast, zpow_one, div_neg, div_one]
  have hz' : (-1 : ℚ) ^ (t : ℤ) = (-1 : ℚ) ^ t := zpow_natCast _ _
  have hfl : j ≠ 0 → ⌊(((5 * t + j : ℕ) : ℚ) - 1) / 5⌋ = (t : ℤ) := by
    intro h
    have h1 : (1 : ℚ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h2 : (j : ℚ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have b1 : A099443 1 = 1 := rfl
  have b2 : A099443 2 = 1 := rfl
  have b3 : A099443 3 = 1 := rfl
  have b4 : A099443 4 = 0 := by decide
  have b0 : A099443 0 = 1 := rfl
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · have hfl0 : ⌊(((5 * t + 0 : ℕ) : ℚ) - 1) / 5⌋ = (t : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hb : A099443 (5 * t + 0 + 1) = (-1) ^ t * A099443 1 := b_period t 1
    have hm : ((5 * t + 0 : ℕ) : ℤ) % 5 = 0 := by omega
    have hr : r ((5 * t + 0 : ℕ) : ℤ) = 0 := by unfold r; rw [hm]; decide
    rw [hfl0, hb, hr, hz, b1]
    push_cast
    linear_combination (-1 : ℚ) * hs
  · have hb : A099443 (5 * t + 1 + 1) = (-1) ^ t * A099443 2 := b_period t 2
    have hm : ((5 * t + 1 : ℕ) : ℤ) % 5 = 1 := by omega
    have hr : r ((5 * t + 1 : ℕ) : ℤ) = 12 := by unfold r; rw [hm]; decide
    rw [hfl (by norm_num), hb, hr, hz', b2]
    push_cast
    linear_combination hs
  · have hb : A099443 (5 * t + 2 + 1) = (-1) ^ t * A099443 3 := b_period t 3
    have hm : ((5 * t + 2 : ℕ) : ℤ) % 5 = 2 := by omega
    have hr : r ((5 * t + 2 : ℕ) : ℤ) = 12 := by unfold r; rw [hm]; decide
    rw [hfl (by norm_num), hb, hr, hz', b3]
    push_cast
    linear_combination hs
  · have hb : A099443 (5 * t + 3 + 1) = (-1) ^ t * A099443 4 := b_period t 4
    have hm : ((5 * t + 3 : ℕ) : ℤ) % 5 = 3 := by omega
    have hr : r ((5 * t + 3 : ℕ) : ℤ) = 6 := by unfold r; rw [hm]; decide
    rw [hfl (by norm_num), hb, hr, hz', b4]
    push_cast
    ring
  · have hb : A099443 (5 * t + 4 + 1) = (-1) ^ (t + 1) * A099443 0 := b_period (t + 1) 0
    have hm : ((5 * t + 4 : ℕ) : ℤ) % 5 = 4 := by omega
    have hr : r ((5 * t + 4 : ℕ) : ℤ) = 0 := by unfold r; rw [hm]; decide
    rw [hfl (by norm_num), hb, hr, hz', b0]
    push_cast
    linear_combination (-1 : ℚ) * hs

end A122047c2

open A122047c2 OMA.S_oeis_a122047_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a122047_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 5 = m + 3 by omega,
      show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega,
      show m + 8 - 8 = m by omega]
    exact rec8 m
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    exact gf
  · intro n
    have hf : (30 : ℚ) * (a n : ℚ) = (n : ℚ) * (n + 1) * (n + 5) - (r n : ℚ) := by
      exact_mod_cast a_formula n
    have hs := s_val n
    rw [tet_cast]
    linear_combination (1 / 30 : ℚ) * hf + (1 / 5 : ℚ) * hs
