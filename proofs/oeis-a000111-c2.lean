import OMAStatements.S_oeis_a000111_c2
import Mathlib

open Filter Topology
open OMA.S_oeis_a000111_c2

namespace OMA.P_oeis_a000111_c2

/-! series `∑ a j (-y²)^j` with coefficients below `(1/2)^j / j! / M` -/

noncomputable def term (a : ℕ → ℝ) (y : ℝ) (j : ℕ) : ℝ := a j * (-(y ^ 2)) ^ j

noncomputable def ser (a : ℕ → ℝ) (y : ℝ) : ℝ := ∑' j, term a y j

structure Good (a : ℕ → ℝ) (M : ℝ) : Prop where
  zero : a 0 = 1
  pos : ∀ j, 0 < a j
  le : ∀ j, a (j + 1) ≤ (1 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / M
  one_le : 1 ≤ M

lemma term_zero {a : ℕ → ℝ} {M : ℝ} (ha : Good a M) (y : ℝ) : term a y 0 = 1 := by
  simp [term, ha.zero]

lemma term_bound {a : ℕ → ℝ} {M : ℝ} (ha : Good a M) (y : ℝ) (j : ℕ) :
    ‖term a y (j + 1)‖ ≤ (y ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / M := by
  have h1 := ha.le j
  have hp := ha.pos (j + 1)
  rw [term, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (sq_nonneg y)]
  have h2 : a (j + 1) * (y ^ 2) ^ (j + 1) ≤
      (1 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / M * (y ^ 2) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  refine h2.trans (le_of_eq ?_)
  have e : (y ^ 2 / 2) ^ (j + 1) = (1 / 2) ^ (j + 1) * (y ^ 2) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; ring
  rw [e]; ring

lemma summ_bd (y : ℝ) : Summable (fun j : ℕ => (y ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) :=
  (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (y ^ 2 / 2))

lemma summ_shift {a : ℕ → ℝ} {M : ℝ} (ha : Good a M) (y : ℝ) :
    Summable (fun j => term a y (j + 1)) := by
  refine Summable.of_norm_bounded (summ_bd y) (fun j => (term_bound ha y j).trans ?_)
  exact div_le_self (by positivity) ha.one_le

lemma summ {a : ℕ → ℝ} {M : ℝ} (ha : Good a M) (y : ℝ) : Summable (term a y) :=
  (summable_nat_add_iff 1).1 (summ_shift ha y)

lemma ser_split {a : ℕ → ℝ} {M : ℝ} (ha : Good a M) (y : ℝ) :
    ser a y = 1 + ∑' j, term a y (j + 1) := by
  rw [ser, (summ ha y).tsum_eq_zero_add, term_zero ha]

noncomputable def Sb (y : ℝ) : ℝ := ∑' j : ℕ, (y ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)

lemma ser_near {a : ℕ → ℝ} {M : ℝ} (ha : Good a M) (y : ℝ) : |ser a y - 1| ≤ Sb y / M := by
  rw [ser_split ha, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos ha.one_le
  have s2 : Summable (fun j : ℕ => (y ^ 2 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / M) :=
    (summ_bd y).div_const _
  have s1 : Summable (fun j => ‖term a y (j + 1)‖) := (summ_shift ha y).norm
  refine (norm_tsum_le_tsum_norm s1).trans ?_
  refine (s1.tsum_le_tsum (term_bound ha y) s2).trans (le_of_eq ?_)
  rw [Sb, tsum_div_const]

lemma near_one (y ε : ℝ) (hε : 0 < ε) : ∃ m0 : ℕ, ∀ M : ℝ, (m0 : ℝ) ≤ M → 1 ≤ M → Sb y / M ≤ ε := by
  obtain ⟨m0, hm0⟩ := exists_nat_ge (Sb y / ε)
  refine ⟨m0, fun M hM h1 => ?_⟩
  have hpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos h1
  rw [div_le_iff₀ hpos]
  have := (div_le_iff₀ hε).1 (hm0.trans hM)
  linarith

/-! Lambert tails -/

noncomputable def cf (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => cf m j / (2 * ((j : ℝ) + 1) * (2 * (m : ℝ) + 2 * (j : ℝ) + 1))

lemma cf_pos (m j : ℕ) : 0 < cf m j := by
  induction j with
  | zero => simp [cf]
  | succ j ih => unfold cf; positivity

lemma cf_le (m j : ℕ) :
    cf m (j + 1) ≤ (1 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / (2 * (m : ℝ) + 1) := by
  induction j with
  | zero => simp [cf]; apply le_of_eq; field_simp
  | succ j ih =>
    have hp := cf_pos m (j + 1)
    have e : cf m (j + 1 + 1) =
        cf m (j + 1) / (2 * (((j + 1 : ℕ) : ℝ) + 1) * (2 * (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 1)) := rfl
    rw [e, Nat.factorial_succ (j + 1)]
    push_cast
    have h1 : cf m (j + 1) / (2 * ((j : ℝ) + 1 + 1) * (2 * (m : ℝ) + 2 * ((j : ℝ) + 1) + 1))
        ≤ cf m (j + 1) / (2 * ((j : ℝ) + 1 + 1)) := by
      apply div_le_div_of_nonneg_left hp.le (by positivity)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    refine h1.trans ?_
    have h2 : cf m (j + 1) / (2 * ((j : ℝ) + 1 + 1)) ≤
        (1 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / (2 * (m : ℝ) + 1) / (2 * ((j : ℝ) + 1 + 1)) :=
      div_le_div_of_nonneg_right ih (by positivity)
    refine h2.trans (le_of_eq ?_)
    have : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma cf_good (m : ℕ) : Good (cf m) (2 * (m : ℝ) + 1) :=
  ⟨rfl, cf_pos m, cf_le m, by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith⟩

noncomputable def h (m : ℕ) (y : ℝ) : ℝ := ser (cf m) y

lemma h_far (y ε : ℝ) (hε : 0 < ε) : ∃ m0 : ℕ, ∀ m, m0 ≤ m → |h m y - 1| ≤ ε := by
  obtain ⟨m0, hm0⟩ := near_one y ε hε
  refine ⟨m0, fun m hm => (ser_near (cf_good m) y).trans (hm0 _ ?_ (cf_good m).one_le)⟩
  have hm' : (m0 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma cf0 (j : ℕ) : cf 0 j = 1 / ((2 * j).factorial : ℝ) := by
  induction j with
  | zero => simp [cf]
  | succ j ih =>
    have e : cf 0 (j + 1) = cf 0 j / (2 * ((j : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 2 * (j : ℝ) + 1)) := rfl
    rw [e, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma cf1 (j : ℕ) : cf 1 j = 1 / ((2 * j + 1).factorial : ℝ) := by
  induction j with
  | zero => simp [cf]
  | succ j ih =>
    have e : cf 1 (j + 1) = cf 1 j / (2 * ((j : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 2 * (j : ℝ) + 1)) := rfl
    rw [e, ih, show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1 + 1),
      Nat.factorial_succ (2 * j + 1)]
    push_cast
    have : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma h0 (y : ℝ) : h 0 y = Real.cos y := by
  rw [h, ser]
  have := (Real.hasSum_cos y).tsum_eq
  rw [← this]
  congr 1
  funext j
  rw [term, cf0, neg_pow, ← pow_mul]
  ring

lemma h1' (y : ℝ) : y * h 1 y = Real.sin y := by
  rw [h, ser, ← tsum_mul_left]
  have := (Real.hasSum_sin y).tsum_eq
  rw [← this]
  congr 1
  funext j
  rw [term, cf1, neg_pow, ← pow_mul]
  ring

lemma cf_rel1 (m j : ℕ) :
    cf (m + 1) j * (2 * (m : ℝ) + 2 * (j : ℝ) + 1) = cf m j * (2 * (m : ℝ) + 1) := by
  induction j with
  | zero => simp [cf]
  | succ j ih =>
    have e1 : cf (m + 1) (j + 1) =
        cf (m + 1) j / (2 * ((j : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * (j : ℝ) + 1)) := rfl
    have e2 : cf m (j + 1) = cf m j / (2 * ((j : ℝ) + 1) * (2 * (m : ℝ) + 2 * (j : ℝ) + 1)) := rfl
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e3 : cf (m + 1) j = cf m j * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2 * (j : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) ih
    rw [e1, e2, e3]
    push_cast
    field_simp
    ring

lemma cf_rel2 (m j : ℕ) :
    (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) * (cf m (j + 1) - cf (m + 1) (j + 1)) = cf (m + 2) j := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e2 : cf m (j + 1) = cf m j / (2 * ((j : ℝ) + 1) * (2 * (m : ℝ) + 2 * (j : ℝ) + 1)) := rfl
  have a1 := cf_rel1 m (j + 1)
  have a2 := cf_rel1 m j
  have a3 := cf_rel1 (m + 1) j
  push_cast at a1 a3
  have e3 : cf (m + 1) (j + 1) = cf m (j + 1) * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2 * ((j : ℝ) + 1) + 1) :=
    eq_div_of_mul_eq (by positivity) a1
  have e4 : cf (m + 1) j = cf m j * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2 * (j : ℝ) + 1) :=
    eq_div_of_mul_eq (by positivity) a2
  have e5 : cf (m + 1 + 1) j = cf (m + 1) j * (2 * ((m : ℝ) + 1) + 1) / (2 * ((m : ℝ) + 1) + 2 * (j : ℝ) + 1) :=
    eq_div_of_mul_eq (by positivity) a3
  rw [show m + 2 = m + 1 + 1 by ring, e5, e4, e3, e2]
  field_simp
  ring

lemma h_rel (m : ℕ) (y : ℝ) :
    (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) * (h m y - h (m + 1) y) = -(y ^ 2) * h (m + 2) y := by
  rw [h, h, h, ser_split (cf_good m), ser_split (cf_good (m + 1)), add_sub_add_left_eq_sub,
    ← (summ_shift (cf_good m) y).tsum_sub (summ_shift (cf_good (m + 1)) y), ← tsum_mul_left, ser,
    ← tsum_mul_left]
  congr 1
  funext j
  rw [term, term, term, ← cf_rel2 m j]
  ring

/-- two consecutive Lambert tails do not vanish together -/
lemma h_pair (y : ℝ) (m : ℕ) : h m y ≠ 0 ∨ h (m + 1) y ≠ 0 := by
  induction m with
  | zero =>
    by_contra hc
    push Not at hc
    have a := h0 y
    have b := h1' y
    rw [hc.1] at a
    rw [hc.2, mul_zero] at b
    have := Real.sin_sq_add_cos_sq y
    rw [← a, ← b] at this
    norm_num at this
  | succ m ih =>
    by_contra hc
    push Not at hc
    have r := h_rel m y
    rw [hc.1, hc.2, sub_zero, mul_zero] at r
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : h m y = 0 := by
      rcases mul_eq_zero.1 r with r1 | r1
      · exfalso; nlinarith
      · exact r1
    rcases ih with i | i
    · exact i this
    · exact i hc.1

/-! sine tails -/

noncomputable def tc (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => tc m j / ((2 * (m : ℝ) + 2 * (j : ℝ) + 2) * (2 * (m : ℝ) + 2 * (j : ℝ) + 3))

lemma tc_pos (m j : ℕ) : 0 < tc m j := by
  induction j with
  | zero => simp [tc]
  | succ j ih => unfold tc; positivity

lemma tc_le (m j : ℕ) :
    tc m (j + 1) ≤ (1 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / (2 * (m : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  induction j with
  | zero =>
    simp only [tc, Nat.cast_zero, mul_zero, add_zero, zero_add, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hp := tc_pos m (j + 1)
    have e : tc m (j + 1 + 1) = tc m (j + 1) /
        ((2 * (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 2) * (2 * (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 3)) := rfl
    rw [e, Nat.factorial_succ (j + 1)]
    push_cast
    have h1 : tc m (j + 1) / ((2 * (m : ℝ) + 2 * ((j : ℝ) + 1) + 2) * (2 * (m : ℝ) + 2 * ((j : ℝ) + 1) + 3))
        ≤ tc m (j + 1) / (2 * ((j : ℝ) + 1 + 1)) := by
      apply div_le_div_of_nonneg_left hp.le (by positivity)
      nlinarith
    refine h1.trans ?_
    have h2 : tc m (j + 1) / (2 * ((j : ℝ) + 1 + 1)) ≤
        (1 / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) / (2 * (m : ℝ) + 1) / (2 * ((j : ℝ) + 1 + 1)) :=
      div_le_div_of_nonneg_right ih (by positivity)
    refine h2.trans (le_of_eq ?_)
    have : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma tc_good (m : ℕ) : Good (tc m) (2 * (m : ℝ) + 1) :=
  ⟨rfl, tc_pos m, tc_le m, by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith⟩

noncomputable def T (m : ℕ) (x : ℝ) : ℝ := ser (tc m) x

lemma T_far (x ε : ℝ) (hε : 0 < ε) : ∃ m0 : ℕ, ∀ m, m0 ≤ m → |T m x - 1| ≤ ε := by
  obtain ⟨m0, hm0⟩ := near_one x ε hε
  refine ⟨m0, fun m hm => (ser_near (tc_good m) x).trans (hm0 _ ?_ (tc_good m).one_le)⟩
  have hm' : (m0 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma tc0 (j : ℕ) : tc 0 j = 1 / ((2 * j + 1).factorial : ℝ) := by
  induction j with
  | zero => simp [tc]
  | succ j ih =>
    have e : tc 0 (j + 1) = tc 0 j /
        ((2 * ((0 : ℕ) : ℝ) + 2 * (j : ℝ) + 2) * (2 * ((0 : ℕ) : ℝ) + 2 * (j : ℝ) + 3)) := rfl
    rw [e, ih, show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1 + 1),
      Nat.factorial_succ (2 * j + 1)]
    push_cast
    have : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma T0 (x : ℝ) : x * T 0 x = Real.sin x := by
  rw [T, ser, ← tsum_mul_left]
  have := (Real.hasSum_sin x).tsum_eq
  rw [← this]
  congr 1
  funext j
  rw [term, tc0, neg_pow, ← pow_mul]
  ring

/-- `c m = (2m+2)(2m+3)` -/
noncomputable def cc (m : ℕ) : ℝ := (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3)

lemma cc_pos (m : ℕ) : 0 < cc m := by unfold cc; positivity

lemma tc_rel (m j : ℕ) : tc m (j + 1) * cc m = tc (m + 1) j := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  induction j with
  | zero => simp only [tc, cc]; push_cast; field_simp; ring
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e1 : tc m (j + 1 + 1) = tc m (j + 1) /
        ((2 * (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 2) * (2 * (m : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) + 3)) := rfl
    have e2 : tc (m + 1) (j + 1) = tc (m + 1) j /
        ((2 * ((m + 1 : ℕ) : ℝ) + 2 * (j : ℝ) + 2) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * (j : ℝ) + 3)) := rfl
    rw [e1, e2, ← ih]
    push_cast
    field_simp
    ring

lemma T_rel (m : ℕ) (x : ℝ) : cc m * (1 - T m x) = x ^ 2 * T (m + 1) x := by
  rw [T, T, ser_split (tc_good m), ser, ← tsum_mul_left]
  have : cc m * (1 - (1 + ∑' j, term (tc m) x (j + 1))) = ∑' j, cc m * (-term (tc m) x (j + 1)) := by
    rw [tsum_mul_left, tsum_neg]; ring
  rw [this]
  congr 1
  funext j
  rw [term, term, ← tc_rel m j]
  ring



/-! generic limit machinery -/

noncomputable def g (c z u : ℝ) : ℝ := c + z / u

noncomputable def phat (c z : ℝ) : Option ℝ → Option ℝ
  | some t => if t = 0 then none else some (c + z / t)
  | none => some c

noncomputable def ahat (α β : ℝ) : Option ℝ → Option ℝ
  | some t => some (α + β * t)
  | none => none

noncomputable def proj (p q : ℝ) : Option ℝ := if q = 0 then none else some (p / q)

lemma proj_smul (μ p q : ℝ) (hμ : μ ≠ 0) : proj (μ * p) (μ * q) = proj p q := by
  unfold proj
  by_cases hq : q = 0
  · simp [hq]
  · simp only [hq, mul_eq_zero, hμ, or_self, if_false]
    congr 1
    field_simp

lemma phat_proj (c z p q : ℝ) (hz : z ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    phat c z (proj p q) = proj (c * p + z * q) p ∧ (c * p + z * q ≠ 0 ∨ p ≠ 0) := by
  constructor
  · unfold proj
    by_cases hq : q = 0
    · have hp : p ≠ 0 := by tauto
      simp only [hq, if_true, phat, hp, if_false, mul_zero, add_zero]
      congr 1
      field_simp
    · by_cases hp : p = 0
      · simp [hq, hp, phat]
      · have : p / q ≠ 0 := div_ne_zero hp hq
        simp only [hq, if_false, phat, this, hp]
        congr 1
        field_simp
  · by_cases hp : p = 0
    · left
      have hq : q ≠ 0 := by tauto
      simp [hp, hz, hq]
    · right; exact hp

lemma ahat_proj (α β p q : ℝ) (hβ : β ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ahat α β (proj p q) = proj (α * q + β * p) q ∧ (α * q + β * p ≠ 0 ∨ q ≠ 0) := by
  constructor
  · unfold proj
    by_cases hq : q = 0
    · simp [hq, ahat]
    · simp only [hq, if_false, ahat]
      congr 1
      field_simp
  · by_cases hq : q = 0
    · left
      have hp : p ≠ 0 := by tauto
      simp [hq, hβ, hp]
    · right; exact hq

def Conv (u : ℕ → ℝ) : Option ℝ → Prop
  | some t => Tendsto u atTop (𝓝 t) ∧ ∀ᶠ n in atTop, u n ≠ t
  | none => Tendsto (fun n => |u n|) atTop atTop

lemma Conv_g (c z : ℝ) (hz : z ≠ 0) (u : ℕ → ℝ) (τ : Option ℝ) (h : Conv u τ) :
    Conv (fun n => g c z (u n)) (phat c z τ) := by
  cases τ with
  | none =>
    have h' : Tendsto (fun n => |u n|) atTop atTop := h
    have h0 : Tendsto (fun n => z / u n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      show Tendsto (fun n => |z / u n|) atTop (𝓝 0)
      have : (fun n => |z / u n|) = fun n => |z| / |u n| := by funext n; rw [abs_div]
      rw [this]
      exact tendsto_const_nhds.div_atTop h'
    refine ⟨?_, ?_⟩
    · have := h0.const_add c
      simpa [g] using this
    · filter_upwards [h'.eventually_gt_atTop 0] with n hn
      have hu : u n ≠ 0 := abs_pos.1 hn
      have : z / u n ≠ 0 := div_ne_zero hz hu
      simp [g, this]
  | some t =>
    obtain ⟨h1, h2⟩ : Tendsto u atTop (𝓝 t) ∧ ∀ᶠ n in atTop, u n ≠ t := h
    by_cases ht : t = 0
    · subst ht
      have e : phat c z (some 0) = none := by simp [phat]
      rw [e]
      show Tendsto (fun n => |g c z (u n)|) atTop atTop
      have hw : Tendsto (fun n => |u n|) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using h1.abs, ?_⟩
        filter_upwards [h2] with n hn
        exact abs_pos.2 hn
      have hinv : Tendsto (fun n => |u n|⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hw
      have h3 : Tendsto (fun n => |z| * |u n|⁻¹) atTop atTop :=
        hinv.const_mul_atTop (abs_pos.2 hz)
      have h4 : Tendsto (fun n => |z| * |u n|⁻¹ - |c|) atTop atTop :=
        tendsto_atTop_add_const_right _ _ h3
      refine tendsto_atTop_mono (fun n => ?_) h4
      have e1 : |z| * |u n|⁻¹ = |z / u n| := by rw [abs_div, div_eq_mul_inv]
      rw [e1]
      have := abs_sub_abs_le_abs_sub (z / u n) (-c)
      rw [abs_neg, sub_neg_eq_add] at this
      simpa [g, add_comm] using this
    · have e : phat c z (some t) = some (c + z / t) := by simp [phat, ht]
      rw [e]
      refine ⟨?_, ?_⟩
      · exact (tendsto_const_nhds.div h1 ht).const_add c
      · filter_upwards [h2, h1.eventually_ne ht] with n hn hn0
        intro hh
        have h5 : z / u n = z / t := by simpa [g] using hh
        rw [div_eq_div_iff hn0 ht] at h5
        exact hn (mul_left_cancel₀ hz h5).symm

lemma Conv_aff (α β : ℝ) (hβ : β ≠ 0) (u : ℕ → ℝ) (τ : Option ℝ) (h : Conv u τ) :
    Conv (fun n => α + β * u n) (ahat α β τ) := by
  cases τ with
  | none =>
    have h' : Tendsto (fun n => |u n|) atTop atTop := h
    show Tendsto (fun n => |α + β * u n|) atTop atTop
    have h3 : Tendsto (fun n => |β| * |u n|) atTop atTop := h'.const_mul_atTop (abs_pos.2 hβ)
    have h4 : Tendsto (fun n => |β| * |u n| - |α|) atTop atTop :=
      tendsto_atTop_add_const_right _ _ h3
    refine tendsto_atTop_mono (fun n => ?_) h4
    have := abs_sub_abs_le_abs_sub (β * u n) (-α)
    rw [abs_neg, sub_neg_eq_add, abs_mul] at this
    simpa [add_comm] using this
  | some t =>
    obtain ⟨h1, h2⟩ : Tendsto u atTop (𝓝 t) ∧ ∀ᶠ n in atTop, u n ≠ t := h
    refine ⟨(h1.const_mul β).const_add α, ?_⟩
    filter_upwards [h2] with n hn hh
    have : β * u n = β * t := by linarith
    exact hn (mul_left_cancel₀ hβ this)

lemma Conv_shift (u : ℕ → ℝ) (τ : Option ℝ) (h : Conv (fun n => u (n + 1)) τ) : Conv u τ := by
  cases τ with
  | none =>
    have h' : Tendsto (fun n => |u (n + 1)|) atTop atTop := h
    exact (tendsto_add_atTop_iff_nat (f := fun n => |u n|) 1).1 h'
  | some t =>
    obtain ⟨h1, h2⟩ : Tendsto (fun n => u (n + 1)) atTop (𝓝 t) ∧ ∀ᶠ n in atTop, u (n + 1) ≠ t := h
    refine ⟨(tendsto_add_atTop_iff_nat 1).1 h1, ?_⟩
    rw [eventually_atTop] at h2 ⊢
    obtain ⟨N, hN⟩ := h2
    refine ⟨N + 1, fun n hn => ?_⟩
    have := hN (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this

/-- truncations of a continued fraction given by blocks `E k`, cut by the value 0 -/
noncomputable def tr (E : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => E k (tr E n (k + 1))

lemma descent (E : ℕ → ℝ → ℝ) (Eh : ℕ → Option ℝ → Option ℝ)
    (hE : ∀ k u τ, Conv u τ → Conv (fun n => E k (u n)) (Eh k τ))
    (τ : ℕ → Option ℝ) (hτ : ∀ k, Eh k (τ (k + 1)) = τ k) (K : ℕ)
    (h0 : Conv (fun n => tr E n K) (τ K)) : Conv (fun n => tr E n 0) (τ 0) := by
  have key : ∀ j, j ≤ K → Conv (fun n => tr E n (K - j)) (τ (K - j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have e : K - j = (K - (j + 1)) + 1 := by omega
      rw [e] at h1
      have h2 := hE (K - (j + 1)) _ _ h1
      rw [hτ] at h2
      exact Conv_shift _ _ h2
  simpa using key K le_rfl

lemma far (E : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (r : ℝ) (K0 : ℕ)
    (h1 : ∀ k, K0 ≤ k → |E k 0 - t k| ≤ r)
    (h2 : ∀ k, K0 ≤ k → ∀ u, |u - t (k + 1)| ≤ r → |E k u - t k| ≤ |u - t (k + 1)| / 2)
    (h3 : ∀ k, K0 ≤ k → ∀ u, (u = 0 ∨ |u - t (k + 1)| ≤ r) → u ≠ t (k + 1) → E k u ≠ t k)
    (h4 : ∀ k, K0 ≤ k → t k ≠ 0) :
    Conv (fun n => tr E n K0) (some (t K0)) := by
  have key : ∀ n k, K0 ≤ k → |tr E (n + 1) k - t k| ≤ r * (1 / 2) ^ n ∧ tr E (n + 1) k ≠ t k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      refine ⟨by simpa [tr] using h1 k hk, ?_⟩
      exact h3 k hk 0 (Or.inl rfl) (h4 (k + 1) (by omega)).symm
    | succ n ih =>
      intro k hk
      obtain ⟨a1, a2⟩ := ih (k + 1) (by omega)
      have hr : 0 ≤ r := (abs_nonneg _).trans (h1 k hk)
      have hle : r * (1 / 2) ^ n ≤ r := by
        have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have a3 := h2 k hk _ (a1.trans hle)
      refine ⟨?_, h3 k hk _ (Or.inr (a1.trans hle)) a2⟩
      show |E k (tr E (n + 1) (k + 1)) - t k| ≤ r * (1 / 2) ^ (n + 1)
      rw [pow_succ]
      linarith
  apply Conv_shift
  refine ⟨?_, Filter.Eventually.of_forall (fun n => (key n K0 le_rfl).2)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).const_mul r
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact (key n K0 le_rfl).1



/-! helpers for one step -/

lemma g_zero (c z : ℝ) : g c z 0 = c := by simp [g]

lemma g_sub (c z p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    g c z p - g c z q = z * (q - p) / (p * q) := by
  unfold g; field_simp; ring

lemma g_half (c z p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hz : 2 * |z| ≤ p * q) :
    |g c z p - g c z q| ≤ |p - q| / 2 := by
  rw [g_sub c z p q hp.ne' hq.ne', abs_div, abs_mul, abs_of_pos (mul_pos hp hq), abs_sub_comm q p,
    div_le_iff₀ (mul_pos hp hq)]
  have := abs_nonneg (p - q)
  nlinarith

lemma g_inj (c z p q : ℝ) (hz : z ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (h : g c z p = g c z q) :
    p = q := by
  have h5 : z / p = z / q := by simpa [g] using h
  rw [div_eq_div_iff hp hq] at h5
  exact (mul_left_cancel₀ hz h5).symm

lemma phat_some (c z u : ℝ) (hu : u ≠ 0) : phat c z (some u) = some (g c z u) := by
  simp [phat, hu, g]

lemma proj_some (p q : ℝ) (hq : q ≠ 0) : proj p q = some (p / q) := by simp [proj, hq]

lemma cc_ge (k : ℕ) : (k : ℝ) ≤ cc k := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold cc; nlinarith

lemma cc_mono (k : ℕ) : cc k ≤ cc (k + 1) := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold cc; push_cast; nlinarith

lemma T_pair (x : ℝ) (m : ℕ) : T m x ≠ 0 ∨ T (m + 1) x ≠ 0 := by
  by_contra hc
  push Not at hc
  have r := T_rel m x
  rw [hc.1, hc.2] at r
  have := cc_pos m
  nlinarith

/-- a level from which the sine tails are within `ε` of 1 and the index is at least `B` -/
lemma T_level (x ε B : ℝ) (hε : 0 < ε) :
    ∃ K0 : ℕ, ∀ k, K0 ≤ k → B ≤ (k : ℝ) ∧ ∀ j, |T (k + j) x - 1| ≤ ε := by
  obtain ⟨m0, hm0⟩ := T_far x ε hε
  refine ⟨max m0 ⌈B⌉₊, fun k hk => ⟨?_, fun j => hm0 _ (by omega)⟩⟩
  have h1 : (⌈B⌉₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right m0 ⌈B⌉₊).trans hk
  exact (Nat.le_ceil B).trans h1

/-! expansion 2 -/

noncomputable def E2 (x : ℝ) (k : ℕ) (u : ℝ) : ℝ := g (cc k - x ^ 2) (cc k * x ^ 2) u

lemma G2_tr (x : ℝ) (n k : ℕ) : G2 n k x = tr (E2 x) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [G2, tr, E2, g, cc, ih]

noncomputable def tau2 (x : ℝ) (k : ℕ) : Option ℝ := proj (cc k * T k x) (T (k + 1) x)

lemma tau2_step (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    phat (cc k - x ^ 2) (cc k * x ^ 2) (tau2 x (k + 1)) = tau2 x k := by
  have hc' := cc_pos (k + 1)
  have hc := cc_pos k
  have hpq : cc (k + 1) * T (k + 1) x ≠ 0 ∨ T (k + 1 + 1) x ≠ 0 := by
    rcases T_pair x (k + 1) with h | h
    · left; exact mul_ne_zero hc'.ne' h
    · right; exact h
  have hz : cc k * x ^ 2 ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero 2 hx)
  rw [tau2, (phat_proj _ _ _ _ hz hpq).1, tau2,
    ← proj_smul (cc (k + 1)) (cc k * T k x) (T (k + 1) x) hc'.ne']
  congr 1
  have R0 := T_rel k x
  have R1 := T_rel (k + 1) x
  linear_combination (-cc k) * R1 + cc (k + 1) * R0

lemma E2_conv (x : ℝ) (hx : x ≠ 0) (k : ℕ) (u : ℕ → ℝ) (τ : Option ℝ) (h : Conv u τ) :
    Conv (fun n => E2 x k (u n)) (phat (cc k - x ^ 2) (cc k * x ^ 2) τ) :=
  Conv_g _ _ (mul_ne_zero (cc_pos k).ne' (pow_ne_zero 2 hx)) u τ h

noncomputable def t2 (x : ℝ) (k : ℕ) : ℝ := cc k * T k x / T (k + 1) x

lemma far2 (x : ℝ) (hx : x ≠ 0) : ∃ K0 : ℕ, Conv (fun n => tr (E2 x) n K0) (tau2 x K0) := by
  obtain ⟨K0, hK⟩ := T_level x (1 / 2) (27 * x ^ 2 + 3) (by norm_num)
  refine ⟨K0, ?_⟩
  have hx2 : 0 < x ^ 2 := by positivity
  -- facts at a far level
  have facts : ∀ k, K0 ≤ k →
      (1 / 2 ≤ T (k + 1) x ∧ T (k + 1) x ≤ 3 / 2) ∧ (1 / 2 ≤ T (k + 2) x ∧ T (k + 2) x ≤ 3 / 2) ∧
      27 * x ^ 2 + 3 ≤ cc k ∧ tau2 x k = some (t2 x k) ∧
      0 < t2 x k - (cc k - x ^ 2) ∧ t2 x k - (cc k - x ^ 2) ≤ 3 * x ^ 2 ∧ cc k / 3 ≤ t2 x k := by
    intro k hk
    obtain ⟨hB, hT⟩ := hK k hk
    have a0 := abs_le.1 (hT 0)
    have a1 := abs_le.1 (hT 1)
    have a2 := abs_le.1 (hT 2)
    have hc := cc_pos k
    have hcm := cc_mono k
    have R0 := T_rel k x
    have R1 := T_rel (k + 1) x
    have hT1 : 0 < T (k + 1) x := by linarith
    have hT2 : 0 < T (k + 2) x := by linarith
    have e : t2 x k - (cc k - x ^ 2) = cc k * (x ^ 2 * T (k + 2) x) / (cc (k + 1) * T (k + 1) x) := by
      rw [t2, ← R1]
      have hc' := cc_pos (k + 1)
      field_simp
      linear_combination (-1 : ℝ) * R0
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, (hB.trans (cc_ge k)), ?_, ?_, ?_, ?_⟩
    · rw [tau2, proj_some _ _ hT1.ne', t2]
    · rw [e]; have := cc_pos (k + 1); positivity
    · rw [e, div_le_iff₀ (mul_pos (cc_pos (k + 1)) hT1)]
      have h1 : cc k * (x ^ 2 * T (k + 2) x) ≤ cc (k + 1) * (x ^ 2 * (3 / 2)) :=
        mul_le_mul hcm (mul_le_mul_of_nonneg_left (by linarith) hx2.le) (by positivity) (cc_pos (k + 1)).le
      have h2 : cc (k + 1) * (x ^ 2 * (3 / 2)) ≤ 3 * x ^ 2 * (cc (k + 1) * T (k + 1) x) := by
        have := cc_pos (k + 1)
        nlinarith [mul_pos this hx2]
      linarith
    · have h3 : t2 x k = cc k / T (k + 1) x - x ^ 2 := by
        rw [t2]; field_simp; linear_combination (-1 : ℝ) * R0
      rw [h3]
      have : cc k / (3 / 2) ≤ cc k / T (k + 1) x :=
        div_le_div_of_nonneg_left hc.le hT1 (by linarith)
      have h4 : cc k / (3 / 2) = 2 * (cc k / 3) := by ring
      linarith [hB, cc_ge k]
  have tail : ∀ k, K0 ≤ k → E2 x k (t2 x (k + 1)) = t2 x k := by
    intro k hk
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hpos : 0 < t2 x (k + 1) := by have := cc_pos (k + 1); linarith [((fo.2.2).2.2).2.2]
    have h1 := tau2_step x hx k
    rw [(fo.2.2).2.1, (fz.2.2).2.1, phat_some _ _ _ hpos.ne'] at h1
    exact Option.some.inj h1
  have hfar := far (E2 x) (t2 x) (3 * x ^ 2 + 1) K0 ?_ ?_ ?_ ?_
  · rw [((facts K0 le_rfl).2.2).2.1]; exact hfar
  · intro k hk
    have fz := facts k hk
    rw [E2, g_zero, abs_sub_comm, abs_of_pos ((fz.2.2).2.2).1]
    linarith [((fz.2.2).2.2).2.1]
  · intro k hk u hu
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hc1 := cc_pos (k + 1)
    have hcm := cc_mono k
    have hpos : 0 < t2 x (k + 1) := by linarith [((fo.2.2).2.2).2.2]
    have hu' := abs_le.1 hu
    have hupos : 6 * x ^ 2 ≤ u := by linarith [((fo.2.2).2.2).2.2, fo.2.2.1]
    have hu0 : 0 < u := by linarith
    rw [← tail k hk, E2]
    apply g_half _ _ _ _ hu0 hpos
    rw [abs_of_pos (mul_pos (cc_pos k) hx2)]
    have h1 : 6 * x ^ 2 * (cc (k + 1) / 3) ≤ u * t2 x (k + 1) :=
      mul_le_mul hupos ((fo.2.2).2.2).2.2 (by positivity) hu0.le
    nlinarith [mul_le_mul_of_nonneg_right hcm hx2.le]
  · intro k hk u hu hne
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hc1 := cc_pos (k + 1)
    have hpos : 0 < t2 x (k + 1) := by linarith [((fo.2.2).2.2).2.2]
    rcases hu with rfl | hu
    · rw [E2, g_zero]; linarith [((fz.2.2).2.2).1]
    · have hu' := abs_le.1 hu
      have hu0 : 0 < u := by nlinarith [((fo.2.2).2.2).2.2, fo.2.2.1]
      rw [← tail k hk]
      intro hh
      exact hne (g_inj _ _ _ _ (mul_ne_zero (cc_pos k).ne' (pow_ne_zero 2 hx)) hu0.ne' hpos.ne' hh)
  · intro k hk
    have fz := facts k hk
    have := cc_pos k
    linarith [((fz.2.2).2.2).2.2]

lemma conv2 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => G2 n 0 x) (tau2 x 0) := by
  obtain ⟨K0, h0⟩ := far2 x hx
  have := descent (E2 x) (fun k => phat (cc k - x ^ 2) (cc k * x ^ 2)) (E2_conv x hx) (tau2 x)
    (tau2_step x hx) K0 h0
  simpa [G2_tr] using this

lemma fin2 (x : ℝ) (hx : x ≠ 0) :
    Conv (fun n => 1 + x / (1 - x + x ^ 2 / G2 n 0 x)) (proj 1 (1 - Real.sin x)) := by
  have h1 := Conv_g 1 x hx _ _ (Conv_g (1 - x) (x ^ 2) (pow_ne_zero 2 hx) _ _ (conv2 x hx))
  have hpq : cc 0 * T 0 x ≠ 0 ∨ T (0 + 1) x ≠ 0 := by
    rcases T_pair x 0 with h | h
    · left; exact mul_ne_zero (cc_pos 0).ne' h
    · right; exact h
  have s1 := phat_proj (1 - x) (x ^ 2) _ _ (pow_ne_zero 2 hx) hpq
  have s2 := phat_proj 1 x _ _ hx s1.2
  rw [tau2, s1.1, s2.1] at h1
  have R0 := T_rel 0 x
  have S := T0 x
  have hc : cc 0 = 6 := by unfold cc; norm_num
  rw [hc] at R0
  have e : proj (1 * ((1 - x) * (cc 0 * T 0 x) + x ^ 2 * T (0 + 1) x) + x * (cc 0 * T 0 x))
      ((1 - x) * (cc 0 * T 0 x) + x ^ 2 * T (0 + 1) x) = proj 1 (1 - Real.sin x) := by
    rw [← proj_smul 6 1 (1 - Real.sin x) (by norm_num), hc, ← S]
    congr 1
    · linear_combination (-1 : ℝ) * R0
    · linear_combination (-1 : ℝ) * R0
  rw [e] at h1
  exact h1



/-! expansion 6 -/

lemma h_level (y ε B : ℝ) (hε : 0 < ε) :
    ∃ K0 : ℕ, ∀ k, K0 ≤ k → B ≤ (k : ℝ) ∧ ∀ j, |h (k + j) y - 1| ≤ ε := by
  obtain ⟨m0, hm0⟩ := h_far y ε hε
  refine ⟨max m0 ⌈B⌉₊, fun k hk => ⟨?_, fun j => hm0 _ (by omega)⟩⟩
  have h1 : (⌈B⌉₊ : ℝ) ≤ k := by exact_mod_cast (le_max_right m0 ⌈B⌉₊).trans hk
  exact (Nat.le_ceil B).trans h1

noncomputable def E6 (x : ℝ) (k : ℕ) (u : ℝ) : ℝ := g (4 * (k : ℝ) + 2) (-(x ^ 2)) u

lemma U6_tr (x : ℝ) (n k : ℕ) : U6 n k x = tr (E6 x) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [U6, tr, E6, g, ih]; ring

noncomputable def tau6 (x : ℝ) (k : ℕ) : Option ℝ :=
  proj (2 * (2 * (k : ℝ) + 1) * h k (x / 2)) (h (k + 1) (x / 2))

lemma tau6_step (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    phat (4 * (k : ℝ) + 2) (-(x ^ 2)) (tau6 x (k + 1)) = tau6 x k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpq : 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * h (k + 1) (x / 2) ≠ 0 ∨ h (k + 1 + 1) (x / 2) ≠ 0 := by
    rcases h_pair (x / 2) (k + 1) with h' | h'
    · left; exact mul_ne_zero (by positivity) h'
    · right; exact h'
  have hz : -(x ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hx)
  have hμ : 2 * (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  rw [tau6, (phat_proj _ _ _ _ hz hpq).1, tau6,
    ← proj_smul (2 * (2 * (k : ℝ) + 3)) (2 * (2 * (k : ℝ) + 1) * h k (x / 2)) (h (k + 1) (x / 2)) hμ]
  have R := h_rel k (x / 2)
  congr 1
  · push_cast
    linear_combination (-4 : ℝ) * R
  · push_cast
    ring

lemma E6_conv (x : ℝ) (hx : x ≠ 0) (k : ℕ) (u : ℕ → ℝ) (τ : Option ℝ) (hc : Conv u τ) :
    Conv (fun n => E6 x k (u n)) (phat (4 * (k : ℝ) + 2) (-(x ^ 2)) τ) :=
  Conv_g _ _ (neg_ne_zero.2 (pow_ne_zero 2 hx)) u τ hc

noncomputable def t6 (x : ℝ) (k : ℕ) : ℝ := 2 * (2 * (k : ℝ) + 1) * h k (x / 2) / h (k + 1) (x / 2)

lemma far6 (x : ℝ) (hx : x ≠ 0) : ∃ K0 : ℕ, Conv (fun n => tr (E6 x) n K0) (tau6 x K0) := by
  obtain ⟨K0, hK⟩ := h_level (x / 2) (1 / 2) (x ^ 2) (by norm_num)
  refine ⟨K0, ?_⟩
  have hx2 : 0 < x ^ 2 := by positivity
  have facts : ∀ k, K0 ≤ k → x ^ 2 ≤ (k : ℝ) ∧ tau6 x k = some (t6 x k) ∧
      4 * (k : ℝ) + 1 ≤ t6 x k ∧ t6 x k < 4 * (k : ℝ) + 2 := by
    intro k hk
    obtain ⟨hB, hT⟩ := hK k hk
    have a1 := abs_le.1 (hT 1)
    have a2 := abs_le.1 (hT 2)
    have R := h_rel k (x / 2)
    have hT1 : 0 < h (k + 1) (x / 2) := by linarith
    have hT2 : 0 < h (k + 2) (x / 2) := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : t6 x k - (4 * (k : ℝ) + 2) =
        -(x ^ 2 / 2 * h (k + 2) (x / 2) / ((2 * (k : ℝ) + 3) * h (k + 1) (x / 2))) := by
      rw [t6]
      field_simp
      linear_combination (4 : ℝ) * R
    have hw : 0 < x ^ 2 / 2 * h (k + 2) (x / 2) / ((2 * (k : ℝ) + 3) * h (k + 1) (x / 2)) := by
      positivity
    have hw1 : x ^ 2 / 2 * h (k + 2) (x / 2) / ((2 * (k : ℝ) + 3) * h (k + 1) (x / 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    refine ⟨hB, ?_, by linarith, by linarith⟩
    rw [tau6, proj_some _ _ hT1.ne', t6]
  have tail : ∀ k, K0 ≤ k → E6 x k (t6 x (k + 1)) = t6 x k := by
    intro k hk
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpos : 0 < t6 x (k + 1) := by have := fo.2.2.1; push_cast at this; linarith
    have h1 := tau6_step x hx k
    rw [fo.2.1, fz.2.1, phat_some _ _ _ hpos.ne'] at h1
    exact Option.some.inj h1
  have hfar := far (E6 x) (t6 x) 1 K0 ?_ ?_ ?_ ?_
  · rw [(facts K0 le_rfl).2.1]; exact hfar
  · intro k hk
    have fz := facts k hk
    rw [E6, g_zero, abs_le]
    constructor <;> linarith [fz.2.2.1, fz.2.2.2]
  · intro k hk u hu
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have b1 : 4 * (k : ℝ) + 5 ≤ t6 x (k + 1) := by
      have := fo.2.2.1
      push_cast at this
      linarith
    have hpos : 0 < t6 x (k + 1) := by linarith
    have hu' := abs_le.1 hu
    have hu0 : 0 < u := by linarith
    rw [← tail k hk, E6]
    apply g_half _ _ _ _ hu0 hpos
    rw [abs_neg, abs_of_pos hx2]
    have : (4 * (k : ℝ) + 4) * (4 * (k : ℝ) + 5) ≤ u * t6 x (k + 1) :=
      mul_le_mul (by linarith) b1 (by positivity) hu0.le
    nlinarith [fz.1]
  · intro k hk u hu hne
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have b1 : 4 * (k : ℝ) + 5 ≤ t6 x (k + 1) := by
      have := fo.2.2.1
      push_cast at this
      linarith
    have hpos : 0 < t6 x (k + 1) := by linarith
    rcases hu with rfl | hu
    · rw [E6, g_zero]; linarith [fz.2.2.2]
    · have hu' := abs_le.1 hu
      have hu0 : 0 < u := by linarith
      rw [← tail k hk]
      intro hh
      exact hne (g_inj _ _ _ _ (neg_ne_zero.2 (pow_ne_zero 2 hx)) hu0.ne' hpos.ne' hh)
  · intro k hk
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [fz.2.2.1]

lemma conv6 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => U6 n 0 x) (tau6 x 0) := by
  obtain ⟨K0, h0⟩ := far6 x hx
  have := descent (E6 x) (fun k => phat (4 * (k : ℝ) + 2) (-(x ^ 2))) (E6_conv x hx) (tau6 x)
    (tau6_step x hx) K0 h0
  simpa [U6_tr] using this

/-- the common end value of expansions 1 and 6 -/
noncomputable def endv (x : ℝ) : Option ℝ :=
  proj (Real.cos (x / 2) + Real.sin (x / 2)) (Real.cos (x / 2) - Real.sin (x / 2))

lemma fin6 (x : ℝ) (hx : x ≠ 0) :
    Conv (fun n => 1 + 2 * x / (U6 n 0 x - x)) (endv x) := by
  have h1 := Conv_g 1 (2 * x) (mul_ne_zero two_ne_zero hx) _ _
    (Conv_aff (-x) 1 one_ne_zero _ _ (conv6 x hx))
  have hpq : 2 * (2 * ((0 : ℕ) : ℝ) + 1) * h 0 (x / 2) ≠ 0 ∨ h (0 + 1) (x / 2) ≠ 0 := by
    rcases h_pair (x / 2) 0 with h' | h'
    · left; exact mul_ne_zero (by norm_num) h'
    · right; exact h'
  have s1 := ahat_proj (-x) 1 _ _ one_ne_zero hpq
  have s2 := phat_proj 1 (2 * x) _ _ (mul_ne_zero two_ne_zero hx) s1.2
  rw [tau6, s1.1, s2.1] at h1
  have C := h0 (x / 2)
  have S := h1' (x / 2)
  have e : proj (1 * (-x * h (0 + 1) (x / 2) + 1 * (2 * (2 * ((0 : ℕ) : ℝ) + 1) * h 0 (x / 2))) +
      2 * x * h (0 + 1) (x / 2))
      (-x * h (0 + 1) (x / 2) + 1 * (2 * (2 * ((0 : ℕ) : ℝ) + 1) * h 0 (x / 2))) = endv x := by
    rw [endv, ← C, ← S, ← proj_smul 2 (h 0 (x / 2) + x / 2 * h 1 (x / 2))
      (h 0 (x / 2) - x / 2 * h 1 (x / 2)) (by norm_num)]
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [e] at h1
  have e2 : (fun n => g 1 (2 * x) (-x + 1 * U6 n 0 x)) = fun n => 1 + 2 * x / (U6 n 0 x - x) := by
    funext n
    unfold g
    rw [show -x + 1 * U6 n 0 x = U6 n 0 x - x by ring]
  rw [e2] at h1
  exact h1



/-! expansion 3 -/

/-- `d k = 2k(2k+1)`, the value `c (k-1)` -/
noncomputable def dd (k : ℕ) : ℝ := 2 * (k : ℝ) * (2 * (k : ℝ) + 1)

lemma dd_eq (k : ℕ) : dd k = cc k - (8 * (k : ℝ) + 6) := by unfold dd cc; ring

lemma dd_succ (k : ℕ) : dd (k + 1) = cc k := by unfold dd cc; push_cast; ring

noncomputable def E3 (x : ℝ) (k : ℕ) (u : ℝ) : ℝ := g (8 * (k : ℝ) + 6) (-(x ^ 2)) (g 1 (cc k) u)

lemma G3_tr (x : ℝ) (n k : ℕ) : G3 n k x = tr (E3 x) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [G3, tr, E3, g, cc, ih]; ring

noncomputable def tau3 (x : ℝ) (k : ℕ) : Option ℝ :=
  proj (cc k * T k x - dd k * T (k + 1) x) (T (k + 1) x)

noncomputable def Eh3 (x : ℝ) (k : ℕ) (τ : Option ℝ) : Option ℝ :=
  phat (8 * (k : ℝ) + 6) (-(x ^ 2)) (phat 1 (cc k) τ)

lemma tau3_step (x : ℝ) (hx : x ≠ 0) (k : ℕ) : Eh3 x k (tau3 x (k + 1)) = tau3 x k := by
  have hc' := cc_pos (k + 1)
  have hc := cc_pos k
  have R0 := T_rel k x
  have R1 := T_rel (k + 1) x
  have hpq : cc (k + 1) * T (k + 1) x - dd (k + 1) * T (k + 1 + 1) x ≠ 0 ∨ T (k + 1 + 1) x ≠ 0 := by
    by_cases h' : T (k + 1 + 1) x = 0
    · left
      rw [h', mul_zero] at R1
      rw [h', mul_zero, sub_zero]
      have : T (k + 1) x = 1 := by
        rcases mul_eq_zero.1 R1 with r | r
        · exact absurd r hc'.ne'
        · linarith
      rw [this, mul_one]; exact hc'.ne'
    · right; exact h'
  have hz : -(x ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hx)
  have s1 := phat_proj 1 (cc k) _ _ hc.ne' hpq
  have s2 := phat_proj (8 * (k : ℝ) + 6) (-(x ^ 2)) _ _ hz s1.2
  rw [Eh3, tau3, s1.1, s2.1, tau3,
    ← proj_smul (cc (k + 1)) (cc k * T k x - dd k * T (k + 1) x) (T (k + 1) x) hc'.ne']
  rw [dd_succ, dd_eq]
  congr 1
  · linear_combination (-cc k) * R1 + cc (k + 1) * R0
  · ring

lemma E3_conv (x : ℝ) (hx : x ≠ 0) (k : ℕ) (u : ℕ → ℝ) (τ : Option ℝ) (hc : Conv u τ) :
    Conv (fun n => E3 x k (u n)) (Eh3 x k τ) :=
  Conv_g _ _ (neg_ne_zero.2 (pow_ne_zero 2 hx)) _ _ (Conv_g _ _ (cc_pos k).ne' u τ hc)

noncomputable def t3 (x : ℝ) (k : ℕ) : ℝ := (cc k * T k x - dd k * T (k + 1) x) / T (k + 1) x

lemma E3_pos (x : ℝ) (k : ℕ) (u : ℝ) (hu : 0 < u) :
    E3 x k u = 8 * (k : ℝ) + 6 - x ^ 2 * u / (u + cc k) := by
  have := cc_pos k
  unfold E3 g
  field_simp
  ring

lemma far3 (x : ℝ) (hx : x ≠ 0) : ∃ K0 : ℕ, Conv (fun n => tr (E3 x) n K0) (tau3 x K0) := by
  obtain ⟨K0, hK⟩ := T_level x (1 / 2) (2 * x ^ 2) (by norm_num)
  refine ⟨K0, ?_⟩
  have hx2 : 0 < x ^ 2 := by positivity
  have facts : ∀ k, K0 ≤ k → 2 * x ^ 2 ≤ (k : ℝ) ∧ tau3 x k = some (t3 x k) ∧
      0 < t3 x k - (8 * (k : ℝ) + 6 - x ^ 2) ∧ t3 x k - (8 * (k : ℝ) + 6 - x ^ 2) ≤ 3 * x ^ 2 := by
    intro k hk
    obtain ⟨hB, hT⟩ := hK k hk
    have a1 := abs_le.1 (hT 1)
    have a2 := abs_le.1 (hT 2)
    have hc := cc_pos k
    have hc' := cc_pos (k + 1)
    have hcm := cc_mono k
    have R0 := T_rel k x
    have R1 := T_rel (k + 1) x
    have hT1 : 0 < T (k + 1) x := by linarith
    have hT2 : 0 < T (k + 2) x := by linarith
    have e : t3 x k - (8 * (k : ℝ) + 6 - x ^ 2) =
        cc k * (x ^ 2 * T (k + 2) x) / (cc (k + 1) * T (k + 1) x) := by
      rw [t3, dd_eq, ← R1]
      field_simp
      linear_combination (-1 : ℝ) * R0
    refine ⟨hB, ?_, ?_, ?_⟩
    · rw [tau3, proj_some _ _ hT1.ne', t3]
    · rw [e]; positivity
    · rw [e, div_le_iff₀ (mul_pos hc' hT1)]
      have h1 : cc k * (x ^ 2 * T (k + 2) x) ≤ cc (k + 1) * (x ^ 2 * (3 / 2)) :=
        mul_le_mul hcm (mul_le_mul_of_nonneg_left (by linarith) hx2.le) (by positivity) hc'.le
      have h2 : cc (k + 1) * (x ^ 2 * (3 / 2)) ≤ 3 * x ^ 2 * (cc (k + 1) * T (k + 1) x) := by
        nlinarith [mul_pos hc' hx2]
      linarith
  have tpos : ∀ k, K0 ≤ k → 8 * (k : ℝ) + 6 - x ^ 2 < t3 x k ∧ 0 < t3 x k := by
    intro k hk
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor <;> linarith [fz.1, fz.2.2.1]
  have tail : ∀ k, K0 ≤ k → E3 x k (t3 x (k + 1)) = t3 x k := by
    intro k hk
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hpos := (tpos (k + 1) (by omega)).2
    have hc := cc_pos k
    have hin : 0 < g 1 (cc k) (t3 x (k + 1)) := by unfold g; positivity
    have h1 := tau3_step x hx k
    rw [fo.2.1, fz.2.1, Eh3, phat_some _ _ _ hpos.ne', phat_some _ _ _ hin.ne'] at h1
    exact Option.some.inj h1
  have hfar := far (E3 x) (t3 x) (3 * x ^ 2 + 1) K0 ?_ ?_ ?_ ?_
  · rw [(facts K0 le_rfl).2.1]; exact hfar
  · intro k hk
    have fz := facts k hk
    have e0 : E3 x k 0 = 8 * (k : ℝ) + 6 - x ^ 2 := by simp [E3, g]; ring
    rw [e0, abs_sub_comm, abs_of_pos fz.2.2.1]
    linarith [fz.2.2.2]
  · intro k hk u hu
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc := cc_pos k
    have hck := cc_ge k
    have hpos := tpos (k + 1) (by omega)
    have b1 := hpos.1
    push_cast at b1
    have hu' := abs_le.1 hu
    have hu0 : 0 < u := by linarith [fz.1]
    rw [← tail k hk, E3_pos x k u hu0, E3_pos x k _ hpos.2]
    have e : 8 * (k : ℝ) + 6 - x ^ 2 * u / (u + cc k) -
        (8 * (k : ℝ) + 6 - x ^ 2 * t3 x (k + 1) / (t3 x (k + 1) + cc k)) =
        x ^ 2 * cc k * (t3 x (k + 1) - u) / ((u + cc k) * (t3 x (k + 1) + cc k)) := by
      have := hpos.2
      field_simp
      ring
    have hden : 0 < (u + cc k) * (t3 x (k + 1) + cc k) := by have := hpos.2; positivity
    rw [e, abs_div, abs_mul, abs_of_pos hden, abs_of_pos (mul_pos hx2 hc), abs_sub_comm,
      div_le_iff₀ hden]
    have h1 : cc k * cc k ≤ (u + cc k) * (t3 x (k + 1) + cc k) :=
      mul_le_mul (by linarith) (by linarith [hpos.2]) hc.le (by linarith)
    have h2 : 2 * x ^ 2 * cc k ≤ cc k * cc k := by nlinarith [fz.1]
    have := abs_nonneg (u - t3 x (k + 1))
    nlinarith
  · intro k hk u hu hne
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc := cc_pos k
    have hpos := tpos (k + 1) (by omega)
    rcases hu with rfl | hu
    · have e0 : E3 x k 0 = 8 * (k : ℝ) + 6 - x ^ 2 := by simp [E3, g]; ring
      rw [e0]; linarith [fz.2.2.1]
    · have b1 := hpos.1
      push_cast at b1
      have hu' := abs_le.1 hu
      have hu0 : 0 < u := by linarith [fz.1]
      rw [← tail k hk]
      intro hh
      have hin1 : 0 < g 1 (cc k) u := by unfold g; positivity
      have hin2 : 0 < g 1 (cc k) (t3 x (k + 1)) := by have := hpos.2; unfold g; positivity
      have h5 := g_inj _ _ _ _ (neg_ne_zero.2 (pow_ne_zero 2 hx)) hin1.ne' hin2.ne' hh
      exact hne (g_inj _ _ _ _ hc.ne' hu0.ne' hpos.2.ne' h5)
  · intro k hk
    exact (tpos k hk).2.ne'

lemma conv3 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => G3 n 0 x) (tau3 x 0) := by
  obtain ⟨K0, h0⟩ := far3 x hx
  have := descent (E3 x) (Eh3 x) (E3_conv x hx) (tau3 x) (tau3_step x hx) K0 h0
  simpa [G3_tr] using this

/-- the common end value of expansions 2 to 5 -/
noncomputable def ends (x : ℝ) : Option ℝ := proj 1 (1 - Real.sin x)

lemma fin3 (x : ℝ) (hx : x ≠ 0) :
    Conv (fun n => 1 / (1 - x / (1 + x ^ 2 / G3 n 0 x))) (ends x) := by
  have h1 := Conv_g 0 1 one_ne_zero _ _ (Conv_g 1 (-x) (neg_ne_zero.2 hx) _ _
    (Conv_g 1 (x ^ 2) (pow_ne_zero 2 hx) _ _ (conv3 x hx)))
  have R0 := T_rel 0 x
  have S := T0 x
  have hc : cc 0 = 6 := by unfold cc; norm_num
  have hd : dd 0 = 0 := by unfold dd; norm_num
  rw [hc] at R0
  have hpq : cc 0 * T 0 x - dd 0 * T (0 + 1) x ≠ 0 ∨ T (0 + 1) x ≠ 0 := by
    rcases T_pair x 0 with h' | h'
    · left; rw [hc, hd]; simpa using h'
    · right; exact h'
  have s1 := phat_proj 1 (x ^ 2) _ _ (pow_ne_zero 2 hx) hpq
  have s2 := phat_proj 1 (-x) _ _ (neg_ne_zero.2 hx) s1.2
  have s3 := phat_proj 0 1 _ _ one_ne_zero s2.2
  rw [tau3, s1.1, s2.1, s3.1] at h1
  have e : proj (0 * (1 * (1 * (cc 0 * T 0 x - dd 0 * T (0 + 1) x) + x ^ 2 * T (0 + 1) x) +
        -x * (cc 0 * T 0 x - dd 0 * T (0 + 1) x)) +
      1 * (1 * (cc 0 * T 0 x - dd 0 * T (0 + 1) x) + x ^ 2 * T (0 + 1) x))
      (1 * (1 * (cc 0 * T 0 x - dd 0 * T (0 + 1) x) + x ^ 2 * T (0 + 1) x) +
        -x * (cc 0 * T 0 x - dd 0 * T (0 + 1) x)) = ends x := by
    rw [ends, ← S, ← proj_smul 6 1 (1 - x * T 0 x) (by norm_num), hc, hd]
    congr 1
    · linear_combination (-1 : ℝ) * R0
    · linear_combination (-1 : ℝ) * R0
  rw [e] at h1
  have e2 : (fun n => g 0 1 (g 1 (-x) (g 1 (x ^ 2) (G3 n 0 x)))) =
      fun n => 1 / (1 - x / (1 + x ^ 2 / G3 n 0 x)) := by
    funext n
    unfold g
    rw [zero_add, neg_div, ← sub_eq_add_neg]
  rw [e2] at h1
  exact h1



/-! expansion 4 -/

lemma g_neg (c z u : ℝ) : g c (-z) u = c - z / u := by unfold g; ring

noncomputable def pp (k : ℕ) : ℝ := 2 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)

noncomputable def qq (k : ℕ) : ℝ := 4 * ((k : ℝ) + 1) * (4 * (k : ℝ) + 5)

lemma pp_eq (k : ℕ) : pp k = cc (2 * k) := by unfold pp cc; push_cast; ring

lemma qq_eq (k : ℕ) : qq k = cc (2 * k + 1) := by unfold qq cc; push_cast; ring

lemma pp_pos (k : ℕ) : 0 < pp k := by unfold pp; positivity

lemma qq_pos (k : ℕ) : 0 < qq k := by unfold qq; positivity

lemma pp_ge (k : ℕ) : (k : ℝ) ≤ pp k := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold pp; nlinarith

lemma qq_ge (k : ℕ) : (k : ℝ) ≤ qq k := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold qq; nlinarith

noncomputable def E4 (x : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  g 1 (-(x ^ 2)) (g (pp k) (-(pp k * x ^ 2)) (g (x ^ 2) (-(qq k)) u))

lemma G4_tr (x : ℝ) (n k : ℕ) : G4 n k x = tr (E4 x) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [G4, tr, E4, g_neg, pp, qq, ih]
    ring

noncomputable def tau4 (x : ℝ) (k : ℕ) : Option ℝ := proj (T (2 * k) x) 1

noncomputable def Eh4 (x : ℝ) (k : ℕ) (τ : Option ℝ) : Option ℝ :=
  phat 1 (-(x ^ 2)) (phat (pp k) (-(pp k * x ^ 2)) (phat (x ^ 2) (-(qq k)) τ))

lemma T_rel2 (x : ℝ) (k : ℕ) :
    pp k * qq k * T (2 * k) x = pp k * qq k - qq k * x ^ 2 + x ^ 4 * T (2 * k + 2) x := by
  have Ra := T_rel (2 * k) x
  have Rb := T_rel (2 * k + 1) x
  rw [← pp_eq] at Ra
  rw [← qq_eq] at Rb
  linear_combination (-qq k) * Ra + x ^ 2 * Rb

lemma tau4_step (x : ℝ) (hx : x ≠ 0) (k : ℕ) : Eh4 x k (tau4 x (k + 1)) = tau4 x k := by
  have hp := pp_pos k
  have hq := qq_pos k
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have s1 := phat_proj (x ^ 2) (-(qq k)) (T (2 * (k + 1)) x) 1 (neg_ne_zero.2 hq.ne') (Or.inr one_ne_zero)
  have s2 := phat_proj (pp k) (-(pp k * x ^ 2)) _ _ (neg_ne_zero.2 (mul_ne_zero hp.ne' hx2)) s1.2
  have s3 := phat_proj 1 (-(x ^ 2)) _ _ (neg_ne_zero.2 hx2) s2.2
  have hμ : -(pp k * qq k) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hp.ne' hq.ne')
  rw [Eh4, tau4, s1.1, s2.1, s3.1, tau4, ← proj_smul (-(pp k * qq k)) (T (2 * k) x) 1 hμ]
  have R := T_rel2 x k
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  congr 1
  · linear_combination R
  · ring

lemma E4_conv (x : ℝ) (hx : x ≠ 0) (k : ℕ) (u : ℕ → ℝ) (τ : Option ℝ) (hc : Conv u τ) :
    Conv (fun n => E4 x k (u n)) (Eh4 x k τ) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  exact Conv_g _ _ (neg_ne_zero.2 hx2) _ _ (Conv_g _ _
    (neg_ne_zero.2 (mul_ne_zero (pp_pos k).ne' hx2)) _ _
    (Conv_g _ _ (neg_ne_zero.2 (qq_pos k).ne') u τ hc))

lemma E4_zero (x : ℝ) (hx : x ≠ 0) (k : ℕ) : E4 x k 0 = 1 := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have e1 : g (x ^ 2) (-(qq k)) 0 = x ^ 2 := g_zero _ _
  have e2 : g (pp k) (-(pp k * x ^ 2)) (x ^ 2) = 0 := by unfold g; field_simp; ring
  rw [E4, e1, e2, g_zero]

lemma E4_hon (x : ℝ) (k : ℕ) (u : ℝ) (hu : u ≠ 0) (hw : x ^ 2 * u - qq k ≠ 0) :
    E4 x k u = 1 + x ^ 2 * (x ^ 2 * u - qq k) / (pp k * qq k) := by
  have hp := pp_pos k
  have hq := qq_pos k
  have e1 : g (x ^ 2) (-(qq k)) u = (x ^ 2 * u - qq k) / u := by unfold g; field_simp; ring
  have e2 : g (pp k) (-(pp k * x ^ 2)) ((x ^ 2 * u - qq k) / u) = -(pp k * qq k) / (x ^ 2 * u - qq k) := by
    unfold g; field_simp; ring
  have e3 : g 1 (-(x ^ 2)) (-(pp k * qq k) / (x ^ 2 * u - qq k)) =
      1 + x ^ 2 * (x ^ 2 * u - qq k) / (pp k * qq k) := by
    unfold g; field_simp
  rw [E4, e1, e2, e3]

lemma far4 (x : ℝ) (hx : x ≠ 0) : ∃ K0 : ℕ, Conv (fun n => tr (E4 x) n K0) (tau4 x K0) := by
  obtain ⟨K0, hK⟩ := T_level x (1 / 4) (2 * x ^ 2 + 1) (by norm_num)
  refine ⟨K0, ?_⟩
  have hx2 : 0 < x ^ 2 := by positivity
  have htau : ∀ k, tau4 x k = some (T (2 * k) x) := by
    intro k; rw [tau4, proj_some _ _ one_ne_zero, div_one]
  have facts : ∀ k, K0 ≤ k → 2 * x ^ 2 + 1 ≤ (k : ℝ) ∧
      (3 / 4 ≤ T (2 * k) x ∧ T (2 * k) x ≤ 5 / 4) ∧ (3 / 4 ≤ T (2 * k + 1) x) ∧
      (3 / 4 ≤ T (2 * k + 2) x ∧ T (2 * k + 2) x ≤ 5 / 4) := by
    intro k hk
    obtain ⟨hB, hT⟩ := hK k hk
    have a0 := abs_le.1 (hT k)
    have a1 := abs_le.1 (hT (k + 1))
    have a2 := abs_le.1 (hT (k + 2))
    rw [show k + k = 2 * k by ring] at a0
    rw [show k + (k + 1) = 2 * k + 1 by ring] at a1
    rw [show k + (k + 2) = 2 * k + 2 by ring] at a2
    exact ⟨hB, ⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩⟩
  have hon : ∀ k, K0 ≤ k → ∀ u, |u - T (2 * (k + 1)) x| ≤ 1 / 4 →
      E4 x k u = 1 + x ^ 2 * (x ^ 2 * u - qq k) / (pp k * qq k) := by
    intro k hk u hu
    have fz := facts k hk
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hu
    have hu' := abs_le.1 hu
    have hq := qq_ge k
    apply E4_hon
    · have : 0 < u := by linarith [(fz.2.2).2.1]
      exact this.ne'
    · have : x ^ 2 * u - qq k < 0 := by nlinarith [fz.1, (fz.2.2).2.2]
      exact this.ne
  have tail : ∀ k, K0 ≤ k → E4 x k (T (2 * (k + 1)) x) = T (2 * k) x := by
    intro k hk
    rw [hon k hk _ (by simp)]
    have hp := pp_pos k
    have hq := qq_pos k
    have R := T_rel2 x k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    field_simp
    linear_combination (-1 : ℝ) * R
  have hfar := far (E4 x) (fun k => T (2 * k) x) (1 / 4) K0 ?_ ?_ ?_ ?_
  · rw [htau]; exact hfar
  · intro k hk
    have fz := facts k hk
    rw [E4_zero x hx, abs_le]
    constructor <;> linarith [fz.2.1.1, fz.2.1.2]
  · intro k hk u hu
    have fz := facts k hk
    have hp := pp_pos k
    have hq := qq_pos k
    show |E4 x k u - T (2 * k) x| ≤ |u - T (2 * (k + 1)) x| / 2
    rw [← tail k hk, hon k hk u hu, hon k hk _ (by simp)]
    have e : 1 + x ^ 2 * (x ^ 2 * u - qq k) / (pp k * qq k) -
        (1 + x ^ 2 * (x ^ 2 * T (2 * (k + 1)) x - qq k) / (pp k * qq k)) =
        x ^ 4 * (u - T (2 * (k + 1)) x) / (pp k * qq k) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hp hq), abs_of_pos (by positivity : 0 < x ^ 4),
      div_le_iff₀ (mul_pos hp hq)]
    have h1 : (2 * x ^ 2 + 1) * (2 * x ^ 2 + 1) ≤ pp k * qq k :=
      mul_le_mul (fz.1.trans (pp_ge k)) (fz.1.trans (qq_ge k)) (by positivity) hp.le
    have := abs_nonneg (u - T (2 * (k + 1)) x)
    nlinarith [sq_nonneg (x ^ 2)]
  · intro k hk u hu hne
    have fz := facts k hk
    have hp := pp_pos k
    have hq := qq_pos k
    show E4 x k u ≠ T (2 * k) x
    rcases hu with rfl | hu
    · rw [E4_zero x hx]
      have Ra := T_rel (2 * k) x
      rw [← pp_eq] at Ra
      intro hh
      rw [← hh, sub_self, mul_zero] at Ra
      nlinarith [fz.2.2.1]
    · rw [← tail k hk, hon k hk u hu, hon k hk _ (by simp)]
      intro hh
      have h5 : x ^ 2 * (x ^ 2 * u - qq k) / (pp k * qq k) =
          x ^ 2 * (x ^ 2 * T (2 * (k + 1)) x - qq k) / (pp k * qq k) := by linarith
      rw [div_left_inj' (mul_pos hp hq).ne'] at h5
      have h6 := mul_left_cancel₀ hx2.ne' h5
      have h7 : x ^ 2 * u = x ^ 2 * T (2 * (k + 1)) x := by linarith
      exact hne (mul_left_cancel₀ hx2.ne' h7)
  · intro k hk
    have fz := facts k hk
    show T (2 * k) x ≠ 0
    linarith [fz.2.1.1]

lemma conv4 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => G4 n 0 x) (tau4 x 0) := by
  obtain ⟨K0, h0⟩ := far4 x hx
  have := descent (E4 x) (Eh4 x) (E4_conv x hx) (tau4 x) (tau4_step x hx) K0 h0
  simpa [G4_tr] using this

lemma fin4 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => 1 / (1 - x * G4 n 0 x)) (ends x) := by
  have h1 := Conv_g 0 1 one_ne_zero _ _ (Conv_aff 1 (-x) (neg_ne_zero.2 hx) _ _ (conv4 x hx))
  have S := T0 x
  have s1 := ahat_proj 1 (-x) (T (2 * 0) x) 1 (neg_ne_zero.2 hx) (Or.inr one_ne_zero)
  have s2 := phat_proj 0 1 _ _ one_ne_zero s1.2
  rw [tau4, s1.1, s2.1] at h1
  have e : proj (0 * (1 * 1 + -x * T (2 * 0) x) + 1 * 1) (1 * 1 + -x * T (2 * 0) x) = ends x := by
    rw [ends, ← S]
    congr 1
    · ring
    · rw [show 2 * 0 = 0 by rfl]; ring
  rw [e] at h1
  have e2 : (fun n => g 0 1 (1 + -x * G4 n 0 x)) = fun n => 1 / (1 - x * G4 n 0 x) := by
    funext n
    unfold g
    rw [zero_add, neg_mul, ← sub_eq_add_neg]
  rw [e2] at h1
  exact h1



/-! expansion 5 -/

lemma far' (E : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (r : ℕ → ℝ) (K0 : ℕ) (hr : ∀ k, 0 < r k)
    (h1 : ∀ k, K0 ≤ k → |E k 0 - t k| ≤ r k)
    (h2 : ∀ k, K0 ≤ k → ∀ u, |u - t (k + 1)| ≤ r (k + 1) →
      |E k u - t k| ≤ r k / r (k + 1) * (|u - t (k + 1)| / 2))
    (h3 : ∀ k, K0 ≤ k → ∀ u, (u = 0 ∨ |u - t (k + 1)| ≤ r (k + 1)) → u ≠ t (k + 1) → E k u ≠ t k)
    (h4 : ∀ k, K0 ≤ k → t k ≠ 0) :
    Conv (fun n => tr E n K0) (some (t K0)) := by
  have key : ∀ n k, K0 ≤ k → |tr E (n + 1) k - t k| ≤ r k * (1 / 2) ^ n ∧ tr E (n + 1) k ≠ t k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      refine ⟨by simpa [tr] using h1 k hk, ?_⟩
      exact h3 k hk 0 (Or.inl rfl) (h4 (k + 1) (by omega)).symm
    | succ n ih =>
      intro k hk
      obtain ⟨a1, a2⟩ := ih (k + 1) (by omega)
      have hr1 := hr (k + 1)
      have hr0 := hr k
      have hle : r (k + 1) * (1 / 2) ^ n ≤ r (k + 1) := by
        have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have a3 := h2 k hk _ (a1.trans hle)
      refine ⟨?_, h3 k hk _ (Or.inr (a1.trans hle)) a2⟩
      show |E k (tr E (n + 1) (k + 1)) - t k| ≤ r k * (1 / 2) ^ (n + 1)
      refine a3.trans ?_
      have h5 : r k / r (k + 1) * (|tr E (n + 1) (k + 1) - t (k + 1)| / 2) ≤
          r k / r (k + 1) * (r (k + 1) * (1 / 2) ^ n / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h5.trans (le_of_eq ?_)
      rw [pow_succ]
      field_simp
  apply Conv_shift
  refine ⟨?_, Filter.Eventually.of_forall (fun n => (key n K0 le_rfl).2)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => r K0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (r K0)
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact (key n K0 le_rfl).1

lemma g_aux (a b e u A : ℝ) (hA : A ≠ 0) (h : A = b * u - e) :
    g (a * b) (-(a * b ^ 2)) (A / u) = -(a * b * e) / A := by
  unfold g
  rw [div_div_eq_mul_div, eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA, h]
  ring

noncomputable def E5 (x : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  g 1 (x ^ 2) (g ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))
    (-((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ 2)) (g (2 * (k : ℝ) + 3) (-(2 * (k : ℝ) + 2)) u))

lemma G5_tr (x : ℝ) (n k : ℕ) : G5 n k x = tr (E5 x) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [G5, tr, E5, g_neg, ih]; rfl

noncomputable def tau5 (x : ℝ) (k : ℕ) : Option ℝ := proj (2 * (k : ℝ) + T k x) (2 * (k : ℝ) + 1)

noncomputable def Eh5 (x : ℝ) (k : ℕ) (τ : Option ℝ) : Option ℝ :=
  phat 1 (x ^ 2) (phat ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))
    (-((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ 2)) (phat (2 * (k : ℝ) + 3) (-(2 * (k : ℝ) + 2)) τ))

lemma tau5_step (x : ℝ) (hx : x ≠ 0) (k : ℕ) : Eh5 x k (tau5 x (k + 1)) = tau5 x k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hb : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have s1 := phat_proj (2 * (k : ℝ) + 3) (-(2 * (k : ℝ) + 2)) (2 * ((k + 1 : ℕ) : ℝ) + T (k + 1) x)
    (2 * ((k + 1 : ℕ) : ℝ) + 1) (neg_ne_zero.2 (by positivity)) (Or.inr hb)
  have s2 := phat_proj ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))
    (-((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ 2)) _ _ (neg_ne_zero.2 (by positivity)) s1.2
  have s3 := phat_proj 1 (x ^ 2) _ _ hx2 s2.2
  have hμ : -((2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 2)) ≠ 0 := neg_ne_zero.2 (by positivity)
  rw [Eh5, tau5, s1.1, s2.1, s3.1, tau5,
    ← proj_smul (-((2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 2))) (2 * (k : ℝ) + T k x) (2 * (k : ℝ) + 1) hμ]
  have R0 := T_rel k x
  unfold cc at R0
  congr 1
  · push_cast
    linear_combination (-(2 * (k : ℝ) + 3)) * R0
  · push_cast
    ring

lemma E5_conv (x : ℝ) (hx : x ≠ 0) (k : ℕ) (u : ℕ → ℝ) (τ : Option ℝ) (hc : Conv u τ) :
    Conv (fun n => E5 x k (u n)) (Eh5 x k τ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact Conv_g _ _ (pow_ne_zero 2 hx) _ _ (Conv_g _ _ (neg_ne_zero.2 (by positivity)) _ _
    (Conv_g _ _ (neg_ne_zero.2 (by positivity)) u τ hc))

lemma E5_zero (x : ℝ) (k : ℕ) : E5 x k 0 = 1 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : g (2 * (k : ℝ) + 3) (-(2 * (k : ℝ) + 2)) 0 = 2 * (k : ℝ) + 3 := g_zero _ _
  have e2 : g ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) (-((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ 2))
      (2 * (k : ℝ) + 3) = 0 := by
    unfold g; field_simp; ring
  rw [E5, e1, e2, g_zero]

lemma E5_hon (x : ℝ) (k : ℕ) (u : ℝ) (hu : u ≠ 0) (hw : (2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2) ≠ 0) :
    E5 x k u = 1 - x ^ 2 * ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) /
      ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : g (2 * (k : ℝ) + 3) (-(2 * (k : ℝ) + 2)) u =
      ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) / u := by unfold g; field_simp; ring
  have e2 : g ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) (-((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ 2))
      (((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) / u) =
      -((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) /
        ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) :=
    g_aux _ _ _ u _ hw rfl
  have e3 : g 1 (x ^ 2) (-((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) /
        ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2))) =
      1 - x ^ 2 * ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) /
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) := by
    unfold g; field_simp; ring
  rw [E5, e1, e2, e3]

noncomputable def t5 (x : ℝ) (k : ℕ) : ℝ := (2 * (k : ℝ) + T k x) / (2 * (k : ℝ) + 1)

noncomputable def r5 (k : ℕ) : ℝ := 1 / (4 * (2 * (k : ℝ) + 1))

lemma far5 (x : ℝ) (hx : x ≠ 0) : ∃ K0 : ℕ, Conv (fun n => tr (E5 x) n K0) (tau5 x K0) := by
  obtain ⟨K0, hK⟩ := T_level x (1 / 4) (x ^ 2) (by norm_num)
  refine ⟨K0, ?_⟩
  have hx2 : 0 < x ^ 2 := by positivity
  have htau : ∀ k, tau5 x k = some (t5 x k) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [tau5, proj_some _ _ (by positivity), t5]
  have facts : ∀ k, K0 ≤ k → x ^ 2 ≤ (k : ℝ) ∧
      (3 / 4 ≤ T k x ∧ T k x ≤ 5 / 4) ∧ (3 / 4 ≤ T (k + 1) x ∧ T (k + 1) x ≤ 5 / 4) := by
    intro k hk
    obtain ⟨hB, hT⟩ := hK k hk
    have a0 := abs_le.1 (hT 0)
    have a1 := abs_le.1 (hT 1)
    simp only [add_zero] at a0
    exact ⟨hB, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- in the ball around the next tail the block is the honest linear map
  have ball : ∀ k, K0 ≤ k → ∀ u, |u - t5 x (k + 1)| ≤ r5 (k + 1) →
      u ≠ 0 ∧ (2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2) ≠ 0 := by
    intro k hk u hu
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hu' := abs_le.1 hu
    have e : (2 * (k : ℝ) + 3) * t5 x (k + 1) = 2 * (k : ℝ) + 2 + T (k + 1) x := by
      rw [t5]; push_cast; field_simp; ring
    have er : (2 * (k : ℝ) + 3) * r5 (k + 1) = 1 / 4 := by
      rw [r5]; push_cast; field_simp; ring
    have h1 : 1 / 2 ≤ (2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2) := by
      have : (2 * (k : ℝ) + 3) * (t5 x (k + 1) - r5 (k + 1)) ≤ (2 * (k : ℝ) + 3) * u :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [fz.2.2.1]
    refine ⟨?_, by linarith⟩
    intro h0
    rw [h0, mul_zero] at h1
    linarith
  have tail : ∀ k, K0 ≤ k → E5 x k (t5 x (k + 1)) = t5 x k := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : 0 ≤ r5 (k + 1) := by unfold r5; positivity
    obtain ⟨b1, b2⟩ := ball k hk (t5 x (k + 1)) (by simpa using hr)
    rw [E5_hon x k _ b1 b2]
    have R0 := T_rel k x
    unfold cc at R0
    rw [t5, t5]
    push_cast
    field_simp
    linear_combination (2 * (k : ℝ) + 3) * R0
  have hfar := far' (E5 x) (t5 x) r5 K0 (fun k => by unfold r5; positivity) ?_ ?_ ?_ ?_
  · rw [htau]; exact hfar
  · intro k hk
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (1 : ℝ) - t5 x k = (1 - T k x) / (2 * (k : ℝ) + 1) := by rw [t5]; field_simp; ring
    rw [E5_zero, e, r5, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : |1 - T k x| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith [fz.2.1.1, fz.2.1.2]
    nlinarith
  · intro k hk u hu
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : 0 ≤ r5 (k + 1) := by unfold r5; positivity
    obtain ⟨b1, b2⟩ := ball k hk u hu
    obtain ⟨c1, c2⟩ := ball k hk (t5 x (k + 1)) (by simpa using hr)
    rw [← tail k hk, E5_hon x k u b1 b2, E5_hon x k _ c1 c2]
    have e : 1 - x ^ 2 * ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) /
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) -
        (1 - x ^ 2 * ((2 * (k : ℝ) + 3) * t5 x (k + 1) - (2 * (k : ℝ) + 2)) /
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2))) =
        x ^ 2 * (t5 x (k + 1) - u) / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
      field_simp; ring
    have er : r5 k / r5 (k + 1) = (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 1) := by
      rw [r5, r5]; push_cast; field_simp; ring
    rw [e, er, abs_div, abs_mul, abs_of_pos hx2,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)), abs_sub_comm,
      div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hA := abs_nonneg (u - t5 x (k + 1))
    have h1 : 2 * x ^ 2 ≤ (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) := by nlinarith [fz.1]
    have h2 : x ^ 2 * |u - t5 x (k + 1)| * 2 ≤
        (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * |u - t5 x (k + 1)| := by nlinarith
    have h3 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3.le]
  · intro k hk u hu hne
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : 0 ≤ r5 (k + 1) := by unfold r5; positivity
    rcases hu with rfl | hu
    · rw [E5_zero]
      have R0 := T_rel k x
      have hc := cc_pos k
      intro hh
      have e : (1 : ℝ) - t5 x k = (1 - T k x) / (2 * (k : ℝ) + 1) := by rw [t5]; field_simp; ring
      rw [← hh, sub_self] at e
      have h0 : 1 - T k x = 0 := by
        have := e.symm
        rw [div_eq_zero_iff] at this
        rcases this with h | h
        · exact h
        · exfalso; have : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
          linarith
      rw [h0, mul_zero] at R0
      nlinarith [fz.2.2.1]
    · obtain ⟨b1, b2⟩ := ball k hk u hu
      obtain ⟨c1, c2⟩ := ball k hk (t5 x (k + 1)) (by simpa using hr)
      rw [← tail k hk, E5_hon x k u b1 b2, E5_hon x k _ c1 c2]
      intro hh
      have h5 : x ^ 2 * ((2 * (k : ℝ) + 3) * u - (2 * (k : ℝ) + 2)) /
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) =
          x ^ 2 * ((2 * (k : ℝ) + 3) * t5 x (k + 1) - (2 * (k : ℝ) + 2)) /
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2)) := by linarith
      rw [div_left_inj' (by positivity)] at h5
      have h6 := mul_left_cancel₀ hx2.ne' h5
      have h7 : (2 * (k : ℝ) + 3) * u = (2 * (k : ℝ) + 3) * t5 x (k + 1) := by linarith
      exact hne (mul_left_cancel₀ (by positivity) h7)
  · intro k hk
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 < t5 x k := by rw [t5]; apply div_pos <;> linarith [fz.2.1.1]
    exact this.ne'

lemma conv5 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => G5 n 0 x) (tau5 x 0) := by
  obtain ⟨K0, h0⟩ := far5 x hx
  have := descent (E5 x) (Eh5 x) (E5_conv x hx) (tau5 x) (tau5_step x hx) K0 h0
  simpa [G5_tr] using this

lemma fin5 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => 1 / (1 - x * G5 n 0 x)) (ends x) := by
  have h1 := Conv_g 0 1 one_ne_zero _ _ (Conv_aff 1 (-x) (neg_ne_zero.2 hx) _ _ (conv5 x hx))
  have S := T0 x
  have s1 := ahat_proj 1 (-x) (2 * ((0 : ℕ) : ℝ) + T 0 x) (2 * ((0 : ℕ) : ℝ) + 1) (neg_ne_zero.2 hx)
    (Or.inr (by norm_num))
  have s2 := phat_proj 0 1 _ _ one_ne_zero s1.2
  rw [tau5, s1.1, s2.1] at h1
  have e : proj (0 * (1 * (2 * ((0 : ℕ) : ℝ) + 1) + -x * (2 * ((0 : ℕ) : ℝ) + T 0 x)) +
      1 * (2 * ((0 : ℕ) : ℝ) + 1)) (1 * (2 * ((0 : ℕ) : ℝ) + 1) + -x * (2 * ((0 : ℕ) : ℝ) + T 0 x)) =
      ends x := by
    rw [ends, ← S]
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [e] at h1
  have e2 : (fun n => g 0 1 (1 + -x * G5 n 0 x)) = fun n => 1 / (1 - x * G5 n 0 x) := by
    funext n
    unfold g
    rw [zero_add, neg_mul, ← sub_eq_add_neg]
  rw [e2] at h1
  exact h1



/-! expansion 1 -/

lemma abs_lb (p m ρ : ℝ) (hp : |p - m| ≤ ρ) : m - ρ ≤ |p| := by
  have := abs_le.1 hp
  have := le_abs_self p
  linarith

lemma g_small (c z p : ℝ) (hp : 1 ≤ |p|) : |g c z p - c| ≤ |z| := by
  have h0 : 0 < |p| := by linarith
  unfold g
  rw [add_sub_cancel_left, abs_div, div_le_iff₀ h0]
  nlinarith [abs_nonneg z]

lemma g_big (c z p : ℝ) (hp : 7 * |z| + 7 ≤ |p|) : |g c z p - c| ≤ 1 / 7 := by
  have h0 : 0 < |p| := by linarith [abs_nonneg z]
  unfold g
  rw [add_sub_cancel_left, abs_div, div_le_iff₀ h0]
  linarith

lemma gd_small (c z p q : ℝ) (hp : 1 ≤ |p|) (hq : 1 ≤ |q|) :
    |g c z p - g c z q| ≤ |z| * |p - q| := by
  have hp0 : p ≠ 0 := abs_pos.1 (by linarith)
  have hq0 : q ≠ 0 := abs_pos.1 (by linarith)
  have hpq : 0 < |p| * |q| := by positivity
  rw [g_sub c z p q hp0 hq0, abs_div, abs_mul, abs_mul, abs_sub_comm q p, div_le_iff₀ hpq]
  have h1 : 1 ≤ |p| * |q| := by nlinarith
  have := mul_nonneg (abs_nonneg z) (abs_nonneg (p - q))
  nlinarith

lemma gd_big (c z p q : ℝ) (hp : 7 * |z| + 7 ≤ |p|) (hq : 7 * |z| + 7 ≤ |q|) :
    |g c z p - g c z q| ≤ |p - q| / (7 * (|z| + 1)) := by
  have hz := abs_nonneg z
  have hp0 : p ≠ 0 := abs_pos.1 (by linarith)
  have hq0 : q ≠ 0 := abs_pos.1 (by linarith)
  have hpq : 0 < |p| * |q| := by positivity
  rw [g_sub c z p q hp0 hq0, abs_div, abs_mul, abs_mul, abs_sub_comm q p,
    div_le_div_iff₀ hpq (by positivity)]
  have h1 : (7 * |z| + 7) * (7 * |z| + 7) ≤ |p| * |q| := mul_le_mul hp hq (by positivity) (by linarith)
  have hd := abs_nonneg (p - q)
  have h2 : |z| * (7 * (|z| + 1)) ≤ |p| * |q| := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hd]

noncomputable def B1 (x u : ℝ) : ℝ := g 2 x u
noncomputable def C1 (x κ u : ℝ) : ℝ := g (4 * κ + 3) x (B1 x u)
noncomputable def D1 (x κ u : ℝ) : ℝ := g 2 (-x) (C1 x κ u)
noncomputable def F1 (x κ u : ℝ) : ℝ := g (4 * κ + 1) (-x) (D1 x κ u)

lemma chain1 (x κ u : ℝ) (hκ : 16 * |x| + 16 ≤ 4 * κ)
    (hu : u = 0 ∨ |u - (4 * κ + 5)| ≤ 3 * |x| + 1) :
    |B1 x u - 2| ≤ 1 / 7 ∧ |C1 x κ u - (4 * κ + 3)| ≤ |x| ∧ |D1 x κ u - 2| ≤ 1 / 7 ∧
      |F1 x κ u - (4 * κ + 1)| ≤ |x| := by
  have ha := abs_nonneg x
  have hb : |B1 x u - 2| ≤ 1 / 7 := by
    rcases hu with rfl | hu
    · rw [B1, g_zero]; norm_num
    · exact g_big _ _ _ (by linarith [abs_lb _ _ _ hu])
  have hb1 : 1 ≤ |B1 x u| := by linarith [abs_lb _ _ _ hb]
  have hc : |C1 x κ u - (4 * κ + 3)| ≤ |x| := g_small _ _ _ hb1
  have hc1 : 7 * |x| + 7 ≤ |C1 x κ u| := by linarith [abs_lb _ _ _ hc]
  have hd : |D1 x κ u - 2| ≤ 1 / 7 := g_big _ _ _ (by rw [abs_neg]; exact hc1)
  have hd1 : 1 ≤ |D1 x κ u| := by linarith [abs_lb _ _ _ hd]
  have he : |F1 x κ u - (4 * κ + 1)| ≤ |x| := by
    have := g_small (4 * κ + 1) (-x) _ hd1
    rwa [abs_neg] at this
  exact ⟨hb, hc, hd, he⟩

lemma contr1 (x κ u v : ℝ) (hκ : 16 * |x| + 16 ≤ 4 * κ)
    (hu : |u - (4 * κ + 5)| ≤ 3 * |x| + 1) (hv : |v - (4 * κ + 5)| ≤ 3 * |x| + 1) :
    |F1 x κ u - F1 x κ v| ≤ |u - v| / 2 := by
  have ha := abs_nonneg x
  obtain ⟨ub, uc, ud, -⟩ := chain1 x κ u hκ (Or.inr hu)
  obtain ⟨vb, vc, vd, -⟩ := chain1 x κ v hκ (Or.inr hv)
  have s1 : |B1 x u - B1 x v| ≤ |u - v| / (7 * (|x| + 1)) :=
    gd_big _ _ _ _ (by linarith [abs_lb _ _ _ hu]) (by linarith [abs_lb _ _ _ hv])
  have s2 : |C1 x κ u - C1 x κ v| ≤ |x| * |B1 x u - B1 x v| :=
    gd_small _ _ _ _ (by linarith [abs_lb _ _ _ ub]) (by linarith [abs_lb _ _ _ vb])
  have s3 : |D1 x κ u - D1 x κ v| ≤ |C1 x κ u - C1 x κ v| / (7 * (|x| + 1)) := by
    have := gd_big 2 (-x) (C1 x κ u) (C1 x κ v) (by rw [abs_neg]; linarith [abs_lb _ _ _ uc])
      (by rw [abs_neg]; linarith [abs_lb _ _ _ vc])
    rwa [abs_neg] at this
  have s4 : |F1 x κ u - F1 x κ v| ≤ |x| * |D1 x κ u - D1 x κ v| := by
    have := gd_small (4 * κ + 1) (-x) (D1 x κ u) (D1 x κ v) (by linarith [abs_lb _ _ _ ud])
      (by linarith [abs_lb _ _ _ vd])
    rwa [abs_neg] at this
  have hw : (0 : ℝ) < 7 * (|x| + 1) := by positivity
  have hfrac : |x| / (7 * (|x| + 1)) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ hw (by norm_num)]; linarith
  have hfr0 : 0 ≤ |x| / (7 * (|x| + 1)) := by positivity
  have hD := abs_nonneg (u - v)
  -- chain the four estimates
  have t2 : |C1 x κ u - C1 x κ v| ≤ |x| / (7 * (|x| + 1)) * |u - v| := by
    calc |C1 x κ u - C1 x κ v| ≤ |x| * |B1 x u - B1 x v| := s2
      _ ≤ |x| * (|u - v| / (7 * (|x| + 1))) := mul_le_mul_of_nonneg_left s1 ha
      _ = |x| / (7 * (|x| + 1)) * |u - v| := by ring
  have t2' : |C1 x κ u - C1 x κ v| ≤ 1 / 7 * |u - v| :=
    t2.trans (mul_le_mul_of_nonneg_right hfrac hD)
  have t3 : |D1 x κ u - D1 x κ v| ≤ 1 / 7 * |u - v| / (7 * (|x| + 1)) :=
    s3.trans (div_le_div_of_nonneg_right t2' hw.le)
  have t4 : |F1 x κ u - F1 x κ v| ≤ |x| / (7 * (|x| + 1)) * (1 / 7 * |u - v|) := by
    calc |F1 x κ u - F1 x κ v| ≤ |x| * |D1 x κ u - D1 x κ v| := s4
      _ ≤ |x| * (1 / 7 * |u - v| / (7 * (|x| + 1))) := mul_le_mul_of_nonneg_left t3 ha
      _ = |x| / (7 * (|x| + 1)) * (1 / 7 * |u - v|) := by ring
  have t5 : |x| / (7 * (|x| + 1)) * (1 / 7 * |u - v|) ≤ 1 / 7 * (1 / 7 * |u - v|) :=
    mul_le_mul_of_nonneg_right hfrac (by positivity)
  linarith

lemma inj1 (x κ u v : ℝ) (hx : x ≠ 0) (hκ : 16 * |x| + 16 ≤ 4 * κ)
    (hu : u = 0 ∨ |u - (4 * κ + 5)| ≤ 3 * |x| + 1) (hv : |v - (4 * κ + 5)| ≤ 3 * |x| + 1)
    (hne : u ≠ v) : F1 x κ u ≠ F1 x κ v := by
  have ha := abs_nonneg x
  obtain ⟨ub, uc, ud, -⟩ := chain1 x κ u hκ hu
  obtain ⟨vb, vc, vd, -⟩ := chain1 x κ v hκ (Or.inr hv)
  have nz : ∀ p m ρ : ℝ, |p - m| ≤ ρ → 0 < m - ρ → p ≠ 0 := fun p m ρ h1 h2 =>
    abs_pos.1 (lt_of_lt_of_le h2 (abs_lb _ _ _ h1))
  have hv0 : v ≠ 0 := nz _ _ _ hv (by linarith)
  intro hh
  have e1 := g_inj _ _ _ _ (neg_ne_zero.2 hx) (nz _ _ _ ud (by norm_num)) (nz _ _ _ vd (by norm_num)) hh
  have e2 := g_inj _ _ _ _ (neg_ne_zero.2 hx) (nz _ _ _ uc (by linarith)) (nz _ _ _ vc (by linarith)) e1
  have e3 := g_inj _ _ _ _ hx (nz _ _ _ ub (by norm_num)) (nz _ _ _ vb (by norm_num)) e2
  rcases hu with rfl | hu
  · rw [B1, B1, g_zero] at e3
    unfold g at e3
    have : x / v = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · exact hx h
    · exact hv0 h
  · exact hne (g_inj _ _ _ _ hx (nz _ _ _ hu (by linarith)) hv0 e3)

noncomputable def E1 (x : ℝ) (k : ℕ) (u : ℝ) : ℝ := F1 x (k : ℝ) u

lemma U1_tr (x : ℝ) (n k : ℕ) : Utrunc n k x = tr (E1 x) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Utrunc, tr, E1, F1, D1, C1, B1, g_neg, ih]
    simp only [g]

noncomputable def tau1 (x : ℝ) (k : ℕ) : Option ℝ :=
  proj ((4 * (k : ℝ) + 1) * h (2 * k) (x / 2) - x / 2 * h (2 * k + 1) (x / 2)) (h (2 * k + 1) (x / 2))

noncomputable def Eh1 (x : ℝ) (k : ℕ) (τ : Option ℝ) : Option ℝ :=
  phat (4 * (k : ℝ) + 1) (-x) (phat 2 (-x) (phat (4 * (k : ℝ) + 3) x (phat 2 x τ)))

lemma tau1_step (x : ℝ) (hx : x ≠ 0) (k : ℕ) : Eh1 x k (tau1 x (k + 1)) = tau1 x k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have R1 := h_rel (2 * k) (x / 2)
  have R2 := h_rel (2 * k + 1) (x / 2)
  push_cast at R1 R2
  have hpq : (4 * ((k + 1 : ℕ) : ℝ) + 1) * h (2 * k + 2) (x / 2) - x / 2 * h (2 * k + 2 + 1) (x / 2) ≠ 0 ∨
      h (2 * k + 2 + 1) (x / 2) ≠ 0 := by
    by_cases hD : h (2 * k + 2 + 1) (x / 2) = 0
    · left
      rw [hD, mul_zero, sub_zero]
      rcases h_pair (x / 2) (2 * k + 2) with h' | h'
      · exact mul_ne_zero (by positivity) h'
      · exact absurd hD h'
    · right; exact hD
  have s1 := phat_proj 2 x _ _ hx hpq
  have s2 := phat_proj (4 * (k : ℝ) + 3) x _ _ hx s1.2
  have s3 := phat_proj 2 (-x) _ _ (neg_ne_zero.2 hx) s2.2
  have s4 := phat_proj (4 * (k : ℝ) + 1) (-x) _ _ (neg_ne_zero.2 hx) s3.2
  have hμ : 4 * (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 5) ≠ 0 := by positivity
  rw [Eh1, tau1, show 2 * (k + 1) = 2 * k + 2 by ring, s1.1, s2.1, s3.1, s4.1, tau1,
    ← proj_smul (4 * (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 5))
      ((4 * (k : ℝ) + 1) * h (2 * k) (x / 2) - x / 2 * h (2 * k + 1) (x / 2)) (h (2 * k + 1) (x / 2)) hμ]
  congr 1
  · push_cast
    linear_combination (-4 * (4 * (k : ℝ) + 5)) * R1 + (4 * (x / 2) - 4 * (4 * (k : ℝ) + 1)) * R2
  · push_cast
    linear_combination (-4 : ℝ) * R2

lemma E1_conv (x : ℝ) (hx : x ≠ 0) (k : ℕ) (u : ℕ → ℝ) (τ : Option ℝ) (hc : Conv u τ) :
    Conv (fun n => E1 x k (u n)) (Eh1 x k τ) :=
  Conv_g _ _ (neg_ne_zero.2 hx) _ _ (Conv_g _ _ (neg_ne_zero.2 hx) _ _
    (Conv_g _ _ hx _ _ (Conv_g _ _ hx u τ hc)))

noncomputable def t1 (x : ℝ) (k : ℕ) : ℝ :=
  ((4 * (k : ℝ) + 1) * h (2 * k) (x / 2) - x / 2 * h (2 * k + 1) (x / 2)) / h (2 * k + 1) (x / 2)

lemma far1 (x : ℝ) (hx : x ≠ 0) : ∃ K0 : ℕ, Conv (fun n => tr (E1 x) n K0) (tau1 x K0) := by
  obtain ⟨K0, hK⟩ := h_level (x / 2) (1 / 2) (4 * |x| + 4) (by norm_num)
  refine ⟨K0, ?_⟩
  have ha := abs_nonneg x
  have facts : ∀ k, K0 ≤ k → 16 * |x| + 16 ≤ 4 * (k : ℝ) ∧ tau1 x k = some (t1 x k) ∧
      |t1 x k - (4 * (k : ℝ) + 1)| ≤ |x| := by
    intro k hk
    obtain ⟨hB, hT⟩ := hK k hk
    have a1 := abs_le.1 (hT (k + 1))
    have a2 := abs_le.1 (hT (k + 2))
    rw [show k + (k + 1) = 2 * k + 1 by ring] at a1
    rw [show k + (k + 2) = 2 * k + 2 by ring] at a2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have R1 := h_rel (2 * k) (x / 2)
    push_cast at R1
    have hT1 : 0 < h (2 * k + 1) (x / 2) := by linarith
    have hT2 : 0 < h (2 * k + 2) (x / 2) := by linarith
    have e : t1 x k - (4 * (k : ℝ) + 1) =
        -(x / 2) - (x / 2) ^ 2 * h (2 * k + 2) (x / 2) / ((4 * (k : ℝ) + 3) * h (2 * k + 1) (x / 2)) := by
      rw [t1]
      field_simp
      linear_combination (4 : ℝ) * R1
    have hw0 : 0 ≤ (x / 2) ^ 2 * h (2 * k + 2) (x / 2) / ((4 * (k : ℝ) + 3) * h (2 * k + 1) (x / 2)) := by
      positivity
    have hw1 : (x / 2) ^ 2 * h (2 * k + 2) (x / 2) / ((4 * (k : ℝ) + 3) * h (2 * k + 1) (x / 2)) ≤
        |x| / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : (x / 2) ^ 2 = |x| / 2 * (|x| / 2) := by
        rw [div_pow, ← sq_abs x]; ring
      rw [e2]
      have h1 : |x| / 2 * (|x| / 2) * h (2 * k + 2) (x / 2) ≤ |x| / 2 * (|x| / 2) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : |x| / 2 * (3 / 2) ≤ (4 * (k : ℝ) + 3) * h (2 * k + 1) (x / 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ |x| / 2)]
    refine ⟨by linarith, ?_, ?_⟩
    · rw [tau1, proj_some _ _ hT1.ne', t1]
    · rw [e, abs_le]
      have := abs_le.1 (le_refl |x|)
      have h3 := neg_abs_le x
      have h4 := le_abs_self x
      constructor <;> linarith
  -- the next tail lies in the region of the chain lemma
  have reg : ∀ k, K0 ≤ k → ∀ u, |u - t1 x (k + 1)| ≤ 2 * |x| + 1 →
      |u - (4 * (k : ℝ) + 5)| ≤ 3 * |x| + 1 := by
    intro k hk u hu
    have fo := (facts (k + 1) (by omega)).2.2
    push_cast at fo
    have := abs_le.1 hu
    have := abs_le.1 fo
    rw [abs_le]
    constructor <;> linarith
  have tail : ∀ k, K0 ≤ k → E1 x k (t1 x (k + 1)) = t1 x k := by
    intro k hk
    have fo := facts (k + 1) (by omega)
    have fz := facts k hk
    have hr := reg k hk (t1 x (k + 1)) (by simp; positivity)
    obtain ⟨vb, vc, vd, -⟩ := chain1 x k _ fz.1 (Or.inr hr)
    have nz : ∀ p m ρ : ℝ, |p - m| ≤ ρ → 0 < m - ρ → p ≠ 0 := fun p m ρ h1 h2 =>
      abs_pos.1 (lt_of_lt_of_le h2 (abs_lb _ _ _ h1))
    have h1 := tau1_step x hx k
    simp only [B1, C1, D1] at vb vc vd
    rw [fo.2.1, fz.2.1, Eh1, phat_some _ _ _ (nz _ _ _ hr (by linarith)),
      phat_some _ _ _ (nz _ _ _ vb (by norm_num)), phat_some _ _ _ (nz _ _ _ vc (by linarith)),
      phat_some _ _ _ (nz _ _ _ vd (by norm_num))] at h1
    exact Option.some.inj h1
  have hfar := far (E1 x) (t1 x) (2 * |x| + 1) K0 ?_ ?_ ?_ ?_
  · rw [(facts K0 le_rfl).2.1]; exact hfar
  · intro k hk
    have fz := facts k hk
    obtain ⟨-, -, -, he⟩ := chain1 x k 0 fz.1 (Or.inl rfl)
    have h1 := abs_le.1 he
    have h2 := abs_le.1 fz.2.2
    rw [E1, abs_le]
    constructor <;> linarith
  · intro k hk u hu
    have fz := facts k hk
    have hr := reg k hk (t1 x (k + 1)) (by simp; positivity)
    rw [← tail k hk]
    exact contr1 x k u _ fz.1 (reg k hk u hu) hr
  · intro k hk u hu hne
    have fz := facts k hk
    have hr := reg k hk (t1 x (k + 1)) (by simp; positivity)
    rw [← tail k hk]
    refine inj1 x k u _ hx fz.1 ?_ hr hne
    rcases hu with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (reg k hk u h0)
  · intro k hk
    have fz := facts k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 := abs_le.1 fz.2.2
    have : 0 < t1 x k := by linarith
    exact this.ne'

lemma conv1 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => Utrunc n 0 x) (tau1 x 0) := by
  obtain ⟨K0, h0⟩ := far1 x hx
  have := descent (E1 x) (Eh1 x) (E1_conv x hx) (tau1 x) (tau1_step x hx) K0 h0
  simpa [U1_tr] using this

lemma tau1_zero (x : ℝ) :
    tau1 x 0 = proj (Real.cos (x / 2) - Real.sin (x / 2)) (h 1 (x / 2)) := by
  rw [tau1, show 2 * 0 = 0 from rfl, show 0 + 1 = 1 from rfl, h0, ← h1' (x / 2)]
  congr 1
  push_cast; ring

lemma fin1 (x : ℝ) (hx : x ≠ 0) : Conv (fun n => 1 + x / Utrunc n 0 x) (endv x) := by
  have h1 := Conv_g 1 x hx _ _ (conv1 x hx)
  have hpq : Real.cos (x / 2) - Real.sin (x / 2) ≠ 0 ∨ h 1 (x / 2) ≠ 0 := by
    by_cases hh : h 1 (x / 2) = 0
    · left
      have S := h1' (x / 2)
      rw [hh, mul_zero] at S
      rw [← S, sub_zero]
      intro hc
      have := Real.sin_sq_add_cos_sq (x / 2)
      rw [← S, hc] at this
      norm_num at this
    · right; exact hh
  have s1 := phat_proj 1 x _ _ hx hpq
  rw [tau1_zero, s1.1] at h1
  have e : proj (1 * (Real.cos (x / 2) - Real.sin (x / 2)) + x * h 1 (x / 2))
      (Real.cos (x / 2) - Real.sin (x / 2)) = endv x := by
    rw [endv]
    congr 1
    linear_combination (2 : ℝ) * h1' (x / 2)
  rw [e] at h1
  exact h1



/-! assembly -/

lemma trig_cos (x : ℝ) :
    Real.cos x = (Real.cos (x / 2) - Real.sin (x / 2)) * (Real.cos (x / 2) + Real.sin (x / 2)) := by
  have h1 := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [h1]
  linear_combination h2

lemma trig_sin (x : ℝ) : Real.sin x + 1 = (Real.cos (x / 2) + Real.sin (x / 2)) ^ 2 := by
  have h1 := Real.sin_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [h1]
  linear_combination (-1 : ℝ) * h2

lemma endv_some (x : ℝ) (hc : Real.cos x ≠ 0) :
    endv x = some (Real.tan x + 1 / Real.cos x) := by
  have e := trig_cos x
  have hm : Real.cos (x / 2) - Real.sin (x / 2) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e; exact hc e
  have hp : Real.cos (x / 2) + Real.sin (x / 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e; exact hc e
  rw [endv, proj_some _ _ hm]
  congr 1
  rw [Real.tan_eq_sin_div_cos, ← add_div, trig_sin, e]
  field_simp

lemma endv_none (x : ℝ) (hs : Real.sin x = 1) : endv x = none := by
  have h1 := Real.sin_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, hs] at h1
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  have h3 : (Real.cos (x / 2) - Real.sin (x / 2)) ^ 2 = 0 := by linear_combination h2 + h1
  have h4 : Real.cos (x / 2) - Real.sin (x / 2) = 0 := by simpa using h3
  simp [endv, proj, h4]

lemma ends_some (x : ℝ) (hs : Real.sin x ≠ 1) : ends x = some (1 / (1 - Real.sin x)) := by
  rw [ends, proj_some _ _ (sub_ne_zero.2 (Ne.symm hs))]

lemma ends_none (x : ℝ) (hs : Real.sin x = 1) : ends x = none := by
  simp [ends, proj, hs]

lemma conv_some {u : ℕ → ℝ} {τ : Option ℝ} {t : ℝ} (hc : Conv u τ) (e : τ = some t) :
    Tendsto u atTop (𝓝 t) := by
  subst e; exact hc.1

lemma conv_none {u : ℕ → ℝ} {τ : Option ℝ} (hc : Conv u τ) (e : τ = none) :
    Tendsto (fun n => |u n|) atTop atTop := by
  subst e; exact hc

lemma ne_zero_of_sin (x : ℝ) (hs : Real.sin x = 1) : x ≠ 0 := by
  rintro rfl; simp at hs

theorem main_proof :
    (∀ x : ℝ, Real.cos x ≠ 0 →
      Filter.Tendsto (fun n => val1 n x) Filter.atTop (nhds (Real.tan x + 1 / Real.cos x))) ∧
    (∀ x L : ℝ, Real.cos x ≠ 0 →
      Filter.Tendsto (fun n => Utrunc n 0 x) Filter.atTop (nhds L) →
      Real.tan x + 1 / Real.cos x = 1 + x / L) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val2 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val3 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val4 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val5 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 →
      Filter.Tendsto (fun n => val6 n x) Filter.atTop (nhds (Real.tan x + 1 / Real.cos x))) ∧
    (∀ x : ℝ, Real.sin x = 1 →
      Filter.Tendsto (fun n => |val1 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val2 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val3 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val4 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val5 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val6 n x|) Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hc
    by_cases hx : x = 0
    · subst hx; simp [val1]
    · exact conv_some (fin1 x hx) (endv_some x hc)
  · intro x L hc hL
    by_cases hx : x = 0
    · subst hx; simp
    · have c1 := conv1 x hx
      rw [tau1_zero] at c1
      have e := trig_cos x
      have hm : Real.cos (x / 2) - Real.sin (x / 2) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at e; exact hc e
      by_cases hh : h 1 (x / 2) = 0
      · exfalso
        have c2 := conv_none c1 (by simp [proj, hh])
        exact not_tendsto_nhds_of_tendsto_atTop c2 _ hL.abs
      · have c2 := conv_some c1 (proj_some _ _ hh)
        have hLe := tendsto_nhds_unique hL c2
        have hL0 : L ≠ 0 := by rw [hLe]; exact div_ne_zero hm hh
        have c3 : Tendsto (fun n => 1 + x / Utrunc n 0 x) atTop (𝓝 (1 + x / L)) :=
          (tendsto_const_nhds.div hL hL0).const_add 1
        exact tendsto_nhds_unique (conv_some (fin1 x hx) (endv_some x hc)) c3
  · intro x hs
    by_cases hx : x = 0
    · subst hx; simp [val2]
    · exact conv_some (fin2 x hx) (ends_some x hs)
  · intro x hs
    by_cases hx : x = 0
    · subst hx; simp [val3]
    · exact conv_some (fin3 x hx) (ends_some x hs)
  · intro x hs
    by_cases hx : x = 0
    · subst hx; simp [val4]
    · exact conv_some (fin4 x hx) (ends_some x hs)
  · intro x hs
    by_cases hx : x = 0
    · subst hx; simp [val5]
    · exact conv_some (fin5 x hx) (ends_some x hs)
  · intro x hc
    by_cases hx : x = 0
    · subst hx; simp [val6]
    · exact conv_some (fin6 x hx) (endv_some x hc)
  · intro x hs
    have hx := ne_zero_of_sin x hs
    exact ⟨conv_none (fin1 x hx) (endv_none x hs), conv_none (fin2 x hx) (ends_none x hs),
      conv_none (fin3 x hx) (ends_none x hs), conv_none (fin4 x hx) (ends_none x hs),
      conv_none (fin5 x hx) (ends_none x hs), conv_none (fin6 x hx) (endv_none x hs)⟩

end OMA.P_oeis_a000111_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a000111_c2.main := OMA.P_oeis_a000111_c2.main_proof
