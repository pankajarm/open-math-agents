import OMAStatements.S_mo_449250_c2
import Mathlib

namespace W30I
open OMA.S_mo_449250_c2 MeasureTheory Set
open scoped NNReal

lemma score_meas (n : ℕ) : Measurable fun p : ℝ≥0 × (Fin n → ℝ≥0) => score n p.1 p.2 := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h0 : Measurable fun p : ℝ≥0 × (Fin (n + 1) → ℝ≥0) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable fun p : ℝ≥0 × (Fin (n + 1) → ℝ≥0) => (p.1 + p.2 0, fun i : Fin n => p.2 i.succ) :=
      (measurable_fst.add h0).prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    exact Measurable.ite (measurableSet_le h0 measurable_fst) (ih.comp h1) measurable_const

lemma score_le (n : ℕ) (x : ℝ≥0) (v : Fin n → ℝ≥0) : score n x v ≤ 2 ^ n * x := by
  induction n generalizing x with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    split_ifs with h
    · refine (ih _ _).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [two_mul]; exact add_le_add_right h x
    · exact zero_le

variable (D : Measure ℝ≥0) [IsProbabilityMeasure D]

/-- Expected score from `x` with `n` numbers to come. -/
noncomputable def V (n : ℕ) (x : ℝ≥0) : ℝ := ∫ v, (score n x v : ℝ) ∂(Measure.pi fun _ : Fin n => D)

lemma V_nonneg (n : ℕ) (x : ℝ≥0) : 0 ≤ V D n x := integral_nonneg fun _ => NNReal.coe_nonneg _

lemma V_zero (x : ℝ≥0) : V D 0 x = x := by simp [V, score]

/-- Conditioning on the first number. -/
lemma V_succ (n : ℕ) (x : ℝ≥0) : V D (n + 1) x = ∫ y, (if y ≤ x then V D n (x + y) else 0) ∂D := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D) 0
  let F : ℝ≥0 × (Fin n → ℝ≥0) → ℝ := fun p => ((if p.1 ≤ x then score n (x + p.1) p.2 else 0 : ℝ≥0) : ℝ)
  have hF : Measurable F := by
    refine measurable_coe_nnreal_real.comp (Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const)
    exact (score_meas n).comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hint : Integrable F (D.prod (Measure.pi fun _ : Fin n => D)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable ((2 ^ (n + 1) * x : ℝ≥0) : ℝ) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
    split_ifs with h
    · refine (score_le n _ _).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [two_mul]; exact add_le_add_right h x
    · exact zero_le
  have h1 : V D (n + 1) x = ∫ p, F p ∂(D.prod (Measure.pi fun _ : Fin n => D)) := by
    rw [← hmp.integral_comp' F]
    rfl
  rw [h1, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases h : y ≤ x <;> simp [F, h, V]

/-- The truncated mean `E min(Y, x)`. -/
noncomputable def T (x : ℝ≥0) : ℝ := ∫ y, ((min y x : ℝ≥0) : ℝ) ∂D

lemma T_int (x : ℝ≥0) : Integrable (fun y : ℝ≥0 => ((min y x : ℝ≥0) : ℝ)) D := by
  refine Integrable.of_bound (measurable_coe_nnreal_real.comp (measurable_id.min measurable_const)).aestronglyMeasurable
    (x : ℝ) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
  exact min_le_right _ _

lemma T_le (x : ℝ≥0) : T D x ≤ x := by
  have := integral_mono (μ := D) (T_int D x) (integrable_const (x : ℝ)) fun y => NNReal.coe_le_coe.2 (min_le_right y x)
  simpa [T] using this

lemma ind_int (x : ℝ≥0) : Integrable (indicator (Ioi x) (fun _ => (1 : ℝ))) D :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Ioi

lemma ind_val (x : ℝ≥0) : ∫ z, indicator (Ioi x) (fun _ => (1 : ℝ)) z ∂D = D.real (Ioi x) := by
  rw [integral_indicator_const _ measurableSet_Ioi]; simp

/-- The truncated mean is concave. -/
lemma T_add (x y : ℝ≥0) : T D (x + y) ≤ T D x + y * D.real (Ioi x) := by
  have hi := ((ind_int D x).const_mul (y : ℝ))
  have h : T D (x + y) ≤ ∫ z, (((min z x : ℝ≥0) : ℝ) + y * indicator (Ioi x) (fun _ => (1 : ℝ)) z) ∂D := by
    refine integral_mono (T_int D _) ((T_int D x).add hi) fun z => ?_
    by_cases hz : x < z
    · have e : min z x = x := min_eq_right hz.le
      simp only [Pi.add_apply, indicator_of_mem (show z ∈ Ioi x from hz), e, mul_one, ← NNReal.coe_add, NNReal.coe_le_coe]
      exact min_le_right _ _
    · have e : min z x = z := min_eq_left (not_lt.1 hz)
      simp only [Pi.add_apply, indicator_of_notMem (show z ∉ Ioi x from hz), e, mul_zero, add_zero, NNReal.coe_le_coe]
      exact min_le_left _ _
  rw [integral_add (T_int D x) hi, integral_const_mul, ind_val] at h
  exact h

/-- One step of the induction, with the loss term kept. -/
lemma step (n : ℕ) (x : ℝ≥0) (ih : ∀ z, V D n z ≤ z + n * T D z) :
    V D (n + 1) x ≤ x + (n + 1) * T D x - 2 * x * D.real (Ioi x) := by
  rw [V_succ]
  set h := D.real (Ioi x) with hh
  have h0 : 0 ≤ h := measureReal_nonneg
  let I : ℝ≥0 → ℝ := indicator (Ioi x) (fun _ => (1 : ℝ))
  have iI : Integrable I D := ind_int D x
  have iT := T_int D x
  -- on `y ≤ x` we have `y = min y x - x I y` and `1 = 1 - I y`
  have hb : ∫ y, (if y ≤ x then V D n (x + y) else 0) ∂D ≤
      ∫ y, ((x + n * T D x) * (1 - I y) + (1 + n * h) * (((min y x : ℝ≥0) : ℝ) - x * I y)) ∂D := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) ?_ (ae_of_all _ fun y => ?_)
    · simp only [Pi.zero_apply]; split_ifs
      · exact V_nonneg D n _
      · exact le_rfl
    · exact (((integrable_const _).sub iI).const_mul _).add ((iT.sub (iI.const_mul _)).const_mul _)
    · by_cases hy : y ≤ x
      · have e1 : I y = 0 := indicator_of_notMem (show y ∉ Ioi x from not_lt.2 hy) _
        simp only [hy, if_true, e1, min_eq_left hy]
        have a1 := ih (x + y)
        have a2 := mul_le_mul_of_nonneg_left (T_add D x y) (Nat.cast_nonneg (α := ℝ) n)
        rw [NNReal.coe_add] at a1
        rw [← hh] at a2
        linarith
      · have e1 : I y = 1 := indicator_of_mem (show y ∈ Ioi x from not_le.1 hy) _
        simp only [hy, if_false, e1, min_eq_right (not_le.1 hy).le]
        linarith
  refine hb.trans ?_
  have j1 : Integrable (fun y => (x + n * T D x) * (1 - I y)) D := ((integrable_const _).sub iI).const_mul _
  have j2 : Integrable (fun y => (1 + n * h) * (((min y x : ℝ≥0) : ℝ) - x * I y)) D := (iT.sub (iI.const_mul _)).const_mul _
  have vI : ∫ y, I y ∂D = h := ind_val D x
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_sub (integrable_const _) iI,
    integral_sub iT (iI.const_mul _), integral_const_mul, vI]
  change _ * (∫ _, (1 : ℝ) ∂D - h) + (1 + n * h) * (T D x - x * h) ≤ _
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hx := NNReal.coe_nonneg x
  have : 0 ≤ (n : ℝ) * x * h ^ 2 := by positivity
  nlinarith

lemma bound (n : ℕ) : ∀ x, V D n x ≤ x + n * T D x := by
  induction n with
  | zero => intro x; rw [V_zero]; simp
  | succ n ih =>
    intro x
    have h1 := step D n x ih
    have h2 : 0 ≤ 2 * (x : ℝ) * D.real (Ioi x) := by positivity
    push_cast
    linarith

lemma point (hD : D {1} = 1) (n : ℕ) : ∀ x : ℝ≥0, 1 ≤ x → V D n x = x + n := by
  have hae : ∀ᵐ y ∂D, y = 1 := by
    have := (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℝ≥0))).2 hD
    exact this
  induction n with
  | zero => intro x _; rw [V_zero]; simp
  | succ n ih =>
    intro x hx
    rw [V_succ]
    have : ∫ y, (if y ≤ x then V D n (x + y) else 0) ∂D = ∫ _, ((x : ℝ) + 1 + n) ∂D := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, if_pos hx, ih (x + 1) (hx.trans (by simp))]
      simp
    rw [this]
    simp; ring

lemma unique {n : ℕ} (h : V D (n + 1) 1 = (n + 1 : ℕ) + 1) : D {1} = 1 := by
  have h1 := step D n 1 (bound D n)
  have h2 := T_le D 1
  have h3 : 0 ≤ D.real (Ioi (1 : ℝ≥0)) := measureReal_nonneg
  rw [h] at h1
  push_cast at h1 h2
  have h4 : ((n : ℝ) + 1) * (1 - T D 1) + 2 * D.real (Ioi (1 : ℝ≥0)) ≤ 0 := by linarith
  have h5 : 0 ≤ ((n : ℝ) + 1) * (1 - T D 1) := mul_nonneg (by positivity) (by linarith)
  have h6 : D.real (Ioi (1 : ℝ≥0)) = 0 := by linarith
  have h7 : T D 1 = 1 := by
    have : ((n : ℝ) + 1) * (1 - T D 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have a1 : ∀ᵐ y ∂D, y ≤ 1 := by
    have : D (Ioi (1 : ℝ≥0)) = 0 := (measureReal_eq_zero_iff).1 h6
    filter_upwards [compl_mem_ae_iff.2 this] with y hy using not_lt.1 hy
  have a2 : ∀ᵐ y ∂D, (1 : ℝ) - ((min y 1 : ℝ≥0) : ℝ) = 0 := by
    have i : Integrable (fun y : ℝ≥0 => (1 : ℝ) - ((min y 1 : ℝ≥0) : ℝ)) D := (integrable_const _).sub (T_int D 1)
    refine (integral_eq_zero_iff_of_nonneg (fun y => ?_) i).1 ?_
    · have : ((min y 1 : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (min_le_right y 1)
      simpa using this
    · rw [integral_sub (integrable_const _) (T_int D 1)]
      change _ - T D 1 = 0
      rw [h7]; simp
  refine (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℝ≥0))).1 ?_
  change ∀ᵐ y ∂D, y = 1
  filter_upwards [a1, a2] with y h8 h9
  rw [min_eq_left h8] at h9
  exact NNReal.coe_injective (by push_cast; linarith)
end W30I

open OMA.S_mo_449250_c2 W30I in
theorem OMA.solution : type_of% @OMA.S_mo_449250_c2.main := by
  intro N D _
  have h1 := bound D N 1
  have h2 := T_le D 1
  refine ⟨?_, fun hN => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change V D N 1 ≤ _
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N)
    push_cast at h1 h3
    linarith
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hN)
    exact unique D h
  · change V D N 1 = _
    rw [point D h N 1 le_rfl]; push_cast; ring
