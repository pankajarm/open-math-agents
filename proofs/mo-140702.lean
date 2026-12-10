import OMAStatements.S_mo_140702
import Mathlib

namespace OMA.W267_140702
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open OMA.S_mo_140702

theorem beta_int : ∀ (m k : ℕ), ∫ x in (0:ℝ)..1, x^k * (1 - x)^m
    = (k.factorial * m.factorial : ℝ) / (k + m + 1).factorial := by
  intro m
  induction m with
  | zero =>
    intro k
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simp
  | succ m ih =>
    intro k
    have e : ∀ x : ℝ, x^k * (1 - x)^(m+1) = x^k * (1-x)^m - x^(k+1) * (1-x)^m := by
      intro x; ring
    simp only [e]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ih k, ih (k+1)]
    have h1 : k + 1 + m + 1 = (k + (m+1) + 1) := by ring
    rw [h1]
    have h2 : (k + (m + 1) + 1).factorial = (k + m + 2) * (k + m + 1).factorial := by
      rw [show k + (m+1) + 1 = (k + m + 1) + 1 by ring, Nat.factorial_succ]
    rw [h2, Nat.factorial_succ k, Nat.factorial_succ m]
    push_cast
    have : ((k + m + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end OMA.W267_140702

namespace OMA.W267_140702
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open OMA.S_mo_140702

theorem bern_single (q : unitInterval) (b : Bool) :
    bernoulliMeasure true false q {b} =
      if b then ((unitInterval.toNNReal q : NNReal) : ℝ≥0∞)
      else ((unitInterval.toNNReal (unitInterval.symm q) : NNReal) : ℝ≥0∞) := by
  cases b <;> simp [bernoulliMeasure_def]

theorem earlierOnes_succ (w : ℕ → Bool) (n : ℕ) :
    earlierOnes w (n+1) = earlierOnes w n + if w n = true then 1 else 0 := by
  unfold earlierOnes
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem earlierOnes_le (w : ℕ → Bool) (n : ℕ) : earlierOnes w n ≤ n := by
  unfold earlierOnes
  calc _ ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

theorem prod_bern (w : ℕ → Bool) (q : unitInterval) : ∀ n,
    ∏ j ∈ Finset.range n, bernoulliMeasure true false q {w j} =
      ((unitInterval.toNNReal q : NNReal) : ℝ≥0∞)^(earlierOnes w n) *
      ((unitInterval.toNNReal (unitInterval.symm q) : NNReal) : ℝ≥0∞)^(n - earlierOnes w n) := by
  intro n
  induction n with
  | zero => simp [earlierOnes]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, bern_single, earlierOnes_succ]
    have hle := earlierOnes_le w n
    cases h : w n
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [show n + 1 - earlierOnes w n = (n - earlierOnes w n) + 1 by omega, pow_succ]
      ring
    · simp only [if_true]
      rw [show n + 1 - (earlierOnes w n + 1) = n - earlierOnes w n by omega, pow_succ]
      ring

def D (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {v | v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}

def tt (w : ℕ → Bool) (n : ℕ) (j : ℕ) : Set Bool := {if j < n then w j else false}

theorem D_eq (w : ℕ → Bool) (n : ℕ) (h : w n = true) :
    D w n = Set.pi ((Finset.range (n+1) : Finset ℕ) : Set ℕ) (tt w n) := by
  ext v
  simp only [D, tt, Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
    Set.mem_singleton_iff, h, true_and]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    by_cases hjn : j < n
    · simp [hjn, h2 j hjn]
    · have : j = n := by omega
      subst this; simp [h1]
  · intro H
    refine ⟨?_, fun j hj => ?_⟩
    · have := H n (by omega); simpa using this
    · have := H j (by omega); simpa [hj] using this

theorem D_eq' (w : ℕ → Bool) (n : ℕ) (h : w n = false) : D w n = ∅ := by
  ext v; simp [D, h]

theorem D_meas (w : ℕ → Bool) (n : ℕ) : MeasurableSet (D w n) := by
  cases h : w n
  · rw [D_eq' w n h]; exact MeasurableSet.empty
  · rw [D_eq w n h]
    exact MeasurableSet.pi (Set.to_countable _) (fun j _ => measurableSet_singleton _)

theorem D_disj (w : ℕ → Bool) : Pairwise (Function.onFun Disjoint (D w)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  rintro v ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
  rcases lt_or_gt_of_ne hab with h | h
  · have := hb3 a h; rw [ha1, ha2] at this; exact Bool.false_ne_true this
  · have := ha3 b h; rw [hb1, hb2] at this; exact Bool.false_ne_true this

theorem lex_eq (w : ℕ → Bool) : lexBelow w = ⋃ n, D w n := by
  ext v; simp [lexBelow, D]

theorem meas_D (w : ℕ → Bool) (q : unitInterval) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false q) (D w n) =
      if w n = true then
        ((unitInterval.toNNReal q : NNReal) : ℝ≥0∞)^(earlierOnes w n) *
        ((unitInterval.toNNReal (unitInterval.symm q) : NNReal) : ℝ≥0∞)^(n - earlierOnes w n + 1)
      else 0 := by
  cases h : w n
  · rw [D_eq' w n h]; simp
  · rw [D_eq w n h, Measure.infinitePi_pi (t := tt w n) _ (fun j _ => by unfold tt; exact measurableSet_singleton _)]
    simp only [if_true]
    rw [Finset.prod_range_succ]
    have e : ∏ j ∈ Finset.range n, bernoulliMeasure true false q (tt w n j)
        = ∏ j ∈ Finset.range n, bernoulliMeasure true false q {w j} := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [tt, hj]
    rw [e, prod_bern]
    simp only [tt, lt_irrefl, if_false, bern_single, Bool.false_eq_true]
    rw [pow_succ]; ring

end OMA.W267_140702

namespace OMA.W267_140702
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open OMA.S_mo_140702

theorem coef (n k : ℕ) (hk : k ≤ n) :
    ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose k))⁻¹ =
      ENNReal.ofReal ((k.factorial * (n - k + 1).factorial : ℝ) / (k + (n - k + 1) + 1).factorial) := by
  have e1 : k + (n - k + 1) + 1 = n + 2 := by omega
  have e2 : n - k + 1 = n + 1 - k := by omega
  rw [e1, e2]
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
  have hr : ((k.factorial * (n + 1 - k).factorial : ℝ) / (n + 2).factorial)
      = ((n + 2 : ℝ) * ((n + 1).choose k : ℝ))⁻¹ := by
    rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ, ← hc]
    push_cast
    have : ((n + 1).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show k ≤ n + 1 by omega)).ne'
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    have : ((n + 1 - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hr, ENNReal.ofReal_inv_of_pos (by
    have : (0:ℝ) < ((n + 1).choose k : ℝ) := by
      exact_mod_cast (Nat.choose_pos (show k ≤ n + 1 by omega))
    positivity)]
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 2
  · rw [show ((n:ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  · rw [ENNReal.ofReal_natCast]

theorem sol : type_of% @OMA.S_mo_140702.main := by
  intro w
  let g : ℕ → ℝ → ℝ≥0∞ := fun n p => if w n = true then
    ENNReal.ofReal (p^(earlierOnes w n) * (1-p)^(n - earlierOnes w n + 1)) else 0
  have hrhs : EqOn (fun p => biasedDigits p (lexBelow w)) (fun p => ∑' n, g n p) (Ioc (0:ℝ) 1) := by
    intro p hp
    simp only
    unfold biasedDigits
    rw [lex_eq, measure_iUnion (D_disj w) (D_meas w)]
    congr 1; funext n
    rw [meas_D]
    simp only [g]
    split_ifs
    · have hp0 : 0 ≤ p := hp.1.le
      have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
      have hq : projIcc 0 1 zero_le_one p = ⟨p, hp0, hp.2⟩ := projIcc_of_mem _ ⟨hp0, hp.2⟩
      have h1 : ((unitInterval.toNNReal (projIcc 0 1 zero_le_one p) : NNReal) : ℝ≥0∞)
          = ENNReal.ofReal p := by
        rw [ENNReal.ofReal_eq_coe_nnreal hp0, hq]; rfl
      have h2 : ((unitInterval.toNNReal (unitInterval.symm (projIcc 0 1 zero_le_one p)) : NNReal)
          : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hp1, hq]
        congr 1
      rw [h1, h2, ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow hp1,
        ← ENNReal.ofReal_mul (by positivity)]
    · rfl
  rw [setLIntegral_congr_fun measurableSet_Ioc hrhs]
  rw [lintegral_tsum (fun n => by
    simp only [g]
    split_ifs
    · exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    · exact aemeasurable_const)]
  congr 1; funext n
  simp only [g]
  by_cases h : w n = true
  · simp only [h, if_true]
    have hint : IntegrableOn (fun p : ℝ => p^(earlierOnes w n) * (1-p)^(n - earlierOnes w n + 1))
        (Ioc 0 1) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
        (fun p : ℝ => p^(earlierOnes w n) * (1-p)^(n - earlierOnes w n + 1)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun p hp => ?_)
      have : 0 ≤ 1 - p := by linarith [hp.2]
      have : 0 ≤ p := hp.1.le
      simp only [Pi.zero_apply]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le zero_le_one,
      beta_int]
    exact coef n _ (earlierOnes_le w n)
  · simp [h]

end OMA.W267_140702

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := OMA.W267_140702.sol

