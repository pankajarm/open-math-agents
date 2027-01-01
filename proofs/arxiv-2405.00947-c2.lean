import OMAStatements.S_arxiv_2405_00947_c2
import Mathlib

namespace KA2405
open OMA.S_arxiv_2405_00947_c2

lemma cost_eq {q r a b x k : ℝ} (h : a - b * k < 0) :
    dynCost q r a b x k = x ^ 2 * ((q + r * k ^ 2) / (2 * (b * k - a))) := by
  have e : ∀ t : ℝ, q * state a b x k t ^ 2 + r * (-k * state a b x k t) ^ 2 =
      (x ^ 2 * (q + r * k ^ 2)) * Real.exp ((2 * (a - b * k)) * t) := by
    intro t
    have : Real.exp ((2 * (a - b * k)) * t) = Real.exp ((a - b * k) * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; unfold state; ring
  unfold dynCost
  simp only [e]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have h1 : 2 * (a - b * k) ≠ 0 := by linarith
  have h2 : 2 * (b * k - a) ≠ 0 := by linarith
  have h3 : b * k - a ≠ 0 := by linarith
  have h4 : a - b * k ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  have : 2 * (a - b * k) = -(2 * (b * k - a)) := by ring
  rw [this, neg_div_neg_eq]; ring

lemma lqr_stab {q r a b : ℝ} (hq : 0 < q) (hr : 0 < r) (hb : b ≠ 0) :
    b * lqr q r a b - a = √(a ^ 2 + b ^ 2 * q / r) ∧ 0 < √(a ^ 2 + b ^ 2 * q / r) := by
  constructor
  · unfold lqr; field_simp; ring
  · apply Real.sqrt_pos.mpr
    have : 0 < b ^ 2 := by positivity
    positivity

lemma riccati {q r a b : ℝ} (hq : 0 < q) (hr : 0 < r) (hb : b ≠ 0) :
    q = r * lqr q r a b ^ 2 - 2 * a * (r * lqr q r a b / b) := by
  obtain ⟨h1, -⟩ := lqr_stab (a := a) hq hr hb
  have h2 : (b * lqr q r a b - a) ^ 2 = a ^ 2 + b ^ 2 * q / r := by
    rw [h1, Real.sq_sqrt (by positivity)]
  set k := lqr q r a b
  have h3 : b ^ 2 * q / r = b ^ 2 * k ^ 2 - 2 * a * b * k := by linarith [h2]
  have h4 : b ^ 2 * q = (b ^ 2 * k ^ 2 - 2 * a * b * k) * r := by
    rw [← h3]; field_simp
  have h5 : b ^ 2 * q = b ^ 2 * (r * k ^ 2 - 2 * a * (r * k / b)) := by
    rw [h4]; field_simp
  exact mul_left_cancel₀ (by positivity) h5

/-- completing the square -/
lemma square {q r a b k : ℝ} (hq : 0 < q) (hr : 0 < r) (hb : b ≠ 0) (h : a - b * k < 0) :
    (q + r * k ^ 2) / (2 * (b * k - a)) =
      r * lqr q r a b / b + r * (k - lqr q r a b) ^ 2 / (2 * (b * k - a)) := by
  have h2 := riccati (a := a) hq hr hb
  set k₀ := lqr q r a b
  have h3 : b * k - a ≠ 0 := by linarith
  have h4 : q + r * k ^ 2 = 2 * (b * k - a) * (r * k₀ / b) + r * (k - k₀) ^ 2 := by
    rw [h2]; field_simp; ring
  rw [h4, add_div, mul_div_cancel_left₀ _ (by simpa using h3)]

end KA2405

open KA2405 OMA.S_arxiv_2405_00947_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947_c2.main := by
  intro p lo iD β γ q r a b x₀ hbox hγ hγ1 hq hr ha hb hx hb0 K J
  have hst : ∀ i ∈ Set.Icc lo iD, a i - b i * K i < 0 := by
    intro i hi
    obtain ⟨h1, h2⟩ := lqr_stab (a := a i) hq hr (hb0 i hi)
    have : b i * K i - a i = _ := h1
    linarith
  have hval : ∀ i ∈ Set.Icc lo iD,
      dynCost q r (a i) (b i) (x₀ i) (K i) = x₀ i ^ 2 * (r * K i / b i) := by
    intro i hi
    rw [cost_eq (hst i hi), square hq hr (hb0 i hi) (hst i hi)]
    simp [K]
  have hdiff : ∀ i ∈ Set.Icc lo iD, ∀ k, a i - b i * k < 0 →
      dynCost q r (a i) (b i) (x₀ i) k = dynCost q r (a i) (b i) (x₀ i) (K i) +
        x₀ i ^ 2 * (r * (k - K i) ^ 2 / (2 * (b i * k - a i))) := by
    intro i hi k hk
    rw [hval i hi, cost_eq hk, square hq hr (hb0 i hi) hk]; ring
  have hle : ∀ i ∈ Set.Icc lo iD, ∀ k, a i - b i * k < 0 →
      dynCost q r (a i) (b i) (x₀ i) (K i) ≤ dynCost q r (a i) (b i) (x₀ i) k := by
    intro i hi k hk
    rw [hdiff i hi k hk]
    have : 0 < b i * k - a i := by linarith
    have : 0 ≤ x₀ i ^ 2 * (r * (k - K i) ^ 2 / (2 * (b i * k - a i))) := by positivity
    linarith
  refine ⟨fun i hi => ⟨hst i hi, hval i hi, fun k hk => ⟨hle i hi k hk, fun h0 hne => ?_⟩⟩, ?_, ?_⟩
  · rw [hdiff i hi k hk]
    have h1 : 0 < b i * k - a i := by linarith
    have h2 : 0 < (k - K i) ^ 2 := by
      have := sub_ne_zero.mpr hne
      positivity
    have : 0 < x₀ i ^ 2 * (r * (k - K i) ^ 2 / (2 * (b i * k - a i))) := by positivity
    linarith
  · have hKc : ContinuousOn K (Set.Icc lo iD) := by
      refine ContinuousOn.div (ha.add (ContinuousOn.sqrt ?_)) hb hb0
      exact (ha.pow 2).add (((hb.pow 2).mul continuousOn_const).div_const r)
    have hF : ContinuousOn (fun i => (1 - γ) * (x₀ i ^ 2 * (r * K i / b i)) + γ * incentive β iD i)
        (Set.Icc lo iD) := by
      refine (continuousOn_const.mul ((hx.pow 2).mul
        ((continuousOn_const.mul hKc).div hb hb0))).add (Continuous.continuousOn ?_)
      unfold incentive; fun_prop
    obtain ⟨i, hi, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨iD, hbox, le_rfl⟩ hF
    refine ⟨i, hi, fun i' hi' k hk => ?_⟩
    have h1 := hmin hi'
    simp only [Set.mem_ofPred_eq] at h1
    rw [← hval i hi, ← hval i' hi'] at h1
    have h2 := mul_le_mul_of_nonneg_left (hle i' hi' k hk) (sub_nonneg.mpr hγ1)
    simp only [J]
    linarith
  · intro i hi hopt
    have h := hopt iD ⟨hbox, le_rfl⟩ (K iD) (hst iD ⟨hbox, le_rfl⟩)
    have h0 : incentive β iD iD = 0 := by simp [incentive]
    simp only [J, h0, mul_zero, add_zero] at h
    linarith
