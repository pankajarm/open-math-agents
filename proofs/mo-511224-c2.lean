import OMAStatements.S_mo_511224_c2
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_511224_c2 MeasureTheory Finset
open scoped unitInterval

private abbrev SqI := I × I

private noncomputable def sqxy (z : SqI) := ((z.1 : ℝ) * (z.2 : ℝ))^2

private noncomputable def remG (n : ℕ) (z : SqI) :=
  (1 - sqxy z)^n / (2^n * (1 + sqxy z))

private lemma measRem (n : ℕ) : Integrable (remG n) volume := by
  have hc : Continuous sqxy := by unfold sqxy; fun_prop
  have hd (z : SqI) : 2^n * (1 + sqxy z) ≠ 0 := by unfold sqxy; positivity
  exact (Continuous.div ((continuous_const.sub hc).pow n)
    (continuous_const.mul (continuous_const.add hc)) hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma momentI (n : ℕ) : (∫ x : I, (x : ℝ)^n) = 1 / ((n : ℝ)+1) := by
  rw [integral_subtype measurableSet_Icc (fun x : ℝ => x^n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp [integral_pow]

private lemma momentOpp (n : ℕ) : (∫ z : SqI, (1 - (z.1 : ℝ))^n) = 1 / ((n : ℝ)+1) := by
  have h := integral_fun_fst (μ := (volume : Measure I)) (ν := (volume : Measure I))
    (fun x : I => (1 - (x : ℝ))^n)
  change (∫ z : I × I, (1 - (z.1 : ℝ))^n ∂volume.prod volume) = _
  rw [h, integral_subtype measurableSet_Icc (fun x : ℝ => (1-x)^n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) 1]
  simp [integral_pow]

private lemma momentSq (k : ℕ) :
    (∫ z : SqI, sqxy z^k) = (1 / (2 * (k : ℝ)+1))^2 := by
  have h := integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
    (fun x : I => (x : ℝ)^(2*k)) (fun x : I => (x : ℝ)^(2*k))
  simp_rw [sqxy, ← pow_mul, mul_pow]
  refine h.trans ?_
  simp [momentI, sq]

private lemma eulerTerm (n : ℕ) :
    (∫ z : SqI, (1 - sqxy z)^n / 2^(n+1)) =
      ∑ k ∈ range (n+1), (-1 : ℝ)^k * n.choose k * (1 / (2 * (k : ℝ) + 1))^2 / 2^(n+1) := by
  let f := fun (k : ℕ) (z : SqI) => (-1 : ℝ)^k * n.choose k * sqxy z^k / 2^(n+1)
  have hi (k : ℕ) (_ : k ∈ range (n+1)) : Integrable (f k) volume :=
    (show Continuous (f k) by unfold f sqxy; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : (fun z : SqI => (1 - sqxy z)^n / 2^(n+1)) =
      (fun z : SqI => ∑ k ∈ range (n+1), f k z) := by
    funext z
    rw [show 1 - sqxy z = (-1) * sqxy z + 1 by ring, add_pow, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    unfold f
    rw [mul_pow, one_pow]
    ring
  rw [hp, integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [integral_div, integral_const_mul, momentSq]

private lemma errorG (n : ℕ) : G - approxG n = ∫ z, remG n z := by
  induction n with
  | zero => simp [G, approxG, remG, sqxy]
  | succ n ih =>
    rw [show approxG (n+1) = approxG n +
      ∫ z : SqI, (1 - sqxy z)^n / 2^(n+1) by rw [eulerTerm]; exact Finset.sum_range_succ _ _,
      ← sub_sub, ih]
    have hi : Integrable (fun z : SqI => (1 - sqxy z)^n / 2^(n+1)) volume :=
      (show Continuous _ by unfold sqxy; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (measRem n) hi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    have hp : 0 < 1 + sqxy z := by unfold sqxy; positivity
    simp only [remG, pow_succ]
    field_simp
    ring

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_511224_c2.main := by
  have hxy (z : SqI) : 0 ≤ sqxy z ∧ sqxy z ≤ (z.1 : ℝ) := by
    let x := (z.1 : ℝ)
    let y := (z.2 : ℝ)
    have h : 0 ≤ x * y := mul_nonneg z.1.2.1 z.2.2.1
    have h' : x * y ≤ x := mul_le_of_le_one_right z.1.2.1 z.2.2.2
    exact ⟨sq_nonneg _, by rw [sqxy, sq]; exact (mul_le_of_le_one_right h (h'.trans z.1.2.2)).trans h'⟩
  have lo (n : ℕ) : 1 / (2^(n+1) * ((n : ℝ)+1)) ≤ G - approxG n := by
    have hi : Integrable (fun z : SqI => (1 - (z.1 : ℝ))^n / 2^(n+1)) volume :=
      (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [errorG, mul_comm, ← div_div, ← momentOpp, ← integral_div]
    refine integral_mono hi (measRem n) fun z => ?_
    unfold remG
    apply div_le_div₀
    · exact pow_nonneg (sub_nonneg.mpr ((hxy z).2.trans z.1.2.2)) _
    · exact pow_le_pow_left₀ (sub_nonneg.mpr z.1.2.2) (sub_le_sub_left (hxy z).2 _) _
    · have h := (hxy z).1
      positivity
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith [(hxy z).2, z.1.2.2]) (by positivity)
  refine ⟨fun n => ⟨lo n, ?_⟩, ?_⟩
  · rw [errorG]
    have h : (∫ _ : SqI, (1 / (2 : ℝ)^n)) = 1 / (2 : ℝ)^n := by simp
    rw [← h]
    refine integral_mono (measRem n) (integrable_const _) fun z => ?_
    unfold remG
    apply div_le_div₀
    · exact zero_le_one
    · exact pow_le_one₀ (sub_nonneg.mpr ((hxy z).2.trans z.1.2.2)) (sub_le_self _ (hxy z).1)
    · positivity
    · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (hxy z).1)
  · intro m D hd hdiv
    have hdc : (2 : ℝ)^(m+1) * (2*(m:ℝ)+1)^2 ≤ D := by
      exact_mod_cast Nat.le_of_dvd hd hdiv
    apply le_trans _ (mul_le_mul hdc (lo (m+1)) (by positivity) (by positivity))
    push_cast
    rw [pow_succ (2 : ℝ) (m+1)]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
