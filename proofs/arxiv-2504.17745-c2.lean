import OMAStatements.S_arxiv_2504_17745_c2
import Mathlib

namespace BurgersFront
open OMA.S_arxiv_2504_17745_c2 Real MeasureTheory intervalIntegral

/-- differentiation under the integral for exponentials -/
lemma deriv_exp_int {w α β : ℝ → ℝ} (hw : Continuous w) (hα : Continuous α) (hβ : Continuous β) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ l in (0:ℝ)..1, w l * exp (s * α l + β l))
      (∫ l in (0:ℝ)..1, w l * α l * exp (s₀ * α l + β l)) s₀ := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s l => w l * exp (s * α l + β l)) (F' := fun s l => w l * α l * exp (s * α l + β l))
    (bound := fun l => |w l * α l| * exp ((|s₀| + 1) * |α l| + β l))
    (Metric.ball_mem_nhds s₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun s => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun l _ s hs => ?_
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_exp]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (add_le_add ?_ le_rfl)) (abs_nonneg _)
    have h1 : |s| ≤ |s₀| + 1 := by
      rw [Metric.mem_ball, dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s s₀; linarith
    calc s * α l ≤ |s * α l| := le_abs_self _
      _ = |s| * |α l| := abs_mul _ _
      _ ≤ _ := by gcongr
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun l _ s _ => ?_
    have := ((((hasDerivAt_id s).mul_const (α l)).add_const (β l)).exp).const_mul (w l)
    exact this.congr_deriv (by simp; ring)

noncomputable def J (k n : ℕ) (t x : ℝ) : ℝ := ∫ l in (0:ℝ)..1, (1 - l) ^ k * l ^ n * exp (l * x + l ^ 2 * t)

lemma J_x (k n : ℕ) (t x : ℝ) : HasDerivAt (J k n t) (J k (n + 1) t x) x := by
  have := deriv_exp_int (w := fun l => (1 - l) ^ k * l ^ n) (α := fun l => l) (β := fun l => l ^ 2 * t)
    (by fun_prop) (by fun_prop) (by fun_prop) x
  convert this using 1
  · ext x; unfold J; simp only [mul_comm]
  · unfold J; refine integral_congr fun l _ => ?_
    rw [pow_succ, mul_comm x l]; ring

lemma J_t (k n : ℕ) (t x : ℝ) : HasDerivAt (fun t => J k n t x) (J k (n + 2) t x) t := by
  have := deriv_exp_int (w := fun l => (1 - l) ^ k * l ^ n) (α := fun l => l ^ 2) (β := fun l => l * x)
    (by fun_prop) (by fun_prop) (by fun_prop) t
  convert this using 1
  · ext x; unfold J; refine integral_congr fun l _ => ?_
    rw [add_comm, mul_comm (l ^ 2)]
  · unfold J; refine integral_congr fun l _ => ?_
    rw [pow_add, add_comm (l * x), mul_comm (l ^ 2)]; ring

lemma J_nonneg (k n : ℕ) (t x : ℝ) : 0 ≤ J k n t x := by
  refine integral_nonneg (by norm_num) fun l hl => ?_
  have h1 := hl.1; have h2 : 0 ≤ 1 - l := by linarith [hl.2]
  positivity

/-- Cole-Hopf: abstract form -/
lemma cole_hopf {P P1 P2 P3 : ℝ → ℝ → ℝ} (hP : ∀ t x, 0 < P t x)
    (h1 : ∀ t x, HasDerivAt (P t) (P1 t x) x) (h2 : ∀ t x, HasDerivAt (P1 t) (P2 t x) x)
    (h3 : ∀ t x, HasDerivAt (P2 t) (P3 t x) x) (ht : ∀ t x, HasDerivAt (fun s => P s x) (P2 t x) t)
    (ht1 : ∀ t x, HasDerivAt (fun s => P1 s x) (P3 t x) t) :
    IsBurgersSolution (fun t x => -2 * (P1 t x / P t x)) := by
  intro t x
  have dx : ∀ y, HasDerivAt (fun x => -2 * (P1 t x / P t x))
      (-2 * ((P2 t y * P t y - P1 t y * P1 t y) / P t y ^ 2)) y := fun y =>
    ((h2 t y).div (h1 t y) (hP t y).ne').const_mul _
  have hd : deriv (fun x => -2 * (P1 t x / P t x)) =
      fun y => -2 * ((P2 t y * P t y - P1 t y * P1 t y) / P t y ^ 2) := funext fun y => (dx y).deriv
  have hp := (hP t x).ne'
  have d3 := ((((h3 t x).mul (h1 t x)).sub ((h2 t x).mul (h2 t x))).div ((h1 t x).pow 2) (pow_ne_zero 2 hp)).const_mul (-2)
  have d4 : HasDerivAt (deriv (fun x => -2 * (P1 t x / P t x)))
      (-2 * (((P3 t x * P t x + P2 t x * P1 t x - (P2 t x * P1 t x + P1 t x * P2 t x)) * P t x ^ 2
        - (P2 t x * P t x - P1 t x * P1 t x) * (2 * P t x * P1 t x)) / (P t x ^ 2) ^ 2)) x := by
    rw [hd]; exact d3.congr_deriv (by simp)
  refine ⟨_, _, _, ((ht1 t x).div (ht t x) hp).const_mul _, dx x, d4, ?_⟩
  field_simp
  ring

noncomputable def P (k n : ℕ) (t x : ℝ) : ℝ := exp t * (exp x + (-1) ^ n * exp (-x)) + J k n t x

lemma P_x (k n : ℕ) (t x : ℝ) : HasDerivAt (P k n t) (P k (n + 1) t x) x := by
  have h := (((hasDerivAt_exp x).add (((hasDerivAt_neg x).exp).const_mul ((-1 : ℝ) ^ n))).const_mul (exp t)).add (J_x k n t x)
  exact h.congr_deriv (by rw [P, pow_succ]; ring)

lemma P_t (k n : ℕ) (t x : ℝ) : HasDerivAt (fun t => P k n t x) (P k (n + 2) t x) t := by
  have h := ((hasDerivAt_exp t).mul_const (exp x + (-1) ^ n * exp (-x))).add (J_t k n t x)
  exact h.congr_deriv (by rw [P, pow_add]; ring)

lemma P_pos (k : ℕ) (t x : ℝ) : 0 < P k 0 t x := by
  have := J_nonneg k 0 t x
  have := exp_pos t; have := exp_pos x; have := exp_pos (-x)
  unfold P; positivity

noncomputable def sol (k : ℕ) (t x : ℝ) : ℝ := -2 * (P k 1 t x / P k 0 t x)

lemma sol_burgers (k : ℕ) : IsBurgersSolution (sol k) :=
  cole_hopf (P_pos k) (P_x k 0) (P_x k 1) (P_x k 2) (P_t k 0) (P_t k 1)

lemma front_burgers : IsBurgersSolution (fun _ => front) := by
  have h : IsBurgersSolution (fun t x => -2 * ((exp t * (exp x - exp (-x))) / (exp t * (exp x + exp (-x))))) := by
    have d1 : ∀ t x, HasDerivAt (fun x => exp t * (exp x + exp (-x))) (exp t * (exp x - exp (-x))) x := fun t x =>
      (((hasDerivAt_exp x).add ((hasDerivAt_neg x).exp)).const_mul (exp t)).congr_deriv (by ring)
    have d2 : ∀ t x, HasDerivAt (fun x => exp t * (exp x - exp (-x))) (exp t * (exp x + exp (-x))) x := fun t x =>
      (((hasDerivAt_exp x).sub ((hasDerivAt_neg x).exp)).const_mul (exp t)).congr_deriv (by ring)
    exact cole_hopf (P := fun t x => exp t * (exp x + exp (-x))) (P1 := fun t x => exp t * (exp x - exp (-x)))
      (P2 := fun t x => exp t * (exp x + exp (-x))) (P3 := fun t x => exp t * (exp x - exp (-x)))
      (fun t x => by positivity) d1 d2 d1 (fun t x => (hasDerivAt_exp t).mul_const _) (fun t x => (hasDerivAt_exp t).mul_const _)
  convert h using 3 with t x
  rw [front, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have := exp_pos t; have := exp_pos x; have := exp_pos (-x)
  field_simp

lemma int_exp {r : ℝ} (hr : 0 < r) : ∫ l in (0:ℝ)..1, exp (-((1 - l) * r)) ≤ 1 / r := by
  have h : ∀ l ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun l => exp (-((1 - l) * r)) / r) (exp (-((1 - l) * r))) l := by
    intro l _
    have := ((((hasDerivAt_id l).const_sub 1).mul_const r).neg.exp).div_const r
    exact this.congr_deriv (by simp; field_simp)
  rw [integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp
  positivity

lemma int_pow_exp (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ l in (0:ℝ)..1, (1 - l) ^ k * exp (-((1 - l) * r)) ≤ (k.factorial * 2 ^ (k + 1)) / r ^ (k + 1) := by
  have h : ∀ l ∈ Set.Icc (0:ℝ) 1, (1 - l) ^ k * exp (-((1 - l) * r)) ≤
      (k.factorial * 2 ^ k / r ^ k) * exp (-((1 - l) * (r / 2))) := by
    intro l hl
    have h0 : 0 ≤ 1 - l := by linarith [hl.2]
    have h1 := Real.pow_div_factorial_le_exp ((1 - l) * (r / 2)) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at h1
    have e : exp (-((1 - l) * r)) = exp (-((1 - l) * (r / 2))) * exp (-((1 - l) * (r / 2))) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp ((1 - l) * (r / 2)) * exp (-((1 - l) * (r / 2))) = 1 := by rw [← exp_add]; simp
    have e3 : (1 - l) ^ k = ((1 - l) * (r / 2)) ^ k * (2 ^ k / r ^ k) := by
      rw [← div_pow, ← mul_pow]; congr 1; field_simp
    rw [e, e3]
    calc _ ≤ (exp ((1 - l) * (r / 2)) * k.factorial) * (2 ^ k / r ^ k) *
          (exp (-((1 - l) * (r / 2))) * exp (-((1 - l) * (r / 2)))) := by gcongr
      _ = (exp ((1 - l) * (r / 2)) * exp (-((1 - l) * (r / 2)))) * (k.factorial * (2 ^ k / r ^ k) * exp (-((1 - l) * (r / 2)))) := by ring
      _ = _ := by rw [e2]; ring
  refine (integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) h).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have := int_exp (r := r / 2) (by positivity)
  calc _ ≤ (k.factorial * 2 ^ k / r ^ k) * (1 / (r / 2)) := by gcongr
    _ = _ := by rw [pow_succ, pow_succ]; field_simp

/-- the difference to the front -/
lemma diff_eq (k : ℕ) (t x : ℝ) : sol k t x - front x =
    -2 * (J k 1 t x * cosh x - J k 0 t x * sinh x) / (cosh x * (2 * exp t * cosh x + J k 0 t x)) := by
  have hJ := J_nonneg k 0 t x
  have hc := cosh_pos x
  have he := exp_pos t
  have e1 : P k 1 t x = 2 * exp t * sinh x + J k 1 t x := by rw [P, sinh_eq]; ring
  have e0 : P k 0 t x = 2 * exp t * cosh x + J k 0 t x := by rw [P, cosh_eq]; ring
  have hP : 0 < 2 * exp t * cosh x + J k 0 t x := by positivity
  rw [sol, front, e1, e0, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

lemma upper (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hr : 0 < |x| + t) :
    |sol k t x - front x| ≤ (4 * (k.factorial * 2 ^ (k + 1))) / (|x| + t) ^ (k + 1) := by
  have hJ := J_nonneg k 0 t x
  have hc := cosh_pos x
  have he := exp_pos t
  have hch : exp |x| ≤ 2 * cosh x := by
    rw [← cosh_abs, cosh_eq]; linarith [exp_pos (-|x|)]
  have hsh : |sinh x| ≤ cosh x := by
    rw [abs_le, sinh_eq, cosh_eq]; constructor <;> linarith [exp_pos x, exp_pos (-x)]
  -- numerator
  have num : |J k 1 t x * cosh x - J k 0 t x * sinh x| ≤
      (4 * exp t * cosh x ^ 2) * ∫ l in (0:ℝ)..1, (1 - l) ^ k * exp (-((1 - l) * (|x| + t))) := by
    have e : J k 1 t x * cosh x - J k 0 t x * sinh x =
        ∫ l in (0:ℝ)..1, (1 - l) ^ k * (l * cosh x - sinh x) * exp (l * x + l ^ 2 * t) := by
      unfold J
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub]
      · refine integral_congr fun l _ => ?_
        ring
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [e, ← intervalIntegral.integral_const_mul]
    refine (abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun l hl => ?_
    have h0 : 0 ≤ 1 - l := by linarith [hl.2]
    have hl0 := hl.1
    rw [abs_mul, abs_mul, abs_exp, abs_of_nonneg (pow_nonneg h0 k)]
    have b1 : |l * cosh x - sinh x| ≤ 2 * cosh x := by
      have := abs_le.1 hsh
      rw [abs_le]; constructor <;> nlinarith [hl.2]
    have b2 : exp (l * x + l ^ 2 * t) ≤ exp t * (2 * cosh x) * exp (-((1 - l) * (|x| + t))) := by
      have : exp (l * x + l ^ 2 * t) ≤ exp t * exp |x| * exp (-((1 - l) * (|x| + t))) := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        have := mul_le_mul_of_nonneg_left (le_abs_self x) hl0
        have : l ^ 2 * t ≤ l * t := by
          have : l ^ 2 ≤ l := by nlinarith [hl.2]
          gcongr
        linarith
      refine this.trans ?_; gcongr
    calc _ ≤ (1 - l) ^ k * (2 * cosh x) * (exp t * (2 * cosh x) * exp (-((1 - l) * (|x| + t)))) := by gcongr
      _ = _ := by ring
  rw [diff_eq, abs_div, abs_mul, abs_of_pos (a := cosh x * _) (by positivity)]
  have h2 := int_pow_exp k hr
  set I := ∫ l in (0:ℝ)..1, (1 - l) ^ k * exp (-((1 - l) * (|x| + t)))
  rw [div_le_iff₀ (by positivity)]
  have hI : 0 ≤ I := integral_nonneg (by norm_num) fun l hl => by
    have h0 : 0 ≤ 1 - l := by linarith [hl.2]
    positivity
  rw [mul_div_assoc]
  have a2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [a2]
  set K := ((k.factorial : ℝ) * 2 ^ (k + 1)) / (|x| + t) ^ (k + 1)
  calc 2 * |J k 1 t x * cosh x - J k 0 t x * sinh x| ≤ 2 * ((4 * exp t * cosh x ^ 2) * I) := by gcongr
    _ = 4 * I * (cosh x * (2 * exp t * cosh x + 0)) := by ring
    _ ≤ _ := by gcongr

lemma lower (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (exp (-1) / (3 * 2 ^ (k + 1) * (k + 1))) / t ^ (k + 1) ≤ |sol k t 0 - front 0| := by
  have he := exp_pos t
  have t0 : 0 < t := by linarith
  have hJ0 := J_nonneg k 0 t 0
  have hJ1 := J_nonneg k 1 t 0
  have up : J k 0 t 0 ≤ exp t := by
    have : J k 0 t 0 ≤ ∫ _ in (0:ℝ)..1, exp t := by
      refine integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun l hl => ?_
      have h0 : 0 ≤ 1 - l := by linarith [hl.2]
      have h1 : (1 - l) ^ k ≤ 1 := pow_le_one₀ h0 (by linarith [hl.1])
      have h2 : exp (l * 0 + l ^ 2 * t) ≤ exp t := by
        rw [exp_le_exp]; nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_right (by nlinarith [hl.1, hl.2] : l ^ 2 ≤ 1) t0.le]
      calc _ ≤ 1 * 1 * exp t := by rw [pow_zero]; gcongr
        _ = _ := by ring
    simpa using this
  have lo : exp t * exp (-1) / 2 * ((1 / (2 * t)) ^ (k + 1) / (k + 1)) ≤ J k 1 t 0 := by
    have ha : 1 / (2 * t) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have ha0 : 0 < 1 / (2 * t) := by positivity
    have s1 : ∫ l in (1 - 1 / (2 * t))..1, (1 - l) ^ k * l ^ 1 * exp (l * 0 + l ^ 2 * t) ≤ J k 1 t 0 := by
      refine integral_mono_interval (by linarith) (by linarith) le_rfl ?_ ((by fun_prop : Continuous _).intervalIntegrable _ _)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun l hl => ?_)
      have h0 : 0 ≤ 1 - l := by linarith [hl.2]
      have h1 := hl.1.le
      simp only [Pi.zero_apply]; positivity
    refine le_trans ?_ s1
    have s2 : ∫ l in (1 - 1 / (2 * t))..1, exp t * exp (-1) / 2 * (1 - l) ^ k ≤
        ∫ l in (1 - 1 / (2 * t))..1, (1 - l) ^ k * l ^ 1 * exp (l * 0 + l ^ 2 * t) := by
      refine integral_mono_on (by linarith) ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun l hl => ?_
      have h0 : 0 ≤ 1 - l := by linarith [hl.2]
      have h1 : 1 / 2 ≤ l := by linarith [hl.1]
      have h3 : (1 - l) * (2 * t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (by linarith [hl.1] : 1 - l ≤ 1 / (2 * t)) (by positivity : 0 ≤ 2 * t)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      have h2 : exp t * exp (-1) ≤ exp (l * 0 + l ^ 2 * t) := by
        rw [← exp_add, exp_le_exp]; nlinarith [mul_nonneg (mul_nonneg h0 h0) t0.le]
      calc _ = (1 - l) ^ k * (1 / 2) * (exp t * exp (-1)) := by ring
        _ ≤ _ := by rw [pow_one]; gcongr
    refine le_trans (le_of_eq ?_) s2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun y => y ^ k) 1, integral_pow]
    simp
  rw [diff_eq]
  simp only [cosh_zero, sinh_zero, mul_one, mul_zero, sub_zero, one_mul]
  rw [abs_div, abs_mul, abs_of_nonneg hJ1, abs_of_pos (a := 2 * exp t + _) (by positivity), le_div_iff₀ (by positivity)]
  have a2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [a2]
  calc _ ≤ (exp (-1) / (3 * 2 ^ (k + 1) * (k + 1))) / t ^ (k + 1) * (2 * exp t + exp t) := by gcongr
    _ = 2 * (exp t * exp (-1) / 2 * ((1 / (2 * t)) ^ (k + 1) / (k + 1))) := by
      rw [div_pow, mul_pow, one_pow]; field_simp; ring
    _ ≤ _ := by gcongr

end BurgersFront

open BurgersFront in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_17745_c2.main :=
  ⟨front_burgers, fun k => ⟨sol k, _, _, by positivity, sol_burgers k, fun _ _ ht hr => upper k ht hr,
    fun _ ht => lower k ht⟩⟩
