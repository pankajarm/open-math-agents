import OMAStatements.S_mo_280055
import Mathlib
-- Credit: @pankajarm

open Real

namespace OMA.X280055

lemma summ_exp_int {d : ℝ} (hd : 0 < d) : Summable fun n : ℤ => Real.exp (-(d * |(n : ℝ)|)) := by
  have hn : Summable fun n : ℕ => Real.exp (-(d * (n : ℝ))) := by
    have : (fun n : ℕ => Real.exp (-(d * (n : ℝ)))) = fun n : ℕ => (Real.exp (-d)) ^ n := by
      funext n; rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa using Real.exp_lt_exp.mpr (show -d < 0 by linarith))
  apply Summable.of_nat_of_neg <;> simpa using hn

lemma summ_rpow_int : Summable fun n : ℤ => ((1 + (n : ℝ) ^ 2) ^ (3 / 4 : ℝ))⁻¹ := by
  apply Summable.of_norm_bounded_eventually (summable_abs_int_rpow (b := 3 / 2) (by norm_num))
  have : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 := Filter.eventually_cofinite_ne 0
  filter_upwards [this] with n hn
  have h0 : (0 : ℝ) < |(n : ℝ)| := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg h0.le,
    show (3 / 2 : ℝ) = 2 * (3 / 4) by norm_num, Real.rpow_mul h0.le]
  apply inv_anti₀ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [Real.rpow_two, sq_abs]; linarith

lemma summ_one {a : ℝ} (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ => ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) := by
  set b := min (a ^ 2) 1 with hb
  have hb0 : 0 < b := lt_min (by positivity) one_pos
  have hP := (summable_mul_of_summable_norm (summ_rpow_int.norm) (summ_rpow_int.norm)).mul_left
    ((b ^ (3 / 2 : ℝ))⁻¹)
  refine hP.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
  rw [← mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  set x := (p.1 : ℝ) ^ 2
  set y := (p.2 : ℝ) ^ 2
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have key : b * Real.sqrt ((1 + x) * (1 + y)) ≤ a ^ 2 + x + y := by
    have h1 : Real.sqrt ((1 + x) * (1 + y)) ≤ 1 + x + y := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h2 : b ≤ a ^ 2 := min_le_left _ _
    have h3 : b ≤ 1 := min_le_right _ _
    have h4 := Real.sqrt_nonneg ((1 + x) * (1 + y))
    nlinarith
  calc b ^ (3 / 2 : ℝ) * ((1 + x) ^ (3 / 4 : ℝ) * (1 + y) ^ (3 / 4 : ℝ))
      = (b * Real.sqrt ((1 + x) * (1 + y))) ^ (3 / 2 : ℝ) := by
        rw [Real.mul_rpow hb0.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        norm_num
    _ ≤ (a ^ 2 + x + y) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) key (by norm_num)

lemma summ_two {a : ℝ} (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ => Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) := by
  set d := Real.pi * a / 2 with hd
  have hd0 : 0 < d := by positivity
  have hP := summable_mul_of_summable_norm (summ_exp_int hd0).norm (summ_exp_int hd0).norm
  refine hP.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : |(p.1 : ℝ)| + |(p.2 : ℝ)| ≤ 2 * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    have h1 : |(p.1 : ℝ)| ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : |(p.2 : ℝ)| ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have : 0 ≤ Real.pi * a := by positivity
  rw [hd]; nlinarith [mul_le_mul_of_nonneg_left hs this, Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2), mul_nonneg this (Real.sqrt_nonneg ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))]

end OMA.X280055
namespace OMA.X280055
open MeasureTheory Set

lemma glasser {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u - b / u) ^ 2) = Real.sqrt Real.pi / (2 * a) := by
  set e : ℝ → ℝ := fun u => Real.exp (-(a * u - b / u) ^ 2) with he
  have hφd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u => a * u - b / u) (a + b / u ^ 2) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun y => a * y - b * y⁻¹) (a * 1 - b * -(u ^ 2)⁻¹) u :=
      ((hasDerivAt_id' u).const_mul a).sub ((hasDerivAt_inv hu0).const_mul b)
    have h2 : (fun y : ℝ => a * y - b / y) = fun y => a * y - b * y⁻¹ := by
      funext y; ring
    rw [h2]; exact (h1.congr_deriv (by ring)).hasDerivWithinAt
  have hφi : InjOn (fun u => a * u - b / u) (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simp only at hxy
    have : (x - y) * (a * x * y + b) = 0 := by
      field_simp at hxy; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith [mul_pos (mul_pos ha hx) hy]
  have hφs : (fun u => a * u - b / u) '' Ioi 0 = univ := by
    apply eq_univ_of_forall
    intro v
    have hd : 0 ≤ v ^ 2 + 4 * a * b := by positivity
    set w := Real.sqrt (v ^ 2 + 4 * a * b)
    have hw : w ^ 2 = v ^ 2 + 4 * a * b := Real.sq_sqrt hd
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hwv : v < w := by nlinarith [mul_pos ha hb]
    refine ⟨(v + w) / (2 * a), ?_, ?_⟩
    · simp only [mem_Ioi]; apply div_pos _ (by linarith); nlinarith [mul_pos ha hb]
    · have hpos : 0 < v + w := by nlinarith [mul_pos ha hb]
      simp only
      field_simp
      nlinarith
  have hint0 : IntegrableOn (fun u => |a + b / u ^ 2| • Real.exp (-(a * u - b / u) ^ 2)) (Ioi 0) := by
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφd hφi
      (fun v => Real.exp (-v ^ 2)), hφs, integrableOn_univ]
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hI1 : ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * e u = Real.sqrt Real.pi := by
    have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφd hφi
      (fun v => Real.exp (-v ^ 2))
    rw [hφs, setIntegral_univ] at this
    have hg := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at hg
    rw [← hg, this]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul, he]
    rw [abs_of_pos (by have := hu.out; positivity)]
  -- second substitution u ↦ b / (a u)
  have hψd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u => b / (a * u)) (-(b / (a * u ^ 2))) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun y => (b / a) * y⁻¹) ((b / a) * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu0).const_mul (b / a)
    have h2 : (fun y : ℝ => b / (a * y)) = fun y => (b / a) * y⁻¹ := by
      funext y; field_simp
    rw [h2]; exact (h1.congr_deriv (by field_simp)).hasDerivWithinAt
  have hψi : InjOn (fun u => b / (a * u)) (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simp only at hxy
    field_simp at hxy
    nlinarith [mul_pos ha hb]
  have hψs : (fun u => b / (a * u)) '' Ioi 0 = Ioi 0 := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; simp only [mem_Ioi] at hu ⊢; positivity
    · intro hw
      simp only [mem_Ioi] at hw
      refine ⟨b / (a * w), by simp only [mem_Ioi]; positivity, ?_⟩
      simp only; field_simp
  have hJ : ∫ u in Ioi (0 : ℝ), e u = ∫ u in Ioi (0 : ℝ), (b / (a * u ^ 2)) * e u := by
    have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψd hψi e
    rw [hψs] at this
    rw [this]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, he]
    rw [abs_neg, abs_of_pos (by positivity)]
    congr 2
    field_simp
    ring
  have hcont : ContinuousOn e (Ioi 0) := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    apply ContinuousAt.continuousWithinAt
    simp only [he]
    fun_prop (disch := exact hu0)
  have hint0' : IntegrableOn (fun u => (a + b / u ^ 2) * e u) (Ioi 0) := by
    refine hint0.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have : 0 < u := hu
    simp only [smul_eq_mul, he]
    rw [abs_of_pos (by positivity)]
  have hm : ∀ c : ℝ → ℝ, ContinuousOn c (Ioi 0) →
      AEStronglyMeasurable (fun u => c u * e u) (volume.restrict (Ioi 0)) := fun c hc =>
    (hc.mul hcont).aestronglyMeasurable measurableSet_Ioi
  have hA : IntegrableOn (fun u => a * e u) (Ioi 0) := by
    refine Integrable.mono' hint0' (hm _ continuousOn_const) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [he]; positivity)]
    have : 0 ≤ b / u ^ 2 * e u := by simp only [he]; positivity
    linarith [add_mul a (b / u ^ 2) (e u)]
  have hB : IntegrableOn (fun u => b / u ^ 2 * e u) (Ioi 0) := by
    refine Integrable.mono' hint0' (hm _ ?_) ?_
    · intro u hu
      have : u ≠ 0 := ne_of_gt hu
      have : u ^ 2 ≠ 0 := pow_ne_zero 2 this
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [he]; positivity)]
    have : 0 ≤ a * e u := by simp only [he]; positivity
    linarith [add_mul a (b / u ^ 2) (e u)]
  have hsplit : ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * e u =
      a * (∫ u in Ioi (0 : ℝ), e u) + ∫ u in Ioi (0 : ℝ), b / u ^ 2 * e u := by
    have := integral_add hA hB
    rw [integral_const_mul] at this
    rw [← this]
    congr 1; funext u; ring
  have hJ' : ∫ u in Ioi (0 : ℝ), b / u ^ 2 * e u = a * ∫ u in Ioi (0 : ℝ), e u := by
    rw [hJ, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have : 0 < u := hu
    simp only
    field_simp
  rw [hJ', hI1] at hsplit
  show ∫ u in Ioi (0 : ℝ), e u = _
  rw [eq_div_iff (by positivity)]
  rw [hsplit]; ring


lemma kint {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * t) - β / t) =
      Real.sqrt (Real.pi / α) * Real.exp (-(2 * Real.sqrt (α * β))) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * u) (Ioi 0) u :=
    fun u _ => by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => u ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simp only at hxy
    nlinarith
  have hs : (fun u : ℝ => u ^ 2) '' Ioi 0 = Ioi 0 := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; simp only [mem_Ioi] at hu ⊢; positivity
    · intro hw
      simp only [mem_Ioi] at hw
      exact ⟨Real.sqrt w, Real.sqrt_pos.mpr hw, Real.sq_sqrt hw.le⟩
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun t => t ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * t) - β / t))
  rw [hs] at this
  rw [this]
  have hcongr : ∫ u in Ioi (0 : ℝ), |2 * u| • ((u ^ 2) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(α * u ^ 2) - β / u ^ 2)) =
      ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-(α * u ^ 2) - β / u ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.rpow_neg (by positivity),
      show (u ^ 2) ^ (1 / 2 : ℝ) = u by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu0.le]]
    field_simp
  rw [hcongr, integral_const_mul]
  rcases hβ.eq_or_lt with h0 | hpos
  · subst h0
    simp only [zero_div, sub_zero, mul_zero, Real.sqrt_zero, neg_zero, Real.exp_zero, mul_one]
    have := integral_gaussian_Ioi α
    simp only [neg_mul] at this
    rw [this]; ring
  · have hg := glasser (Real.sqrt_pos.mpr hα) (Real.sqrt_pos.mpr hpos)
    have hc : ∫ u in Ioi (0 : ℝ), Real.exp (-(α * u ^ 2) - β / u ^ 2) =
        Real.exp (-(2 * Real.sqrt (α * β))) *
          ∫ u in Ioi (0 : ℝ), Real.exp (-(Real.sqrt α * u - Real.sqrt β / u) ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 : 0 < u := hu
      simp only
      rw [← Real.exp_add]
      congr 1
      have h1 := Real.sq_sqrt hα.le
      have h2 := Real.sq_sqrt hpos.le
      rw [Real.sqrt_mul hα.le]
      field_simp
      linear_combination (u ^ 2 * u ^ 2) * h1 + h2
    rw [hc, hg, Real.sqrt_div' _ hα.le]
    field_simp

lemma gamma_rep {x : ℝ} (hx : 0 < x) :
    (x ^ (3 / 2 : ℝ))⁻¹ = ∫ t in Ioi (0 : ℝ), 2 / Real.sqrt Real.pi * (t ^ (1 / 2 : ℝ) * Real.exp (-(x * t))) := by
  rw [integral_const_mul]
  have := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hx
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at this
  have hG : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [this, hG, one_div, Real.inv_rpow hx.le]
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

lemma gauss_summ {c : ℝ} (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-(c * (n : ℝ) ^ 2)) := by
  refine (summ_exp_int hc).of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
  apply Real.exp_le_exp.mpr
  have : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      rw [← sq_abs]; nlinarith
  nlinarith

lemma theta_sq {t : ℝ} (ht : 0 < t) :
    ∑' p : ℤ × ℤ, Real.exp (-(t * (p.1 : ℝ) ^ 2)) * Real.exp (-(t * (p.2 : ℝ) ^ 2)) =
      Real.pi / t * ∑' q : ℤ × ℤ, Real.exp (-(Real.pi ^ 2 / t * (q.1 : ℝ) ^ 2)) *
        Real.exp (-(Real.pi ^ 2 / t * (q.2 : ℝ) ^ 2)) := by
  have hθ : ∑' n : ℤ, Real.exp (-(t * (n : ℝ) ^ 2)) =
      Real.sqrt (Real.pi / t) * ∑' n : ℤ, Real.exp (-(Real.pi ^ 2 / t * (n : ℝ) ^ 2)) := by
    have h := Real.tsum_exp_neg_mul_int_sq (a := t / Real.pi) (by positivity)
    have hp := Real.pi_pos
    have e1 : (fun n : ℤ => Real.exp (-(t * (n : ℝ) ^ 2))) =
        fun n : ℤ => Real.exp (-Real.pi * (t / Real.pi) * (n : ℝ) ^ 2) := by
      funext n; congr 1; field_simp
    have e2 : (fun n : ℤ => Real.exp (-(Real.pi ^ 2 / t * (n : ℝ) ^ 2))) =
        fun n : ℤ => Real.exp (-Real.pi / (t / Real.pi) * (n : ℝ) ^ 2) := by
      funext n; congr 1; field_simp
    rw [e1, e2, h, one_div, ← Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, inv_div]
  have hs1 := gauss_summ ht
  have hs2 := gauss_summ (show 0 < Real.pi ^ 2 / t by positivity)
  rw [← tsum_mul_tsum_of_summable_norm hs1.norm hs1.norm,
    ← tsum_mul_tsum_of_summable_norm hs2.norm hs2.norm, hθ]
  have : Real.sqrt (Real.pi / t) * Real.sqrt (Real.pi / t) = Real.pi / t :=
    Real.mul_self_sqrt (by positivity)
  rw [mul_mul_mul_comm, this]


lemma f2_int {a N : ℝ} (ha : 0 < a) (hN : 0 ≤ N) :
    ∫ t in Ioi (0 : ℝ), 2 * Real.sqrt Real.pi *
        (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t) - Real.pi ^ 2 * N / t)) =
      2 * Real.pi / a * Real.exp (-(2 * Real.pi * a * Real.sqrt N)) := by
  rw [integral_const_mul]
  have := kint (α := a ^ 2) (β := Real.pi ^ 2 * N) (by positivity) (by positivity)
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le,
    show a ^ 2 * (Real.pi ^ 2 * N) = (a * Real.pi) ^ 2 * N by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [show 2 * Real.pi / a = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / a by rw [hp]]
  field_simp

lemma f2_integrable {a N : ℝ} (ha : 0 < a) (hN : 0 ≤ N) :
    IntegrableOn (fun t : ℝ => 2 * Real.sqrt Real.pi *
        (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t) - Real.pi ^ 2 * N / t))) (Ioi 0) := by
  apply Integrable.const_mul
  have hdom := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (p := 1) (b := a ^ 2)
    (by norm_num) one_pos (by positivity)
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have : t ≠ 0 := ne_of_gt ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact Real.continuousAt_rpow_const _ _ (Or.inl this)
    · fun_prop (disch := assumption)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : 0 ≤ Real.pi ^ 2 * N / t := by positivity
    linarith


lemma f1_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => 2 / Real.sqrt Real.pi * (t ^ (1 / 2 : ℝ) * Real.exp (-(x * t)))) (Ioi 0) := by
  apply Integrable.const_mul
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (p := 1) (b := x)
    (by norm_num) one_pos hx
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma pointwise {a t : ℝ} (ht : 0 < t) :
    ∑' p : ℤ × ℤ, 2 / Real.sqrt Real.pi *
        (t ^ (1 / 2 : ℝ) * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t))) =
    ∑' q : ℤ × ℤ, 2 * Real.sqrt Real.pi *
        (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t) - Real.pi ^ 2 * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) / t)) := by
  have h1 : ∀ p : ℤ × ℤ, 2 / Real.sqrt Real.pi *
        (t ^ (1 / 2 : ℝ) * Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t))) =
      (2 / Real.sqrt Real.pi * t ^ (1 / 2 : ℝ) * Real.exp (-(a ^ 2 * t))) *
        (Real.exp (-(t * (p.1 : ℝ) ^ 2)) * Real.exp (-(t * (p.2 : ℝ) ^ 2))) := by
    intro p
    have : Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t)) = Real.exp (-(a ^ 2 * t)) *
        (Real.exp (-(t * (p.1 : ℝ) ^ 2)) * Real.exp (-(t * (p.2 : ℝ) ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have h2 : ∀ q : ℤ × ℤ, 2 * Real.sqrt Real.pi *
        (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t) - Real.pi ^ 2 * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) / t)) =
      (2 * Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 * t))) *
        (Real.exp (-(Real.pi ^ 2 / t * (q.1 : ℝ) ^ 2)) * Real.exp (-(Real.pi ^ 2 / t * (q.2 : ℝ) ^ 2))) := by
    intro q
    have : Real.exp (-(a ^ 2 * t) - Real.pi ^ 2 * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) / t) =
        Real.exp (-(a ^ 2 * t)) * (Real.exp (-(Real.pi ^ 2 / t * (q.1 : ℝ) ^ 2)) *
          Real.exp (-(Real.pi ^ 2 / t * (q.2 : ℝ) ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    rw [this]; ring
  rw [tsum_congr h1, tsum_congr h2, tsum_mul_left, tsum_mul_left, theta_sq ht, ← mul_assoc]
  congr 1
  have hp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hr : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht]; norm_num
  have hpos : 0 < t ^ (1 / 2 : ℝ) := by positivity
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.rpow_neg ht.le]
  generalize t ^ (1 / 2 : ℝ) = r at *
  generalize Real.sqrt Real.pi = c at *
  rw [← hp, ← hr]
  field_simp

theorem lattice_identity (a : ℝ) (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ => ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) ∧
    Summable (fun p : ℤ × ℤ => Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) ∧
    ∑' p : ℤ × ℤ, ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ =
      (2 * Real.pi / a) *
        ∑' p : ℤ × ℤ, Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  refine ⟨summ_one ha, summ_two ha, ?_⟩
  have hx : ∀ p : ℤ × ℤ, 0 < a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := fun p => by positivity
  rw [tsum_congr (fun p => gamma_rep (hx p))]
  rw [integral_tsum_of_summable_integral_norm (fun p => f1_integrable (hx p))]
  swap
  · refine (summ_one ha).congr (fun p => ?_)
    rw [gamma_rep (hx p)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have : 0 < t := ht
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => pointwise (a := a) ht)]
  have hN : ∀ q : ℤ × ℤ, 0 ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := fun q => by positivity
  rw [← integral_tsum_of_summable_integral_norm (fun q => f2_integrable ha (hN q))]
  · rw [tsum_congr (fun q => f2_int ha (hN q)), tsum_mul_left]
  · refine ((summ_two ha).mul_left (2 * Real.pi / a)).congr (fun q => ?_)
    rw [← f2_int ha (hN q)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have : 0 < t := ht
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end OMA.X280055

theorem OMA.solution : type_of% @OMA.S_mo_280055.main := fun a ha => OMA.X280055.lattice_identity a ha
