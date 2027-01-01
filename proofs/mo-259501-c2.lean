import OMAStatements.S_mo_259501_c2
import Mathlib

open MeasureTheory ProbabilityTheory

namespace W4hBox

private noncomputable def φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

private lemma φ_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero

private lemma φ_neg (x : ℝ) : φ (-x) = φ x := by simp [φ, gaussianPDFReal]

private lemma φ_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine (this.congr_deriv ?_)
    simp; ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  have e : φ = fun y => (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
      Real.exp (-(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
    funext y; simp [φ, gaussianPDFReal]
  rw [e]
  refine (h2.congr_deriv ?_)
  ring

private lemma φ_cont : Continuous φ :=
  continuous_iff_continuousAt.mpr fun x => (φ_deriv x).continuousAt

private noncomputable def P (a : ℝ) : ℝ := ∫ x in (-a)..a, φ x

private lemma P_deriv (a : ℝ) : HasDerivAt P (2 * φ a) a := by
  have h (b : ℝ) : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, φ x) (φ b) b :=
    intervalIntegral.integral_hasDerivAt_right (φ_cont.intervalIntegrable _ _)
      φ_cont.stronglyMeasurable.stronglyMeasurableAtFilter φ_cont.continuousAt
  have h2 := (h a).sub ((h (-a)).comp a (hasDerivAt_neg a))
  have e : P = (fun u => ∫ x in (0 : ℝ)..u, φ x) - (fun u => ∫ x in (0 : ℝ)..u, φ x) ∘ Neg.neg := by
    funext u
    simp only [P, Pi.sub_apply, Function.comp]
    rw [intervalIntegral.integral_interval_sub_left] <;> exact φ_cont.intervalIntegrable _ _
  rw [e]
  refine (h2.congr_deriv ?_)
  rw [φ_neg]; ring

private lemma P_zero : P 0 = 0 := by simp [P]

private lemma P_pos {a : ℝ} (ha : 0 < a) : 0 < P a :=
  intervalIntegral.intervalIntegral_pos_of_pos (φ_cont.intervalIntegrable _ _) φ_pos (by linarith)

private lemma r_pos {a : ℝ} (ha : 0 < a) : (1 - a ^ 2) * P a < 2 * a * φ a := by
  let r : ℝ → ℝ := fun a => 2 * a * φ a - (1 - a ^ 2) * P a
  have hr (x : ℝ) : HasDerivAt r (2 * x * P x) x := by
    have h := (((hasDerivAt_id x).const_mul 2).mul (φ_deriv x)).sub
      ((((hasDerivAt_id x).pow 2).const_sub 1).mul (P_deriv x))
    refine (h.congr_deriv ?_)
    simp; ring
  have hm : StrictMonoOn r (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hr x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hr x).deriv]
    have := P_pos hx
    have : 0 < x := hx
    positivity
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha.le) ha
  simp only [r, P_zero] at this
  linarith

private noncomputable def q (a : ℝ) : ℝ := 2 * a * φ a / P a

private lemma q_anti : StrictAntiOn q (Set.Ioi 0) := by
  have hq {x : ℝ} (hx : 0 < x) :
      HasDerivAt q (2 * φ x * ((1 - x ^ 2) * P x - 2 * x * φ x) / P x ^ 2) x := by
    have h := (((hasDerivAt_id x).const_mul 2).mul (φ_deriv x)).div (P_deriv x) (P_pos hx).ne'
    refine (h.congr_deriv ?_)
    simp; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hq hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hq hx).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith [φ_pos x]) (by linarith [r_pos hx]))
    (pow_pos (P_pos hx) 2)

private noncomputable def F (s : ℝ) : ℝ := Real.log (P (Real.exp s))

private lemma F_conc : StrictConcaveOn ℝ Set.univ F := by
  have hF (s : ℝ) : HasDerivAt F (q (Real.exp s)) s := by
    have h := ((P_deriv (Real.exp s)).comp s (Real.hasDerivAt_exp s)).log
      (P_pos (Real.exp_pos s)).ne'
    refine (h.congr_deriv ?_)
    simp only [q, Function.comp]; ring
  refine StrictAnti.strictConcaveOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt) ?_
  rw [show deriv F = fun s => q (Real.exp s) from funext fun s => (hF s).deriv]
  exact fun s t hst => q_anti (Real.exp_pos s) (Real.exp_pos t) (Real.exp_lt_exp.mpr hst)

private lemma gauss_Icc {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 1 (Set.Icc (-a) a) = ENNReal.ofReal (P a) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, P,
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rfl

private lemma box_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    OMA.S_mo_259501_c2.boxProb a = ENNReal.ofReal (Real.exp (∑ i, F (Real.log (a i)))) := by
  rw [OMA.S_mo_259501_c2.boxProb, Measure.pi_pi, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gauss_Icc (ha i), F, Real.exp_log (ha i), Real.exp_log (P_pos (ha i))]

end W4hBox

open W4hBox in
theorem OMA.solution : type_of% @OMA.S_mo_259501_c2.main := by
  intro n a ha hv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : a = fun _ => 1 / 2 := Subsingleton.elim _ _
    subst this
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∑ _i : Fin n, (1 / n : ℝ) = 1 := by
    simp; field_simp
  have hmean : ∑ i, (1 / n : ℝ) • Real.log (a i) = Real.log (1 / 2) := by
    have h := congrArg Real.log hv
    rw [Real.log_prod fun i _ => (mul_pos two_pos (ha i)).ne', Real.log_one] at h
    simp_rw [fun i => Real.log_mul two_ne_zero (ha i).ne'] at h
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [← Finset.smul_sum, smul_eq_mul, one_div (2 : ℝ), Real.log_inv,
      show ∑ i, Real.log (a i) = -(n * Real.log 2) by linarith]
    field_simp
  have hJ : ∑ i, (1 / n : ℝ) • F (Real.log (a i)) ≤ F (Real.log (1 / 2)) := by
    rw [← hmean]
    exact F_conc.concaveOn.le_map_sum (fun _ _ => by positivity) hw fun _ _ => Set.mem_univ _
  have hE : F (Real.log (1 / 2)) = ∑ i, (1 / n : ℝ) • F (Real.log (a i)) ↔
      ∀ i, a i = 1 / 2 := by
    have h := F_conc.map_sum_eq_iff (t := Finset.univ) (w := fun _ : Fin n => (1 / n : ℝ))
      (p := fun i => Real.log (a i)) (fun _ _ => by positivity) hw fun _ _ => Set.mem_univ _
    rw [hmean] at h
    rw [h]
    exact ⟨fun h i => Real.log_injOn_pos (ha i) (by norm_num : (0 : ℝ) < 1 / 2)
      (h i (Finset.mem_univ i)), fun h i _ => by rw [h i]⟩
  have hsum : ∑ i, (1 / n : ℝ) • F (Real.log (a i)) = (1 / n) * ∑ i, F (Real.log (a i)) := by
    rw [← Finset.smul_sum, smul_eq_mul]
  have hc : ∑ _i : Fin n, F (Real.log (1 / 2)) = n * F (Real.log (1 / 2)) := by simp
  rw [hsum] at hJ hE
  have hle : ∑ i, F (Real.log (a i)) ≤ n * F (Real.log (1 / 2)) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hn'] at hJ; linarith
  have heq : ∑ i, F (Real.log (a i)) = n * F (Real.log (1 / 2)) ↔ ∀ i, a i = 1 / 2 := by
    rw [← hE, one_div_mul_eq_div, eq_div_iff hn'.ne']
    constructor <;> intro h <;> linarith
  rw [box_eq ha, box_eq (a := fun _ : Fin n => (1 / 2 : ℝ)) fun _ => by norm_num, hc]
  refine ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle), ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
    Real.exp_eq_exp, heq]
