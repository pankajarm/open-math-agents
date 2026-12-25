import OMAStatements.S_mo_428017
import Mathlib

namespace OMA_H_S

open MeasureTheory ProbabilityTheory Filter

lemma ip (v : NNReal) (phi : ℝ) (n : ℕ) :
    Integrable (fun z => (phi + z) ^ n) (gaussianReal 0 v) := by
  have h : MemLp (fun z : ℝ => phi + z) n (gaussianReal 0 v) :=
    (memLp_const phi).add (memLp_id_gaussianReal n)
  refine (h.integrable_norm_pow').mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [norm_pow]

lemma iz (v : NNReal) (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 v) := by
  simpa using ip v 0 n

lemma odd0 (v : NNReal) (n : ℕ) (hn : Odd n) : ∫ z, z ^ n ∂(gaussianReal 0 v) = 0 := by
  have h : ∫ z, z ^ n ∂(gaussianReal 0 v) = ∫ z, (-z) ^ n ∂(gaussianReal 0 v) := by
    have hm : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← hm]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [hn.neg_pow, integral_neg] at h
  linarith

lemma m2 (v : NNReal) : ∫ z, z ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

lemma key (v : NNReal) (hv : v ≠ 0) (phi : ℝ) :
    16 * (v:ℝ) * phi ^ 6 ≤ (∫ z, (phi + z) ^ 8 ∂(gaussianReal 0 v))
      - (∫ z, (phi + z) ^ 4 ∂(gaussianReal 0 v)) ^ 2 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set a := ∫ z, (phi + z) ^ 4 ∂(gaussianReal 0 v) with ha
  set m4 := ∫ z, z ^ 4 ∂(gaussianReal 0 v) with hm4
  have hm : 0 ≤ m4 := integral_nonneg fun z => by positivity
  have i1 := iz v 1
  have i2 := iz v 2
  have i3 := iz v 3
  have i4 := iz v 4
  have i5 := iz v 5
  have e1 : ∫ z, z ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have c : ∫ z, z * (phi + z) ^ 4 ∂(gaussianReal 0 v) = 4 * phi ^ 3 * v + 4 * phi * m4 := by
    have : (fun z : ℝ => z * (phi + z) ^ 4) = fun z =>
        phi ^ 4 * z ^ 1 + 4 * phi ^ 3 * z ^ 2 + 6 * phi ^ 2 * z ^ 3 + 4 * phi * z ^ 4 + z ^ 5 := by
      funext z; ring
    rw [this, integral_add, integral_add, integral_add, integral_add]
    · simp only [integral_const_mul]
      rw [odd0 v 1 (by decide), m2, odd0 v 3 (by decide), odd0 v 5 (by decide), ← hm4]
      ring
    all_goals fun_prop
  set b := 4 * phi ^ 3 * v + 4 * phi * m4 with hb
  set t := b / v with ht
  have i8 := ip v phi 8
  have j4 := ip v phi 4
  have jz : Integrable (fun z => z * (phi + z) ^ 4) (gaussianReal 0 v) := by
    have : (fun z : ℝ => z * (phi + z) ^ 4) = fun z => (phi + z) ^ 5 - phi * (phi + z) ^ 4 := by
      funext z; ring
    rw [this]; exact (ip v phi 5).sub (j4.const_mul phi)
  have h0 : 0 ≤ ∫ z, ((phi + z) ^ 4 - a - t * z) ^ 2 ∂(gaussianReal 0 v) :=
    integral_nonneg fun z => by positivity
  have h1 : ∫ z, ((phi + z) ^ 4 - a - t * z) ^ 2 ∂(gaussianReal 0 v)
      = (∫ z, (phi + z) ^ 8 ∂(gaussianReal 0 v)) - a ^ 2 - 2 * t * b + t ^ 2 * v := by
    have : (fun z : ℝ => ((phi + z) ^ 4 - a - t * z) ^ 2) = fun z =>
        (phi + z) ^ 8 + (-2 * a) * (phi + z) ^ 4 + (-2 * t) * (z * (phi + z) ^ 4)
          + t ^ 2 * z ^ 2 + (2 * a * t) * z ^ 1 + a ^ 2 := by
      funext z; ring
    rw [this, integral_add, integral_add, integral_add, integral_add, integral_add]
    · simp only [integral_const_mul]
      rw [c, m2, odd0 v 1 (by decide), ← ha]
      simp
      ring
    · exact i8
    · exact j4.const_mul _
    · exact i8.add (j4.const_mul _)
    · exact jz.const_mul _
    · exact (i8.add (j4.const_mul _)).add (jz.const_mul _)
    · exact i2.const_mul _
    · exact ((i8.add (j4.const_mul _)).add (jz.const_mul _)).add (i2.const_mul _)
    · exact i1.const_mul _
    · exact (((i8.add (j4.const_mul _)).add (jz.const_mul _)).add (i2.const_mul _)).add (i1.const_mul _)
    · exact integrable_const _
  have h2 : 2 * t * b - t ^ 2 * v = b ^ 2 / v := by
    rw [ht]; field_simp; ring
  have h3 : 16 * (v:ℝ) * phi ^ 6 ≤ b ^ 2 / v := by
    rw [le_div_iff₀ hv']
    have : b ^ 2 = 16 * v * phi ^ 6 * v + (32 * (phi ^ 4 * v * m4) + 16 * phi ^ 2 * m4 ^ 2) := by
      rw [hb]; ring
    have : 0 ≤ 32 * (phi ^ 4 * v * m4) + 16 * phi ^ 2 * m4 ^ 2 := by positivity
    linarith
  linarith

end OMA_H_S

open MeasureTheory ProbabilityTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_428017.main := by
  intro lam v w hl hv hw Z M S2
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hw' : (0:ℝ) < w := by exact_mod_cast pos_iff_ne_zero.2 hw
  have hZi : ∀ phi : ℝ, Integrable (fun z => Real.exp (-lam * (phi + z) ^ 4)) (gaussianReal 0 v) := by
    intro phi
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    have : 0 ≤ lam * (phi + z) ^ 4 := by positivity
    linarith
  set m := ∫ z, z ^ 4 ∂(gaussianReal 0 v) with hm
  have hm0 : 0 ≤ m := integral_nonneg fun z => by positivity
  set q : ℝ := (2 * (w:ℝ))⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  set A : ℝ := 8 * lam ^ 2 * v with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := 8 * lam + q + 8 * lam * m with hB
  have main : ∀ x : ℝ, max 1 ((B + 1) / A) ≤ x ^ 2 → S2 x + q * x ^ 2 ≤ -x ^ 2 := by
    intro x hx
    have h1 : 1 ≤ x ^ 2 := le_trans (le_max_left _ _) hx
    have h2 : B + 1 ≤ x ^ 2 * A := (div_le_iff₀ hA0).1 (le_trans (le_max_right _ _) hx)
    have k := OMA_H_S.key v hv x
    have h4 : M 4 x ≤ 8 * x ^ 4 + 8 * m := by
      have : ∫ z, (x + z) ^ 4 ∂(gaussianReal 0 v) ≤ ∫ z, (8 * x ^ 4 + 8 * z ^ 4) ∂(gaussianReal 0 v) := by
        refine integral_mono (OMA_H_S.ip v x 4) ((integrable_const _).add ((OMA_H_S.iz v 4).const_mul _)) fun z => ?_
        nlinarith [sq_nonneg (x - z), sq_nonneg (x + z), sq_nonneg (x^2 - z^2), sq_nonneg (x^2+z^2 - 2*x*z), sq_nonneg (x^2+z^2)]
      rw [integral_add (integrable_const _) ((OMA_H_S.iz v 4).const_mul _), integral_const_mul] at this
      rw [integral_const_mul, ← hm] at this
      simpa [M] using this
    have h5 : S2 x ≤ lam * (8 * x ^ 4 + 8 * m) - lam ^ 2 / 2 * (16 * v * x ^ 6) := by
      have a1 := mul_le_mul_of_nonneg_left h4 hl.le
      have a2 := mul_le_mul_of_nonneg_left k (show 0 ≤ lam ^ 2 / 2 by positivity)
      simp only [S2, M] at a1 ⊢
      linarith
    have h6 : x ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
    have h7 : 1 ≤ (x^2)^2 := by nlinarith
    have h8 : q * x ^ 2 ≤ q * (x^2)^2 := mul_le_mul_of_nonneg_left h6 hq0
    have h9 : 8 * lam * m ≤ 8 * lam * m * (x^2)^2 := le_mul_of_one_le_right (by positivity) h7
    have h10 : (B + 1) * (x^2)^2 ≤ x^2 * A * (x^2)^2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    have e1 : lam * (8 * x ^ 4 + 8 * m) - lam ^ 2 / 2 * (16 * v * x ^ 6)
        = 8 * lam * (x^2)^2 + 8 * lam * m - x^2 * A * (x^2)^2 := by rw [hA]; ring
    have e2 : (B + 1) * (x^2)^2 = 8 * lam * (x^2)^2 + q * (x^2)^2 + 8 * lam * m * (x^2)^2 + (x^2)^2 := by
      rw [hB]; ring
    linarith
  have tb : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => x ^ 2) l atTop → Tendsto S2 l atBot := by
    intro l h
    refine tendsto_atBot_mono' l ?_ (tendsto_neg_atTop_atBot.comp h)
    filter_upwards [h.eventually_ge_atTop (max 1 ((B + 1) / A))] with x hx
    have := main x hx
    have : 0 ≤ q * x ^ 2 := by positivity
    simp only [Function.comp]
    linarith
  have sqT : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have sqB : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
    have := sqT.comp (tendsto_neg_atBot_atTop (G := ℝ))
    simpa [Function.comp_def] using this
  refine ⟨?_, fun phi => ?_, tb _ sqT, tb _ sqB, ?_⟩
  · refine ((integrable_exp_neg_mul_sq (show 0 < 2 * lam by positivity)).const_mul (Real.exp lam)).mono'
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hl.le (sq_nonneg (x^2 - 1))]
  · have p : 0 < Z phi := integral_exp_pos (hZi phi)
    have le : Z phi ≤ 1 := by
      have : Z phi ≤ ∫ _, (1:ℝ) ∂(gaussianReal 0 v) := by
        refine integral_mono (hZi phi) (integrable_const _) fun z => ?_
        rw [Real.exp_le_one_iff]
        have : 0 ≤ lam * (phi + z) ^ 4 := by positivity
        linarith
      simpa using this
    exact ⟨p, le, neg_nonneg.2 (Real.log_nonpos p.le le)⟩
  · intro hi
    rw [gaussianReal_of_var_ne_zero 0 hw, integrable_withDensity_iff (measurable_gaussianPDF 0 w)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
    simp only [toReal_gaussianPDF] at hi
    obtain ⟨N, hN⟩ := eventually_atTop.1 (sqT.eventually_ge_atTop (max 1 ((B + 1) / A)))
    set c := (Real.sqrt (2 * Real.pi * w))⁻¹ with hc
    have hc0 : 0 < c := by
      have : 0 < 2 * Real.pi * w := by positivity
      exact inv_pos.2 (Real.sqrt_pos.2 this)
    have : IntegrableOn (fun _ : ℝ => c) (Set.Ioi N) volume := by
      refine Integrable.mono' hi.integrableOn (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
      have k := main x (hN x (le_of_lt hx))
      rw [Real.norm_of_nonneg hc0.le, gaussianPDFReal, ← hc, mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right hc0.le (Real.one_le_exp ?_)
      have e : -(x - 0) ^ 2 / (2 * (w:ℝ)) = -(q * x ^ 2) := by rw [hq]; ring
      rw [e]
      have := sq_nonneg x
      linarith
    rw [integrableOn_const_iff] at this
    simp [hc0.ne'] at this
