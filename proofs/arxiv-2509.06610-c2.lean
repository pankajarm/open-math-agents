import OMAStatements.S_arxiv_2509_06610_c2
import Mathlib

namespace GaussEntropy

open OMA.S_arxiv_2509_06610_c2 MeasureTheory ProbabilityTheory

/-- one-dimensional centred Gaussian density -/
noncomputable def g (l : ℝ) (x : ℝ) : ℝ := (√(2 * Real.pi * l))⁻¹ * Real.exp (-x ^ 2 / (2 * l))

lemma g_eq {l : ℝ} (hl : 0 < l) : g l = gaussianPDFReal 0 ⟨l, hl.le⟩ := by
  ext x; simp [g, gaussianPDFReal]; rfl

lemma nn_ne {l : ℝ} (hl : 0 < l) : (⟨l, hl.le⟩ : NNReal) ≠ 0 := by
  intro h; exact hl.ne' (congrArg NNReal.toReal h)

lemma g_int {l : ℝ} (hl : 0 < l) : Integrable (g l) := by
  rw [g_eq hl]; exact integrable_gaussianPDFReal _ _

lemma g_one {l : ℝ} (hl : 0 < l) : ∫ x, g l x = 1 := by
  rw [g_eq hl]; exact integral_gaussianPDFReal_eq_one _ (nn_ne hl)

lemma pdf_sq {v : NNReal} (hv : v ≠ 0) : ∫ x, gaussianPDFReal 0 v x * x ^ 2 = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  have h0 : ∫ x, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, h0, integral_gaussianReal_eq_integral_smul hv] at h
  simpa using h

lemma g_sq {l : ℝ} (hl : 0 < l) : ∫ x, x ^ 2 * g l x = l := by
  rw [g_eq hl]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) (pdf_sq (nn_ne hl))
  exact mul_comm _ _

lemma g_sq_int {l : ℝ} (hl : 0 < l) : Integrable (fun x => x ^ 2 * g l x) := by
  by_contra h
  have := integral_undef h
  rw [g_sq hl] at this
  exact hl.ne' this

lemma gauss_eq {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (v : Fin 3 → ℝ) : gauss l v = ∏ i, g (l i) (v i) := by
  unfold gauss g
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  · rw [Finset.prod_inv_distrib, one_div, ← Real.sqrt_prod _ (fun i _ => by have := hl i; positivity),
      Finset.prod_mul_distrib, Real.sqrt_mul (by positivity)]
    congr 2
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hl i).ne'
    field_simp

lemma weight_eq (l : Fin 3 → ℝ) (i : Fin 3) (φ : ℝ → ℝ) (v : Fin 3 → ℝ) :
    φ (v i) * ∏ j, g (l j) (v j) = ∏ j, (if j = i then fun x => φ x * g (l j) x else g (l j)) (v j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => g (l j) (v j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma marg_int {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (i : Fin 3) (φ : ℝ → ℝ)
    (h : Integrable (fun x => φ x * g (l i) x)) : Integrable (fun v : Fin 3 → ℝ => φ (v i) * gauss l v) := by
  simp_rw [gauss_eq hl, weight_eq]
  refine Integrable.fintype_prod (f := fun j => if j = i then fun x => φ x * g (l j) x else g (l j)) fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa using h
  · simpa [hj] using g_int (hl j)

lemma marg {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (i : Fin 3) (φ : ℝ → ℝ) :
    ∫ v : Fin 3 → ℝ, φ (v i) * gauss l v = ∫ x, φ x * g (l i) x := by
  simp_rw [gauss_eq hl, weight_eq]
  rw [integral_fintype_prod_volume_eq_prod (fun j => if j = i then fun x => φ x * g (l j) x else g (l j)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
  rw [Finset.prod_eq_one, mul_one]
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj), g_one (hl j)]

lemma log_g {l : ℝ} (hl : 0 < l) (x : ℝ) : Real.log (g l x) = -(Real.log (2 * Real.pi * l) / 2) - x ^ 2 / (2 * l) := by
  unfold g
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv, Real.log_sqrt (by positivity)]
  ring

lemma g_pos {l : ℝ} (hl : 0 < l) (x : ℝ) : 0 < g l x := by unfold g; positivity

lemma log_gauss {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (v : Fin 3 → ℝ) :
    Real.log (gauss l v) = ∑ i, (-(Real.log (2 * Real.pi * l i) / 2) - v i ^ 2 / (2 * l i)) := by
  rw [gauss_eq hl, Real.log_prod (fun i _ => (g_pos (hl i) _).ne')]
  exact Finset.sum_congr rfl fun i _ => log_g (hl i) _

lemma entropy_eq {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) :
    entropy (gauss l) = ∑ i, (-(Real.log (2 * Real.pi * l i) / 2) - 1 / 2) := by
  unfold entropy
  have e : ∀ v, gauss l v * Real.log (gauss l v) =
      ∑ i, (fun x => -(Real.log (2 * Real.pi * l i) / 2) - x ^ 2 / (2 * l i)) (v i) * gauss l v := by
    intro v; rw [log_gauss hl, mul_comm, Finset.sum_mul]
  have e2 : ∀ i, (fun x => (-(Real.log (2 * Real.pi * l i) / 2) - x ^ 2 / (2 * l i)) * g (l i) x) =
      fun x => -(Real.log (2 * Real.pi * l i) / 2) * g (l i) x - (1 / (2 * l i)) * (x ^ 2 * g (l i) x) := by
    intro i; ext x; ring
  have I1 := fun i => (g_int (hl i)).const_mul (-(Real.log (2 * Real.pi * l i) / 2))
  have I2 := fun i => (g_sq_int (hl i)).const_mul (1 / (2 * l i))
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => marg_int hl i (fun x => -(Real.log (2 * Real.pi * l i) / 2) - x ^ 2 / (2 * l i)) (by rw [e2]; exact (I1 i).sub (I2 i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marg hl i (fun x => -(Real.log (2 * Real.pi * l i) / 2) - x ^ 2 / (2 * l i)), e2,
    integral_sub (I1 i) (I2 i), integral_const_mul, integral_const_mul, g_one (hl i), g_sq (hl i)]
  have := (hl i).ne'
  field_simp

lemma score {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (v : Fin 3 → ℝ) (i : Fin 3) :
    deriv (fun s => Real.log (gauss l (Function.update v i s) /
      gauss (fun _ => 1) (Function.update v i s))) (v i) = (1 - 1 / l i) * v i := by
  have h1 : ∀ i : Fin 3, 0 < (fun _ : Fin 3 => (1 : ℝ)) i := fun _ => one_pos
  have pos : ∀ {l : Fin 3 → ℝ}, (∀ i, 0 < l i) → ∀ v, gauss l v ≠ 0 := fun {l} h v => by
    rw [gauss_eq h]; exact (Finset.prod_pos fun i _ => g_pos (h i) _).ne'
  have e : (fun s => Real.log (gauss l (Function.update v i s) / gauss (fun _ => 1) (Function.update v i s))) =
      fun s => ∑ j, ((-(Real.log (2 * Real.pi * l j) / 2) - Function.update v i s j ^ 2 / (2 * l j)) -
        (-(Real.log (2 * Real.pi * 1) / 2) - Function.update v i s j ^ 2 / (2 * 1))) := by
    ext s
    rw [Real.log_div (pos hl _) (pos h1 _), log_gauss hl, log_gauss h1, ← Finset.sum_sub_distrib]
  rw [e]
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin 3)), HasDerivAt (fun s => ((-(Real.log (2 * Real.pi * l j) / 2) -
        Function.update v i s j ^ 2 / (2 * l j)) -
        (-(Real.log (2 * Real.pi * 1) / 2) - Function.update v i s j ^ 2 / (2 * 1))))
        (if j = i then (1 - 1 / l i) * v i else 0) (v i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, if_true]
      have h := (((hasDerivAt_pow 2 (v j)).div_const (2 * l j)).const_sub (-(Real.log (2 * Real.pi * l j) / 2))).sub
        (((hasDerivAt_pow 2 (v j)).div_const (2 * 1)).const_sub (-(Real.log (2 * Real.pi * 1) / 2)))
      refine h.congr_deriv ?_
      have := (hl j).ne'
      field_simp
      ring
    · simp only [Function.update_of_ne hj, if_neg hj]
      exact hasDerivAt_const _ _
  rw [(HasDerivAt.fun_sum hd).deriv]
  simp

lemma fisher_eq {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (τ : ℝ) :
    fisherRate τ (gauss l) = -(1 / τ) * ∑ i, (1 / l i - 1) ^ 2 * l i := by
  unfold fisherRate
  congr 1
  simp_rw [score hl, Finset.sum_mul]
  have e2 : ∀ i, (fun x => ((1 - 1 / l i) * x) ^ 2 * g (l i) x) =
      fun x => (1 - 1 / l i) ^ 2 * (x ^ 2 * g (l i) x) := by
    intro i; ext x; ring
  rw [integral_finsetSum _ fun i _ => marg_int hl i (fun x => ((1 - 1 / l i) * x) ^ 2)
    (by rw [e2]; exact (g_sq_int (hl i)).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marg hl i (fun x => ((1 - 1 / l i) * x) ^ 2), e2, integral_const_mul, g_sq (hl i)]
  ring

lemma relax_deriv (p μ : ℝ) (l₀ : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun r => relax p μ l₀ r i) (-(p / μ) * (relax p μ l₀ t i - 1)) t := by
  unfold relax
  have h := ((((hasDerivAt_id t).const_mul (-(p / μ))).exp).const_mul (l₀ i - 1)).const_add 1
  refine h.congr_deriv ?_
  simp; ring

lemma relax_pos {p μ : ℝ} {l₀ : Fin 3 → ℝ} (h : ∀ i, 0 < l₀ i) (hp : 0 < p) (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) : 0 < relax p μ l₀ t i := by
  unfold relax
  have h1 : Real.exp (-(p / μ) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ p / μ * t := by positivity
    linarith
  have h2 := Real.exp_pos (-(p / μ) * t)
  nlinarith [mul_pos (h i) h2]

end GaussEntropy

open GaussEntropy OMA.S_arxiv_2509_06610_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610_c2.main := by
  intro l₀ p μ τ h0 hs hne hp hμ hτ
  refine ⟨by ext i; simp [relax], fun t ht => ?_⟩
  have hl := relax_pos h0 hp hμ ht
  have hder : HasDerivAt (fun r => entropy (gauss (relax p μ l₀ r)))
      (-(p / (2 * μ)) * ∑ i, (1 / relax p μ l₀ t i - 1)) t := by
    have hev : ∀ᶠ r in nhds t, ∀ i, 0 < relax p μ l₀ r i :=
      Filter.eventually_all.2 fun i => (relax_deriv p μ l₀ t i).continuousAt.eventually (lt_mem_nhds (hl i))
    have hd : HasDerivAt (fun r => ∑ i, (-(Real.log (2 * Real.pi * relax p μ l₀ r i) / 2) - 1 / 2))
        (∑ i, -(2 * Real.pi * (-(p / μ) * (relax p μ l₀ t i - 1)) / (2 * Real.pi * relax p μ l₀ t i) / 2)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact (((((relax_deriv p μ l₀ t i).const_mul (2 * Real.pi)).log
        (by have := hl i; positivity)).div_const 2).neg).sub_const _
    refine (hd.congr_of_eventuallyEq (hev.mono fun r hr => entropy_eq hr)).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hl i).ne'
    have := Real.pi_ne_zero
    field_simp
    ring
  have hfi := fisher_eq hl τ
  have hsum : ∑ i, relax p μ l₀ t i = 3 := by
    have : ∑ i, relax p μ l₀ t i = 3 + (∑ i, l₀ i - 3) * Real.exp (-(p / μ) * t) := by
      simp [relax, Fin.sum_univ_three]; ring
    rw [this, hs]; simp
  have hne' : ∃ i, relax p μ l₀ t i ≠ 1 := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, fun h => ?_⟩
    have : (l₀ i - 1) * Real.exp (-(p / μ) * t) = 0 := by unfold relax at h; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hi (by linarith)
    · exact (Real.exp_pos _).ne' h
  rw [hder.deriv, hfi]
  refine ⟨relax_deriv p μ l₀ t, hder, rfl, ?_⟩
  generalize relax p μ l₀ t = l at *
  have hS : ∑ i, (1 / l i - 1) ^ 2 * l i = ∑ i, (1 / l i - 1) := by
    have : ∑ i, (1 / l i - 1) ^ 2 * l i = ∑ i, (1 / l i - 1) + (∑ i, l i - 3) := by
      have h3 : (3 : ℝ) = ∑ _i : Fin 3, (1 : ℝ) := by simp
      rw [h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hl i).ne'
      field_simp
      ring
    rw [this, hsum]; ring
  have hP : 0 < ∑ i, (1 / l i - 1) := by
    rw [← hS]
    obtain ⟨i, hi⟩ := hne'
    refine Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hl j).le) ⟨i, Finset.mem_univ i, ?_⟩
    have : 1 / l i - 1 ≠ 0 := by
      intro h; apply hi
      have := (hl i).ne'
      field_simp at h
      linarith
    have := hl i
    positivity
  rw [hS]
  generalize ∑ i, (1 / l i - 1) = A at *
  have k1 : 0 < p / (2 * μ) * A := by positivity
  have k2 : 0 < 1 / τ * A := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  constructor
  · intro h
    have h' : p / (2 * μ) = 1 / τ := by
      have := mul_right_cancel₀ hP.ne' h; linarith
    field_simp at h' ⊢
    linarith
  · rintro rfl
    congr 2
    field_simp
