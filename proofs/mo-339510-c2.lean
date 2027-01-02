import OMAStatements.S_mo_339510_c2
import Mathlib

namespace Lyap339510

open MeasureTheory Filter Topology OMA.S_mo_339510_c2

variable {d : ℕ} {X : Type}

/-- The inverse cocycle. -/
noncomputable def invCocycle (T : X → X) (Binv : X → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) : ℕ → X → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))
  | 0, _ => ContinuousLinearMap.id ℝ _
  | n + 1, x => (invCocycle T Binv n x).comp (Binv (T^[n] x))

lemma cocycle_norm (T : X → X) (B : X → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) (C : ℝ) (hC : 1 ≤ C)
    (hB : ∀ x, ‖B x‖ ≤ C) (n : ℕ) (x : X) : ‖cocycle T B n x‖ ≤ C ^ n := by
  induction n with
  | zero =>
    simp only [cocycle, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    simp only [cocycle, pow_succ]
    calc ‖(B (T^[n] x)).comp (cocycle T B n x)‖ ≤ ‖B (T^[n] x)‖ * ‖cocycle T B n x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * C ^ n := by
          apply mul_le_mul (hB _) ih (norm_nonneg _) (by linarith)
      _ = C ^ n * C := by ring

lemma invCocycle_norm (T : X → X) (Binv : X → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) (C : ℝ) (hC : 1 ≤ C)
    (hB : ∀ x, ‖Binv x‖ ≤ C) (n : ℕ) (x : X) : ‖invCocycle T Binv n x‖ ≤ C ^ n := by
  induction n with
  | zero =>
    simp only [invCocycle, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    simp only [invCocycle, pow_succ]
    calc ‖(invCocycle T Binv n x).comp (Binv (T^[n] x))‖
        ≤ ‖invCocycle T Binv n x‖ * ‖Binv (T^[n] x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C ^ n * C := by
          apply mul_le_mul ih (hB _) (norm_nonneg _) (by positivity)

lemma inv_left (T : X → X) (B Binv : X → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))))
    (hinv : ∀ x, (Binv x).comp (B x) = ContinuousLinearMap.id ℝ _) (n : ℕ) (x : X) (v : (EuclideanSpace ℝ (Fin d))) :
    invCocycle T Binv n x (cocycle T B n x v) = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [invCocycle, cocycle, ContinuousLinearMap.comp_apply]
    have h := congrArg (fun L => L (cocycle T B n x v)) (hinv (T^[n] x))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [h, ih]

/-- Eigenvalue bounds for `Aᵀ A` when `‖A‖ ≤ K` and `‖v‖ ≤ K ‖A v‖`. -/
lemma eig_bounds (A : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) (K : ℝ) (hK : 0 < K) (hA : ‖A‖ ≤ K)
    (hinv : ∀ v, ‖v‖ ≤ K * ‖A v‖) (m : ℝ) (v : (EuclideanSpace ℝ (Fin d))) (hv : v ≠ 0)
    (he : ContinuousLinearMap.adjoint A (A v) = m • v) :
    0 < m ∧ (K ^ 2)⁻¹ ≤ m ∧ m ≤ K ^ 2 := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have key : m * ‖v‖ ^ 2 = ‖A v‖ ^ 2 := by
    have h1 : inner ℝ (ContinuousLinearMap.adjoint A (A v)) v = inner ℝ (A v) (A v) :=
      ContinuousLinearMap.adjoint_inner_left A v (A v)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact h1
  have hup : ‖A v‖ ≤ K * ‖v‖ := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA hvpos.le)
  have hlo : ‖v‖ ≤ K * ‖A v‖ := hinv v
  have hAv : 0 < ‖A v‖ := by
    by_contra h
    push Not at h
    have : ‖A v‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hlo
    linarith
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hm : 0 < m := by
    have : 0 < m * ‖v‖ ^ 2 := by rw [key]; positivity
    exact pos_of_mul_pos_left this hv2.le
  refine ⟨hm, ?_, ?_⟩
  · -- ‖v‖^2 ≤ K^2 ‖Av‖^2 = K^2 m ‖v‖^2
    have h2 : ‖v‖ ^ 2 ≤ K ^ 2 * (m * ‖v‖ ^ 2) := by
      rw [key]
      have := pow_le_pow_left₀ (norm_nonneg _) hlo 2
      nlinarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  · have h2 : m * ‖v‖ ^ 2 ≤ K ^ 2 * ‖v‖ ^ 2 := by
      rw [key]
      have := pow_le_pow_left₀ (norm_nonneg _) hup 2
      nlinarith
    exact le_of_mul_le_mul_right h2 hv2

lemma log_bound (m K : ℝ) (n : ℕ) (hK : 1 ≤ K) (h1 : ((K ^ n) ^ 2)⁻¹ ≤ m) (h2 : m ≤ (K ^ n) ^ 2)
    (hn : 0 < n) : |Real.log m / (2 * n)| ≤ Real.log K := by
  have hKpos : 0 < K := by linarith
  have hm : 0 < m := lt_of_lt_of_le (by positivity) h1
  have hlogK : Real.log ((K ^ n) ^ 2) = 2 * n * Real.log K := by
    rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hup : Real.log m ≤ 2 * n * Real.log K := by
    rw [← hlogK]; exact Real.log_le_log hm h2
  have hlo : -(2 * n * Real.log K) ≤ Real.log m := by
    rw [← hlogK, ← Real.log_inv]; exact Real.log_le_log (by positivity) h1
  have hnpos : (0 : ℝ) < 2 * n := by positivity
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hnpos]; linarith
  · rw [div_le_iff₀ hnpos]; linarith

lemma exponent_bound (T : X → X) (B Binv : X → ((EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d)))) (C : ℝ) (hC : 1 ≤ C)
    (hB : ∀ x, ‖B x‖ ≤ C) (hBi : ∀ x, ‖Binv x‖ ≤ C)
    (hinv : ∀ x, (Binv x).comp (B x) = ContinuousLinearMap.id ℝ _)
    (n : ℕ) (x : X) (m : ℝ) (v : (EuclideanSpace ℝ (Fin d))) (hv : v ≠ 0)
    (he : ContinuousLinearMap.adjoint (cocycle T B (n + 1) x) (cocycle T B (n + 1) x v) = m • v) :
    0 < m ∧ |Real.log m / (2 * (n + 1))| ≤ Real.log C := by
  have hK : 0 < C ^ (n + 1) := by positivity
  have hinv' : ∀ w, ‖w‖ ≤ C ^ (n + 1) * ‖cocycle T B (n + 1) x w‖ := by
    intro w
    calc ‖w‖ = ‖invCocycle T Binv (n + 1) x (cocycle T B (n + 1) x w)‖ := by
          rw [inv_left T B Binv hinv]
      _ ≤ ‖invCocycle T Binv (n + 1) x‖ * ‖cocycle T B (n + 1) x w‖ := (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ C ^ (n + 1) * ‖cocycle T B (n + 1) x w‖ :=
          mul_le_mul_of_nonneg_right (invCocycle_norm T Binv C hC hBi _ x) (norm_nonneg _)
  obtain ⟨hm, h1, h2⟩ := eig_bounds _ _ hK (cocycle_norm T B C hC hB _ x) hinv' m v hv he
  refine ⟨hm, ?_⟩
  have := log_bound m C (n + 1) hC h1 h2 (Nat.succ_pos n)
  push_cast at this
  exact this

end Lyap339510

open Lyap339510 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_339510_c2.main := by
  intro d X _ μ _ T B Binv C hC hB hBi hinv
  refine ⟨fun n x m v hv he => exponent_bound T B Binv C hC hB hBi hinv n x m v hv he, ?_⟩
  intro f lam hf hmeas hlim
  have hfb : ∀ n x, |f n x| ≤ Real.log C := by
    intro n x
    obtain ⟨m, v, hv, he, hfx⟩ := hf n x
    rw [hfx]; exact (exponent_bound T B Binv C hC hB hBi hinv n x m v hv he).2
  have hlamb : ∀ᵐ x ∂μ, |lam x| ≤ Real.log C := by
    filter_upwards [hlim] with x hx
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hx) (fun n => hfb n x)
  have hlamm : AEStronglyMeasurable lam μ := aestronglyMeasurable_of_tendsto_ae _ hmeas hlim
  have hint : Integrable lam μ :=
    Integrable.of_bound (C := Real.log C) hlamm (by
      filter_upwards [hlamb] with x hx
      rwa [Real.norm_eq_abs])
  refine ⟨hlamb, hint, ?_⟩
  have h0 : (0 : ℝ) = ∫ x, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2 * Real.log C)
    (fun n => ((hmeas n).sub hlamm).norm) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hlamb] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    calc |f n x - lam x| ≤ |f n x| + |lam x| := abs_sub _ _
      _ ≤ 2 * Real.log C := by linarith [hfb n x]
  · filter_upwards [hlim] with x hx
    have : Tendsto (fun n => f n x - lam x) atTop (𝓝 0) := by
      have := hx.sub_const (lam x); simpa using this
    have h2 := (continuous_abs.tendsto (0:ℝ)).comp this
    simp only [abs_zero] at h2
    simpa [Function.comp_def, Real.norm_eq_abs] using h2
