import OMAStatements.S_mo_378927
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.P378927

theorem cs_bound (k g : ℝ → ℝ) (hk : Continuous k) (hg : Continuous g)
    (hk1 : ∀ s, k s ^ 2 ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, k s * g s) ^ 2 ≤ t * ∫ s in (0:ℝ)..t, g s ^ 2 := by
  rcases ht.eq_or_lt with rfl | htp
  · simp
  set I := ∫ s in (0:ℝ)..t, k s * g s
  set b := ∫ s in (0:ℝ)..t, g s ^ 2
  set a := ∫ s in (0:ℝ)..t, k s ^ 2
  have ha : a ≤ t := by
    have : ∫ s in (0:ℝ)..t, k s ^ 2 ≤ ∫ s in (0:ℝ)..t, (1:ℝ) :=
      intervalIntegral.integral_mono_on ht
        ((hk.pow 2).intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t)
        (fun s _ => hk1 s)
    simpa using this
  have hexp : ∀ x : ℝ, ∫ s in (0:ℝ)..t, (x * k s + g s) ^ 2 = x ^ 2 * a + 2 * x * I + b := by
    intro x
    have hf : (fun s => (x * k s + g s) ^ 2) =
        fun s => (x ^ 2 * k s ^ 2 + (2 * x) * (k s * g s)) + g s ^ 2 := by
      funext s; ring
    rw [hf, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  have hnn : ∀ x : ℝ, 0 ≤ ∫ s in (0:ℝ)..t, (x * k s + g s) ^ 2 :=
    fun x => intervalIntegral.integral_nonneg ht (fun s _ => sq_nonneg _)
  have h0 := hnn (-I / t)
  rw [hexp] at h0
  have h2 : (-I / t) ^ 2 * a ≤ (-I / t) ^ 2 * t := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  have e1 : (-I / t) ^ 2 * t = I ^ 2 / t := by field_simp
  have e2 : 2 * (-I / t) * I = -2 * (I ^ 2 / t) := by field_simp
  have h3 : I ^ 2 / t ≤ b := by linarith
  rw [div_le_iff₀ htp] at h3
  linarith

end OMA.P378927

open OMA.S_mo_378927 OMA.P378927 in
theorem OMA.solution : type_of% @OMA.S_mo_378927.main := by
  intro lam hlam g hg
  set ω := Real.sqrt lam with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω2 : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let P : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, Real.cos (ω * s) * g s
  let Q : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, Real.sin (ω * s) * g s
  have hcP : Continuous fun s => Real.cos (ω * s) * g s := by fun_prop
  have hcQ : Continuous fun s => Real.sin (ω * s) * g s := by fun_prop
  have hU : ∀ t, duhamelU lam g t = (1 / ω) * (Real.sin (ω * t) * P t - Real.cos (ω * t) * Q t) := by
    intro t
    unfold duhamelU
    rw [← hω]
    congr 1
    rw [show (fun s => Real.sin (ω * (t - s)) * g s) = fun s =>
        Real.sin (ω * t) * (Real.cos (ω * s) * g s) - Real.cos (ω * t) * (Real.sin (ω * s) * g s)
        by funext s; rw [mul_sub, Real.sin_sub]; ring]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  have hV : ∀ t, duhamelV lam g t = Real.cos (ω * t) * P t + Real.sin (ω * t) * Q t := by
    intro t
    unfold duhamelV
    rw [← hω]
    rw [show (fun s => Real.cos (ω * (t - s)) * g s) = fun s =>
        Real.cos (ω * t) * (Real.cos (ω * s) * g s) + Real.sin (ω * t) * (Real.sin (ω * s) * g s)
        by funext s; rw [mul_sub, Real.cos_sub]; ring]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  have hPd : ∀ t, HasDerivAt P (Real.cos (ω * t) * g t) t :=
    fun t => (hcP.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hQd : ∀ t, HasDerivAt Q (Real.sin (ω * t) * g t) t :=
    fun t => (hcQ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => ω * t) ω t := by
    intro t; simpa using (hasDerivAt_id t).const_mul ω
  have hsin : ∀ t, HasDerivAt (fun t : ℝ => Real.sin (ω * t)) (Real.cos (ω * t) * ω) t :=
    fun t => (hlin t).sin
  have hcos : ∀ t, HasDerivAt (fun t : ℝ => Real.cos (ω * t)) (-Real.sin (ω * t) * ω) t :=
    fun t => (hlin t).cos
  have hUf : duhamelU lam g = fun t =>
      (1 / ω) * (Real.sin (ω * t) * P t - Real.cos (ω * t) * Q t) := funext hU
  have hVf : duhamelV lam g = fun t =>
      Real.cos (ω * t) * P t + Real.sin (ω * t) * Q t := funext hV
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hU, P, Q]
  · simp [hV, P, Q]
  · intro t
    rw [hUf]
    have := (((hsin t).mul (hPd t)).sub ((hcos t).mul (hQd t))).const_mul (1 / ω)
    refine this.congr_deriv ?_
    rw [hV]
    field_simp
    ring
  · intro t
    rw [hVf]
    have := ((hcos t).mul (hPd t)).add ((hsin t).mul (hQd t))
    refine this.congr_deriv ?_
    rw [hU, ← hω2]
    field_simp
    have := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination (g t) * this
  · intro t ht
    have hb1 := cs_bound (fun s => Real.sin (ω * (t - s))) g (by fun_prop) hg
      (fun s => by nlinarith [Real.sin_sq_add_cos_sq (ω * (t - s))]) t ht
    have hb2 := cs_bound (fun s => Real.cos (ω * (t - s))) g (by fun_prop) hg
      (fun s => by nlinarith [Real.sin_sq_add_cos_sq (ω * (t - s))]) t ht
    constructor
    · unfold duhamelU
      rw [← hω, mul_pow, div_pow, one_pow, hω2, div_mul_eq_mul_div, one_mul,
        div_le_iff₀ hlam]
      calc (∫ s in (0:ℝ)..t, Real.sin (ω * (t - s)) * g s) ^ 2
          ≤ t * ∫ s in (0:ℝ)..t, g s ^ 2 := hb1
        _ = t / lam * (∫ s in (0:ℝ)..t, g s ^ 2) * lam := by field_simp
    · unfold duhamelV
      rw [← hω, div_le_iff₀ hlam]
      calc (∫ s in (0:ℝ)..t, Real.cos (ω * (t - s)) * g s) ^ 2
          ≤ t * ∫ s in (0:ℝ)..t, g s ^ 2 := hb2
        _ = t / lam * (∫ s in (0:ℝ)..t, g s ^ 2) * lam := by field_simp
