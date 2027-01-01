import OMAStatements.S_mo_31920_c2
import Mathlib

namespace W4g31920
open Matrix OMA.S_mo_31920_c2

abbrev V := Fin 3 → ℝ

/-- Linear combination of the frame `p`, `v`, `p × v`. -/
def fr (p v : V) (a b c : ℝ) : V := a • p + b • v + c • (p ⨯₃ v)

theorem lagrange (p v : V) (h1 : p ⬝ᵥ p = 1) (h2 : v ⬝ᵥ v = 1) (h3 : p ⬝ᵥ v = 0) :
    (p ⨯₃ v) ⬝ᵥ (p ⨯₃ v) = 1 := by
  rw [cross_dot_cross, h1, h2, h3]; simp

theorem fr_dot (p v : V) (h1 : p ⬝ᵥ p = 1) (h2 : v ⬝ᵥ v = 1) (h3 : p ⬝ᵥ v = 0)
    (a b c a' b' c' : ℝ) : fr p v a b c ⬝ᵥ fr p v a' b' c' = a * a' + b * b' + c * c' := by
  have h3' : v ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact h3
  have h4 := lagrange p v h1 h2 h3
  have h5 : p ⬝ᵥ (p ⨯₃ v) = 0 := dot_self_cross p v
  have h6 : v ⬝ᵥ (p ⨯₃ v) = 0 := dot_cross_self p v
  have h5' : (p ⨯₃ v) ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact h5
  have h6' : (p ⨯₃ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact h6
  simp only [fr, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h3',
    h4, h5, h6, h5', h6', smul_eq_mul]
  ring

theorem fr_cross (p v : V) (h1 : p ⬝ᵥ p = 1) (h2 : v ⬝ᵥ v = 1) (h3 : p ⬝ᵥ v = 0)
    (a b c a' b' c' : ℝ) : fr p v a b c ⨯₃ fr p v a' b' c' =
      fr p v (b * c' - c * b') (c * a' - a * c') (a * b' - b * a') := by
  have e1 : v ⨯₃ (p ⨯₃ v) = p := by
    rw [cross_cross_eq_smul_sub_smul', h2, h3]; simp
  have e2 : p ⨯₃ (p ⨯₃ v) = -v := by
    rw [cross_cross_eq_smul_sub_smul', h1, h3]; simp
  have e3 : (p ⨯₃ v) ⨯₃ v = -p := by rw [← cross_anticomm, e1]
  have e4 : (p ⨯₃ v) ⨯₃ p = v := by rw [← cross_anticomm, e2, neg_neg]
  have e5 : v ⨯₃ p = -(p ⨯₃ v) := (cross_anticomm p v).symm
  simp only [fr, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    e1, e2, e3, e4, e5]
  module

theorem fr_deriv (p v : V) {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => fr p v (a t) (b t) (c t)) (fr p v a' b' c') t :=
  ((ha.smul_const p).add (hb.smul_const v)).add (hc.smul_const _)

noncomputable def sol (κ : ℝ) (p v : V) (t : ℝ) : V :=
  fr p v ((κ ^ 2 + Real.cos (√(1 + κ ^ 2) * t)) / (1 + κ ^ 2))
    (Real.sin (√(1 + κ ^ 2) * t) / √(1 + κ ^ 2)) (κ * (1 - Real.cos (√(1 + κ ^ 2) * t)) / (1 + κ ^ 2))

noncomputable def sol' (κ : ℝ) (p v : V) (t : ℝ) : V :=
  fr p v (-Real.sin (√(1 + κ ^ 2) * t) / √(1 + κ ^ 2))
    (Real.cos (√(1 + κ ^ 2) * t)) (κ * Real.sin (√(1 + κ ^ 2) * t) / √(1 + κ ^ 2))

noncomputable def sol'' (κ : ℝ) (p v : V) (t : ℝ) : V :=
  fr p v (-Real.cos (√(1 + κ ^ 2) * t)) (-√(1 + κ ^ 2) * Real.sin (√(1 + κ ^ 2) * t))
    (κ * Real.cos (√(1 + κ ^ 2) * t))

theorem wpos (κ : ℝ) : 0 < √(1 + κ ^ 2) := Real.sqrt_pos.2 (by positivity)
theorem wsq (κ : ℝ) : √(1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 := Real.sq_sqrt (by positivity)

theorem dcos (w t : ℝ) : HasDerivAt (fun t => Real.cos (w * t)) (-Real.sin (w * t) * (w * 1)) t :=
  ((hasDerivAt_id t).const_mul w).cos
theorem dsin (w t : ℝ) : HasDerivAt (fun t => Real.sin (w * t)) (Real.cos (w * t) * (w * 1)) t :=
  ((hasDerivAt_id t).const_mul w).sin

theorem sol_d (κ : ℝ) (p v : V) (t : ℝ) : HasDerivAt (sol κ p v) (sol' κ p v t) t := by
  have h0 := (wpos κ).ne'
  have h2 := wsq κ
  have hk : (1 + κ ^ 2) ≠ 0 := by positivity
  have hq : ∀ x : ℝ, x * √(1 + κ ^ 2) / (1 + κ ^ 2) = x / √(1 + κ ^ 2) := by
    intro x
    rw [div_eq_div_iff hk h0]; linear_combination x * h2
  apply fr_deriv
  · refine (((dcos √(1 + κ ^ 2) t).const_add (κ ^ 2)).div_const (1 + κ ^ 2)).congr_deriv ?_
    rw [mul_one, hq]
  · refine ((dsin √(1 + κ ^ 2) t).div_const √(1 + κ ^ 2)).congr_deriv ?_
    field_simp
  · refine ((((dcos √(1 + κ ^ 2) t).const_sub 1).const_mul κ).div_const (1 + κ ^ 2)).congr_deriv ?_
    rw [← hq]; ring

theorem sol_d' (κ : ℝ) (p v : V) (t : ℝ) : HasDerivAt (sol' κ p v) (sol'' κ p v t) t := by
  have h0 := (wpos κ).ne'
  apply fr_deriv
  · refine ((dsin √(1 + κ ^ 2) t).neg.div_const √(1 + κ ^ 2)).congr_deriv ?_
    field_simp
  · refine (dcos √(1 + κ ^ 2) t).congr_deriv ?_
    ring
  · refine (((dsin √(1 + κ ^ 2) t).const_mul κ).div_const √(1 + κ ^ 2)).congr_deriv ?_
    field_simp

theorem sol_curv (κ : ℝ) (p v : V) (h1 : p ⬝ᵥ p = 1) (h2 : v ⬝ᵥ v = 1) (h3 : p ⬝ᵥ v = 0) :
    ConstCurv κ (sol κ p v) := by
  have d1 : deriv (sol κ p v) = sol' κ p v := funext fun t => (sol_d κ p v t).deriv
  have d2 : deriv (sol' κ p v) = sol'' κ p v := funext fun t => (sol_d' κ p v t).deriv
  have h0 := (wpos κ).ne'
  have hw := wsq κ
  have hk : (1 + κ ^ 2) ≠ 0 := by positivity
  refine ⟨?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · unfold sol fr
    fun_prop
  · have hc := Real.sin_sq_add_cos_sq (√(1 + κ ^ 2) * t)
    rw [sol, fr_dot p v h1 h2 h3]
    generalize Real.sin (√(1 + κ ^ 2) * t) = S at *
    generalize Real.cos (√(1 + κ ^ 2) * t) = K at *
    have e : S / √(1 + κ ^ 2) * (S / √(1 + κ ^ 2)) = S ^ 2 / (1 + κ ^ 2) := by
      rw [div_mul_div_comm, ← pow_two, ← pow_two, hw]
    rw [e]
    field_simp
    linear_combination (1 + κ ^ 2) * hc
  · have hc := Real.sin_sq_add_cos_sq (√(1 + κ ^ 2) * t)
    rw [d1, sol', fr_dot p v h1 h2 h3]
    generalize Real.sin (√(1 + κ ^ 2) * t) = S at *
    generalize Real.cos (√(1 + κ ^ 2) * t) = K at *
    generalize √(1 + κ ^ 2) = w at *
    field_simp
    linear_combination w ^ 2 * hc - S ^ 2 * hw
  · have hc := Real.sin_sq_add_cos_sq (√(1 + κ ^ 2) * t)
    rw [d1, d2, sol, sol', sol'', fr_cross p v h1 h2 h3]
    generalize Real.sin (√(1 + κ ^ 2) * t) = S at *
    generalize Real.cos (√(1 + κ ^ 2) * t) = K at *
    generalize √(1 + κ ^ 2) = w at *
    have add : ∀ a b c a' b' c' : ℝ, fr p v a b c + fr p v a' b' c' =
        fr p v (a + a') (b + b') (c + c') := by intros; unfold fr; module
    have smu : ∀ k a b c : ℝ, k • fr p v a b c = fr p v (k * a) (k * b) (k * c) := by
      intros; unfold fr; module
    rw [add, smu]
    rw [← hw]
    have hκ : κ ^ 2 = w ^ 2 - 1 := by linarith
    congr 1
    · field_simp
      linear_combination (-K) * hw - κ ^ 2 * hc
    · field_simp
      linear_combination (-S * (w ^ 2 + κ ^ 2)) * hw
    · field_simp
      linear_combination κ * K * hw - κ * hc

/-- Solutions of the scalar harmonic equation. -/
theorem harmonic {w : ℝ} (hw : w ≠ 0) (f g : ℝ → ℝ) (h1 : ∀ t, HasDerivAt f (g t) t)
    (h2 : ∀ t, HasDerivAt g (-w ^ 2 * f t) t) (t : ℝ) :
    f t = f 0 * Real.cos (w * t) + g 0 / w * Real.sin (w * t) := by
  have hA : ∀ t, f t * Real.cos (w * t) - g t / w * Real.sin (w * t) = f 0 := by
    intro t
    have := is_const_of_deriv_eq_zero
      (f := fun t => f t * Real.cos (w * t) - g t / w * Real.sin (w * t))
      (fun t => (((h1 t).mul (dcos w t)).sub (((h2 t).div_const w).mul (dsin w t))).differentiableAt)
      (fun t => by
        have hh : HasDerivAt (fun t => f t * Real.cos (w * t) - g t / w * Real.sin (w * t)) _ t :=
          ((h1 t).mul (dcos w t)).sub (((h2 t).div_const w).mul (dsin w t))
        rw [hh.deriv]
        field_simp; ring) t 0
    simpa using this
  have hB : ∀ t, f t * Real.sin (w * t) + g t / w * Real.cos (w * t) = g 0 / w := by
    intro t
    have := is_const_of_deriv_eq_zero
      (f := fun t => f t * Real.sin (w * t) + g t / w * Real.cos (w * t))
      (fun t => (((h1 t).mul (dsin w t)).add (((h2 t).div_const w).mul (dcos w t))).differentiableAt)
      (fun t => by
        have hh : HasDerivAt (fun t => f t * Real.sin (w * t) + g t / w * Real.cos (w * t)) _ t :=
          ((h1 t).mul (dsin w t)).add (((h2 t).div_const w).mul (dcos w t))
        rw [hh.deriv]
        field_simp; ring) t 0
    simpa using this
  have hc := Real.sin_sq_add_cos_sq (w * t)
  rw [← hA t, ← hB t]
  linear_combination (-f t) * hc

theorem dcross {f g : ℝ → V} {f' g' : V} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t ⨯₃ g t) (f' ⨯₃ g t + f t ⨯₃ g') t := by
  have hf := hasDerivAt_pi.1 hf
  have hg := hasDerivAt_pi.1 hg
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))).congr_deriv (by simp [cross_apply]; ring)
  · exact (((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))).congr_deriv (by simp [cross_apply]; ring)
  · exact (((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))).congr_deriv (by simp [cross_apply]; ring)

theorem ddot {f g : ℝ → V} {f' g' : V} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have hf := hasDerivAt_pi.1 hf
  have hg := hasDerivAt_pi.1 hg
  have e : (fun t => f t ⬝ᵥ g t) = fun t => f t 0 * g t 0 + f t 1 * g t 1 + f t 2 * g t 2 := by
    funext t; simp [dotProduct, Fin.sum_univ_three]
  rw [e]
  exact ((((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))).congr_deriv
    (by simp [dotProduct, Fin.sum_univ_three]; ring)

theorem orth {κ : ℝ} {γ : ℝ → V} (h : ConstCurv κ γ) (t : ℝ) : γ t ⬝ᵥ deriv γ t = 0 := by
  have hd := ((h.1.differentiable (by norm_num)) t).hasDerivAt
  have h1 := (ddot hd hd).deriv
  have h2 : (fun t => γ t ⬝ᵥ γ t) = fun _ => 1 := funext h.2.1
  rw [h2, deriv_const, dotProduct_comm (deriv γ t)] at h1
  linarith

theorem eq_sol {κ : ℝ} {γ : ℝ → V} (h : ConstCurv κ γ) : γ = sol κ (γ 0) (deriv γ 0) := by
  have hd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t => ((h.1.differentiable (by norm_num)) t).hasDerivAt
  have hc1 : ContDiff ℝ 1 (deriv γ) := by
    have := h.1
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
    exact this.2.2
  have hd' : ∀ t, HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    fun t => ((hc1.differentiable (by norm_num)) t).hasDerivAt
  have e2 : ∀ t, deriv (deriv γ) t = κ • (γ t ⨯₃ deriv γ t) - γ t := fun t => by
    rw [← h.2.2.2 t]; abel
  -- the axis vector is conserved
  have hb : ∀ t, κ • γ t + γ t ⨯₃ deriv γ t = κ • γ 0 + γ 0 ⨯₃ deriv γ 0 := by
    have hD : ∀ t, HasDerivAt (fun t => κ • γ t + γ t ⨯₃ deriv γ t) 0 t := by
      intro t
      refine (((hd t).const_smul κ).add (dcross (hd t) (hd' t))).congr_deriv ?_
      rw [e2, cross_self, map_sub, map_smul, cross_self, cross_cross_eq_smul_sub_smul',
        h.2.1, orth h]
      simp
    intro t
    exact is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) t 0
  have hw := wsq κ
  have h0 := (wpos κ).ne'
  have hk : (1 + κ ^ 2) ≠ 0 := by positivity
  funext t i
  let b : V := κ • γ 0 + γ 0 ⨯₃ deriv γ 0
  have key := harmonic h0 (fun t => γ t i - κ * b i / (1 + κ ^ 2)) (fun t => deriv γ t i)
    (fun t => (hasDerivAt_pi.1 (hd t) i).sub_const _)
    (fun t => by
      refine (hasDerivAt_pi.1 (hd' t) i).congr_deriv ?_
      have h3 := congrFun (hb t) i
      have h4 := congrFun (e2 t) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3 h4
      have hbi : b i = κ * γ 0 i + (γ 0 ⨯₃ deriv γ 0) i := by simp [b]
      rw [h4, hw, hbi, ← h3]
      field_simp
      ring) t
  have hbi : b i = κ * γ 0 i + (γ 0 ⨯₃ deriv γ 0) i := by simp [b]
  simp only [hbi] at key
  simp only [sol, fr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [sub_eq_iff_eq_add.1 key]
  field_simp
  ring

theorem sol_zero (κ : ℝ) (p v : V) : sol κ p v 0 = p ∧ deriv (sol κ p v) 0 = v := by
  have hk : (1 + κ ^ 2) ≠ 0 := by positivity
  constructor
  · simp [sol, fr, add_comm (κ ^ 2), div_self hk]
  · rw [(sol_d κ p v 0).deriv]; simp [sol', fr]

end W4g31920

open W4g31920 Matrix OMA.S_mo_31920_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_31920_c2.main := by
  intro κ
  constructor
  · intro p v h1 h2 h3
    refine ⟨sol κ p v, ⟨sol_curv κ p v h1 h2 h3, sol_zero κ p v⟩, ?_⟩
    rintro γ ⟨h, hp, hv⟩
    rw [eq_sol h, hp, hv]
  · intro γ h
    have hp := h.2.1 0
    have hv := h.2.2.1 0
    have ho := orth h 0
    have hw := wsq κ
    have h0 := (wpos κ).ne'
    have hpos := wpos κ
    have hk : (1 + κ ^ 2) ≠ 0 := by positivity
    rw [eq_sol h]
    generalize γ 0 = p at *
    generalize deriv γ 0 = v at *
    refine ⟨fun t => ?_, fun s hs t ht hst => ?_, ?_⟩
    · have : √(1 + κ ^ 2) * (t + 2 * Real.pi / √(1 + κ ^ 2)) = √(1 + κ ^ 2) * t + 2 * Real.pi := by
        field_simp
      simp only [sol, this, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · have e1 := congrArg (fun x => fr p v 1 0 (-κ) ⬝ᵥ x) hst
      have e2 := congrArg (fun x => fr p v 0 1 0 ⬝ᵥ x) hst
      simp only [sol, fr_dot p v hp hv ho] at e1 e2
      have hS : Real.sin (√(1 + κ ^ 2) * s) = Real.sin (√(1 + κ ^ 2) * t) := by
        field_simp at e2; exact mul_left_cancel₀ hk (by linarith)
      have hC : Real.cos (√(1 + κ ^ 2) * s) = Real.cos (√(1 + κ ^ 2) * t) := by
        field_simp at e1
        exact mul_left_cancel₀ (mul_ne_zero h0 hk) (by linarith)
      have h1 : Real.cos (√(1 + κ ^ 2) * s - √(1 + κ ^ 2) * t) = 1 := by
        rw [Real.cos_sub, hS, hC]
        linarith [Real.sin_sq_add_cos_sq (√(1 + κ ^ 2) * t)]
      have b1 := (lt_div_iff₀ hpos).1 hs.2
      have b2 := (lt_div_iff₀ hpos).1 ht.2
      have b3 := mul_nonneg hs.1 hpos.le
      have b4 := mul_nonneg ht.1 hpos.le
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h1
      rw [← mul_sub] at this
      have := (mul_eq_zero.1 this).resolve_left h0
      linarith
    · refine ⟨fr p v (κ / √(1 + κ ^ 2)) 0 (1 / √(1 + κ ^ 2)), ?_, fun t => ?_⟩
      · rw [fr_dot p v hp hv ho]
        generalize √(1 + κ ^ 2) = w at *
        field_simp
        linarith
      · rw [sol, fr_dot p v hp hv ho]
        field_simp
        ring
