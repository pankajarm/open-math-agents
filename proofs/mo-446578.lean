import OMAStatements.S_mo_446578
import Mathlib

namespace OMA_H_S

lemma sd (g : ℝ → ℝ) (x : ℝ) (hc : ContinuousAt g x) (h : IsLocalMax g x) :
    deriv (deriv g) x ≤ 0 := by
  by_contra hn
  push Not at hn
  have hmin := isLocalMin_of_deriv_deriv_pos hn h.deriv_eq_zero hc
  have he : g =ᶠ[nhds x] fun _ => g x := by
    filter_upwards [h, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have := he.deriv.deriv_eq
  simp at this
  linarith

lemma sub2 (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ)
    (h : IsLocalMax (fun t => f t - g t) x) : deriv (deriv f) x ≤ deriv (deriv g) x := by
  have h1 := sd _ x (hf.continuous.sub hg.continuous).continuousAt h
  have e : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t := by
    funext t
    exact deriv_sub (hf.differentiable (by norm_num) t) (hg.differentiable (by norm_num) t)
  have df : Differentiable ℝ (deriv f) :=
    (hf.deriv' (n := 1)).differentiable (by norm_num)
  have dg : Differentiable ℝ (deriv g) :=
    (hg.deriv' (n := 1)).differentiable (by norm_num)
  change deriv (deriv (fun t => f t - g t)) x ≤ 0 at h1
  rw [e, deriv_fun_sub (df x) (dg x)] at h1
  linarith

lemma mono (a w₁ w₂ : ℝ) (ha : 0 ≤ a) (h : w₁ < w₂) :
    OMA.S_mo_446578.wanAuRhs a w₁ < OMA.S_mo_446578.wanAuRhs a w₂ := by
  unfold OMA.S_mo_446578.wanAuRhs
  have h1 : Real.exp (2 * w₁) < Real.exp (2 * w₂) := Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp (-2 * w₂) ≤ Real.exp (-2 * w₁) := Real.exp_le_exp.2 (by linarith)
  have := mul_le_mul_of_nonneg_left h2 ha
  linarith

lemma d2 (c y x : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    deriv (deriv (fun t => c * Real.log (t ^ 2 + y ^ 2))) x
      = c * ((2 * (x ^ 2 + y ^ 2) - 2 * x * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2) := by
  have hev : ∀ᶠ s in nhds x, s ^ 2 + y ^ 2 ≠ 0 :=
    (show ContinuousAt (fun s : ℝ => s ^ 2 + y ^ 2) x by fun_prop).eventually_ne h
  have hin : ∀ s : ℝ, HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * s) s := by
    intro s
    simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2)
  have he : deriv (fun t => c * Real.log (t ^ 2 + y ^ 2))
      =ᶠ[nhds x] fun s => c * (2 * s / (s ^ 2 + y ^ 2)) := by
    filter_upwards [hev] with s hs
    exact (((hin s).log hs).const_mul c).deriv
  rw [he.deriv_eq]
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  exact ((h2.div (hin x) h).const_mul c).deriv

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_446578.main := by
  refine ⟨OMA_H_S.mono, ?_, ?_, ?_, ?_⟩
  · intro a w₁ w₂ x₀ y₀ ha c1 c2 c3 c4 m1 m2 h1 h2
    have e1 := OMA_H_S.sub2 _ _ c1 c2 x₀ m1
    have e2 := OMA_H_S.sub2 _ _ c3 c4 y₀ m2
    unfold OMA.S_mo_446578.lap2 at h1 h2
    by_contra hn
    push Not at hn
    have := OMA_H_S.mono a _ _ ha hn
    linarith
  · intro φ₀ hφ w x y
    have hn : 0 < ‖φ₀‖ := norm_pos_iff.2 hφ
    simp only [w, OMA.S_mo_446578.lap2, OMA.S_mo_446578.wanAuRhs, deriv_const', add_zero]
    rw [show 2 * (Real.log ‖φ₀‖ / 2) = Real.log ‖φ₀‖ by ring,
      show -2 * (Real.log ‖φ₀‖ / 2) = -Real.log ‖φ₀‖ by ring, Real.exp_neg, Real.exp_log hn]
    field_simp
    ring
  · intro k x y h w
    have hl : OMA.S_mo_446578.lap2 w x y = 0 := by
      have a1 := OMA_H_S.d2 ((k : ℝ) / 4) y x h
      have a2 := OMA_H_S.d2 ((k : ℝ) / 4) x y (by rwa [add_comm])
      have e : (fun t => w x t) = fun t => (k : ℝ) / 4 * Real.log (t ^ 2 + x ^ 2) := by
        funext t
        simp only [w, add_comm]
      unfold OMA.S_mo_446578.lap2
      change deriv (deriv (fun t => w t y)) x + deriv (deriv (fun t => w x t)) y = 0
      rw [e]
      simp only [w]
      rw [a1, a2, add_comm (y ^ 2) (x ^ 2)]
      ring
    have hr : OMA.S_mo_446578.wanAuRhs ((x ^ 2 + y ^ 2) ^ k) (w x y) = 0 := by
      have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) h.symm
      have e : (x ^ 2 + y ^ 2) ^ k = Real.exp (k * Real.log (x ^ 2 + y ^ 2)) := by
        rw [Real.exp_nat_mul, Real.exp_log hp]
      unfold OMA.S_mo_446578.wanAuRhs
      rw [e, ← Real.exp_add, sub_eq_zero]
      congr 1
      simp only [w]
      ring
    exact ⟨hl, hr, hl.trans hr.symm⟩
  · intro a w l ha hl
    have key : -Real.exp (-2 * w) * l = -1 + a * Real.exp (-4 * w) := by
      have e1 : Real.exp (-2 * w) * Real.exp (2 * w) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have e2 : Real.exp (-4 * w) = Real.exp (-2 * w) * Real.exp (-2 * w) := by
        rw [← Real.exp_add]; ring_nf
      rw [hl, OMA.S_mo_446578.wanAuRhs, e2]
      linear_combination -e1
    refine ⟨key, ?_⟩
    have e3 : a * Real.exp (-4 * w) = Real.exp (Real.log a + -4 * w) := by
      rw [Real.exp_add, Real.exp_log ha]
    rw [key, e3, neg_add_lt_iff_lt_add, add_zero, Real.exp_lt_one_iff]
    constructor <;> intro <;> linarith
