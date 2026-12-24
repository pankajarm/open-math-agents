import OMAStatements.S_mo_302882
import Mathlib

namespace OMA_H_S
open OMA.S_mo_302882

lemma hx (t c x : ℝ) : HasDerivAt (fun v => Real.exp (-((v + c) ^ 2) / (4 * t)))
    (Real.exp (-((x + c) ^ 2) / (4 * t)) * (-(2 * (x + c)) / (4 * t))) x := by
  have h : HasDerivAt (fun v : ℝ => -((v + c) ^ 2) / (4 * t)) (-(2 * (x + c)) / (4 * t)) x := by
    have := ((((hasDerivAt_id x).add_const c).pow 2).neg).div_const (4 * t)
    exact this.congr_deriv (by simp)
  exact h.exp

lemma hxx (t c x : ℝ) : HasDerivAt (fun v => Real.exp (-((v + c) ^ 2) / (4 * t)) * (-(2 * (v + c)) / (4 * t)))
    (Real.exp (-((x + c) ^ 2) / (4 * t)) * (-(2 * (x + c)) / (4 * t)) * (-(2 * (x + c)) / (4 * t))
      + Real.exp (-((x + c) ^ 2) / (4 * t)) * (-2 / (4 * t))) x := by
  have h : HasDerivAt (fun v : ℝ => -(2 * (v + c)) / (4 * t)) (-2 / (4 * t)) x := by
    have := ((((hasDerivAt_id x).add_const c).const_mul 2).neg).div_const (4 * t)
    exact this.congr_deriv (by simp)
  exact (hx t c x).mul h

lemma ht (z t : ℝ) (h0 : 0 < t) : HasDerivAt (fun s => gauss s z)
    (gauss t z * (z ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have hp : 0 < 4 * Real.pi * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have h2 := (h1.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  have h3 : HasDerivAt (fun s : ℝ => -(z ^ 2) / (4 * s)) (z ^ 2 / (4 * t ^ 2)) t := by
    have := ((hasDerivAt_inv h0.ne').const_mul (-(z ^ 2) / 4))
    have e : (fun s : ℝ => -(z ^ 2) / (4 * s)) = fun s => -(z ^ 2) / 4 * s⁻¹ := by
      funext s; ring
    rw [e]
    exact this.congr_deriv (by ring)
  have := h2.mul h3.exp
  refine this.congr_deriv ?_
  unfold gauss
  simp only [Pi.inv_apply]
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.2 hp).ne'
  rw [hs]
  have h4 : 4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t)) = Real.sqrt (4 * Real.pi * t) / (2 * t) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 : ℝ) * hs
  rw [h4]
  have hpi := Real.pi_ne_zero
  have ht0 := h0.ne'
  generalize Real.sqrt (4 * Real.pi * t) = r at hs hs0 ⊢
  rw [← hs]
  field_simp
  ring

end OMA_H_S

open OMA.S_mo_302882 in
theorem OMA.solution : type_of% @OMA.S_mo_302882.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t y
    simp [dirichletKernel, gauss]
  · intro t x y
    unfold dirichletKernel gauss
    rw [add_comm y x, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
  · intro t x y h0
    have hL := ((OMA_H_S.ht (x - y) t h0).sub (OMA_H_S.ht (x + y) t h0)).deriv
    have e : (fun v => dirichletKernel t v y) = fun v => (Real.sqrt (4 * Real.pi * t))⁻¹ *
        (Real.exp (-((v + -y) ^ 2) / (4 * t)) - Real.exp (-((v + y) ^ 2) / (4 * t))) := by
      funext v
      unfold dirichletKernel gauss
      rw [← sub_eq_add_neg]; ring
    have d1 : deriv (fun v => dirichletKernel t v y) = fun v => (Real.sqrt (4 * Real.pi * t))⁻¹ *
        (Real.exp (-((v + -y) ^ 2) / (4 * t)) * (-(2 * (v + -y)) / (4 * t))
          - Real.exp (-((v + y) ^ 2) / (4 * t)) * (-(2 * (v + y)) / (4 * t))) := by
      rw [e]
      funext v
      exact (((OMA_H_S.hx t (-y) v).sub (OMA_H_S.hx t y v)).const_mul _).deriv
    rw [d1]
    refine hL.trans (Eq.trans ?_ (HasDerivAt.deriv (((OMA_H_S.hxx t (-y) x).sub (OMA_H_S.hxx t y x)).const_mul
      (Real.sqrt (4 * Real.pi * t))⁻¹)).symm)
    unfold gauss
    simp only [← sub_eq_add_neg]
    have := h0.ne'
    field_simp
    ring
  · intro t x y h0 hx0 hy0
    have key : dirichletKernel t x y = gauss t (x - y) * (1 - Real.exp (-(x * y) / t)) := by
      unfold dirichletKernel gauss
      have : Real.exp (-((x + y) ^ 2) / (4 * t))
          = Real.exp (-((x - y) ^ 2) / (4 * t)) * Real.exp (-(x * y) / t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have hg : 0 ≤ gauss t (x - y) := by unfold gauss; positivity
    have ha : 0 < x * y / t := by positivity
    have hn : -(x * y) / t = -(x * y / t) := by ring
    refine ⟨key, ?_, ?_⟩
    · rw [key, hn, mul_comm (gauss t (x - y))]
      apply mul_le_mul_of_nonneg_right _ hg
      generalize x * y / t = a at ha ⊢
      have hm0 : 0 ≤ min 1 a := le_min zero_le_one ha.le
      have hm1 : min 1 a ≤ 1 := min_le_left _ _
      have hc := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ)) hm0
        (sub_nonneg.2 hm1) (by ring)
      simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hc
      have : Real.exp (-a) ≤ Real.exp (-min 1 a) :=
        Real.exp_le_exp.2 (neg_le_neg (min_le_right _ _))
      nlinarith
    · rw [key, hn, mul_comm (gauss t (x - y))]
      apply mul_le_mul_of_nonneg_right _ hg
      refine le_min ?_ ?_
      · have := Real.exp_pos (-(x * y / t)); linarith
      · have := Real.add_one_le_exp (-(x * y / t)); linarith
