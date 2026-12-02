import OMAStatements.S_mo_407148
import Mathlib

namespace OMA.W224

noncomputable def m4 (t : ℝ) : ℝ :=
  4 + 2 * Real.sin (2 * t) - (1 / 16) * Real.cos (2 * t) ^ 2 - (1 / 8) * Real.cos (2 * t)

noncomputable def q4 (t : ℝ) : ℝ := Real.cos t * Real.exp (Real.sin (2 * t) / 16)

noncomputable def p4 (t : ℝ) : ℝ :=
  Real.exp (Real.sin (2 * t) / 16) * (-Real.sin t + Real.cos (2 * t) / 8 * Real.cos t)

theorem hs2 (t : ℝ) : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (2 * Real.cos (2 * t)) t := by
  have h : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * t) * (2 * 1)) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  exact h.congr_deriv (by ring)

theorem hc2 (t : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-(2 * Real.sin (2 * t))) t := by
  have h : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-Real.sin (2 * t) * (2 * 1)) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  exact h.congr_deriv (by ring)

theorem hE (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (Real.sin (2 * s) / 16))
    (Real.exp (Real.sin (2 * t) / 16) * (Real.cos (2 * t) / 8)) t := by
  exact ((hs2 t).div_const 16).exp.congr_deriv (by ring)

theorem hq (t : ℝ) : HasDerivAt q4 (p4 t) t := by
  have h : HasDerivAt q4 _ t := (Real.hasDerivAt_cos t).mul (hE t)
  exact h.congr_deriv (by unfold p4; ring)

theorem hp (t : ℝ) : HasDerivAt p4 (-(1/4) * (m4 t * q4 t) - (1/4) * p4 t) t := by
  have h : HasDerivAt p4 _ t := (hE t).mul (((Real.hasDerivAt_sin t).neg).add
    (((hc2 t).div_const 8).mul (Real.hasDerivAt_cos t)))
  refine h.congr_deriv ?_
  unfold p4 m4 q4
  rw [Real.sin_two_mul, Real.cos_two_mul]
  ring

theorem hm (t : ℝ) : 1 ≤ m4 t ∧ m4 t ≤ 7 := by
  unfold m4
  have h1 := Real.neg_one_le_sin (2 * t)
  have h2 := Real.sin_le_one (2 * t)
  have h3 := Real.neg_one_le_cos (2 * t)
  have h4 := Real.cos_le_one (2 * t)
  constructor <;> nlinarith

end OMA.W224

open Filter Topology OMA.W224 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407148.main) := by
  intro h
  have key := h 1 Nat.one_pos (1/4) 1 7 (by norm_num) (fun t => Matrix.of fun _ _ => m4 t)
    (by
      intro i j
      show ContDiff ℝ 1 (fun t => m4 t)
      unfold m4
      fun_prop)
    (by
      refine ⟨by norm_num, by norm_num, fun t _ => ⟨?_, fun v => ?_⟩⟩
      · ext i j; rfl
      · have hm := hm t
        simp only [OMA.S_mo_407148.quadForm, Fin.sum_univ_one, Matrix.of_apply]
        constructor <;> nlinarith [sq_nonneg (v 0)])
    (fun t _ => q4 t) (fun t _ => p4 t)
    (by
      intro t _ i
      refine ⟨hq t, ?_⟩
      have h2 := hp t
      simp only [Fin.sum_univ_one, Matrix.of_apply]
      exact h2.congr_deriv (by ring))
  have h1 := key.1
  have hseq : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h2 := ((continuous_apply (0 : Fin 1)).tendsto _).comp (h1.comp hseq)
  have h3 : ((fun f : Fin 1 → ℝ => f 0) ∘ ((fun (t : ℝ) (_ : Fin 1) => q4 t) ∘
      fun k : ℕ => (k : ℝ) * (2 * Real.pi))) = fun _ => (1 : ℝ) := by
    funext k
    simp only [Function.comp, q4]
    have e : 2 * ((k : ℝ) * (2 * Real.pi)) = ((4 * k : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [e, Real.sin_nat_mul_pi, Real.cos_nat_mul_two_pi]
    simp
  rw [h3] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  simp at this
