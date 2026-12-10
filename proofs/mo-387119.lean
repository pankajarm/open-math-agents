import OMAStatements.S_mo_387119
import Mathlib

open Filter Topology Complex in
theorem OMA.solution : type_of% @OMA.S_mo_387119.main := by
  refine ⟨fun z => Complex.exp (-(z ^ 2)), ?_, ?_, ?_⟩
  · fun_prop
  · intro t n
    have key : ∀ x : ℝ, ‖Complex.exp (-(((x : ℂ) + (t : ℂ) * I) ^ 2))‖ = Real.exp (t ^ 2 - x ^ 2) := by
      intro x
      rw [Complex.norm_exp]
      congr 1
      have : (((x : ℂ) + (t : ℂ) * I) ^ 2) = ((x ^ 2 - t ^ 2 : ℝ) : ℂ) + ((2 * x * t : ℝ) : ℂ) * I := by
        push_cast; ring_nf; rw [I_sq]; ring
      rw [this]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    simp only [key]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simp [Real.zero_rpow hx.ne']
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have h2 : ∀ x : ℝ, Real.exp (t ^ 2 - x ^ 2) * (n : ℝ) ^ x = Real.exp (t ^ 2 + x * Real.log n - x ^ 2) := by
        intro x
        rw [Real.rpow_def_of_pos hn', ← Real.exp_add]; ring_nf
      simp only [h2]
      apply Real.tendsto_exp_atBot.comp
      have : Tendsto (fun x : ℝ => -(x * (x - Real.log n)) + t ^ 2) atTop atBot := by
        apply tendsto_atBot_add_const_right
        apply tendsto_neg_atTop_atBot.comp
        exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_id (tendsto_atTop_add_const_right _ _ tendsto_id)
      refine this.congr' (Eventually.of_forall fun x => ?_)
      ring
  · intro σ
    exact ⟨(σ + 1 : ℝ), by simp, Complex.exp_ne_zero _⟩
