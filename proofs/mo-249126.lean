import OMAStatements.S_mo_249126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249126.main := by
  have hσ : LipschitzWith 1 (fun x : ℝ => 2 + Real.sin x) := by
    refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
    have := Real.lipschitzWith_sin.dist_le_mul a b
    simpa [Real.dist_eq] using this
  have big : ∀ K : NNReal, ∃ x : ℝ, 0 < x ∧ (K:ℝ) < x ∧ Real.sin x = 0 ∧ Real.cos x = 1 := by
    intro K
    obtain ⟨n, hn⟩ := exists_nat_gt (K:ℝ)
    have h3 := Real.pi_gt_three
    have hK := K.coe_nonneg
    have hn0 : (0:ℝ) < n := lt_of_le_of_lt hK hn
    have hlt : (n:ℝ) < n * (2 * Real.pi) := by nlinarith
    refine ⟨n * (2 * Real.pi), by linarith, by linarith, ?_, Real.cos_nat_mul_two_pi n⟩
    have := Real.sin_nat_mul_pi (2 * n)
    push_cast at this
    rw [← this]
    ring_nf
  refine ⟨Real.sin, fun x => 2 + Real.sin x, Real.lipschitzWith_sin, hσ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    have := Real.neg_one_le_sin x
    linarith
  · rintro ⟨K, hK⟩
    obtain ⟨x, hx, hKx, hs, hc⟩ := big K
    have hd : HasDerivAt (fun x => Real.sin x * x) (Real.cos x * x + Real.sin x * 1) x :=
      (Real.hasDerivAt_sin x).mul (hasDerivAt_id x)
    have := hd.le_of_lipschitzOn (Ioi_mem_nhds hx) hK
    rw [hs, hc, Real.norm_eq_abs] at this
    have h2 := le_abs_self (1 * x + 0 * 1)
    linarith
  · rintro ⟨K, hK⟩
    obtain ⟨x, hx, hKx, hs, hc⟩ := big K
    have hd : HasDerivAt (fun x => (2 + Real.sin x) * x) (Real.cos x * x + (2 + Real.sin x) * 1) x :=
      ((Real.hasDerivAt_sin x).const_add 2).mul (hasDerivAt_id x)
    have := hd.le_of_lipschitzOn (Ioi_mem_nhds hx) hK
    rw [hs, hc, Real.norm_eq_abs] at this
    have h2 := le_abs_self (1 * x + (2 + 0) * 1)
    linarith
  · rintro ⟨K, hK⟩
    obtain ⟨x, hx, hKx, hs, hc⟩ := big K
    have h1 : HasDerivAt (fun y => Real.sin (Real.exp y)) (Real.cos x * x) (Real.log x) := by
      have := (Real.hasDerivAt_exp (Real.log x)).sin
      rwa [Real.exp_log hx] at this
    have hd := h1.sub (((h1.const_add 2).pow 2).div_const 2)
    have := hd.le_of_lipschitz hK
    simp only [Real.exp_log hx, hs, hc, Real.norm_eq_abs] at this
    norm_num at this
    have h2 := neg_le_abs (x - 2 * 2 * x / 2)
    have h3 := le_abs_self (x - 2 * 2 * x / 2)
    ring_nf at this h2 h3
    linarith
  · rintro ⟨K, hK⟩
    obtain ⟨x, hx, hKx, hs, hc⟩ := big K
    have h1 : HasDerivAt (fun y => Real.sin (Real.exp y)) (Real.cos x * x) (Real.log x) := by
      have := (Real.hasDerivAt_exp (Real.log x)).sin
      rwa [Real.exp_log hx] at this
    have := (h1.const_add 2).le_of_lipschitz hK
    rw [hc, Real.norm_eq_abs] at this
    have h2 := le_abs_self (1 * x)
    linarith
