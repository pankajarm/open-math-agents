import OMAStatements.S_mo_277168
import Mathlib

namespace OMA_H_S

open Filter

lemma noMax (φ g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hφ : ContDiff ℝ 2 φ) (hg : ∀ x ∈ Set.Icc a b, 0 < g x)
    (ha : φ a = 0) (hb : φ b = 0) (h : ∀ x ∈ Set.Icc a b, Real.exp (φ x) = 1 + deriv (deriv φ) x / g x) :
    ∀ x ∈ Set.Icc a b, φ x = 0 := by
  have hc : Continuous φ := hφ.continuous
  have key : ∀ x0 ∈ Set.Ioo a b, IsLocalMax φ x0 → IsLocalMin φ x0 → deriv (deriv φ) x0 = 0 := by
    intro x0 _ h1 h2
    have he : φ =ᶠ[nhds x0] fun _ => φ x0 := by
      filter_upwards [h1, h2] with y u v
      exact le_antisymm u v
    have := he.deriv.deriv_eq
    simpa using this
  intro x hx
  apply le_antisymm
  · obtain ⟨x0, hx0, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab) hc.continuousOn
    refine le_trans (hm hx) ?_
    by_contra hp
    push Not at hp
    have hi : x0 ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hx0.1 ?_, lt_of_le_of_ne hx0.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hl : IsLocalMax φ x0 := hm.isLocalMax (Icc_mem_nhds hi.1 hi.2)
    have h1 := h x0 hx0
    have h2 : 1 < Real.exp (φ x0) := Real.one_lt_exp_iff.2 hp
    have h3 : 0 < deriv (deriv φ) x0 := by
      have : 0 < deriv (deriv φ) x0 / g x0 := by linarith
      exact (div_pos_iff_of_pos_right (hg x0 hx0)).1 this
    have h4 := isLocalMin_of_deriv_deriv_pos h3 hl.deriv_eq_zero hc.continuousAt
    have := key x0 hi hl h4
    linarith
  · obtain ⟨x0, hx0, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hc.continuousOn
    refine le_trans ?_ (hm hx)
    by_contra hp
    push Not at hp
    have hi : x0 ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hx0.1 ?_, lt_of_le_of_ne hx0.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hl : IsLocalMin φ x0 := hm.isLocalMin (Icc_mem_nhds hi.1 hi.2)
    have h1 := h x0 hx0
    have h2 : Real.exp (φ x0) < 1 := Real.exp_lt_one_iff.2 hp
    have h3 : deriv (deriv φ) x0 < 0 := by
      have : deriv (deriv φ) x0 / g x0 < 0 := by linarith
      have := (div_lt_iff₀ (hg x0 hx0)).1 this
      simpa using this
    have h4 : IsLocalMax φ x0 := by
      have hn : IsLocalMin (-φ) x0 := by
        have e : deriv (-φ) = -deriv φ := by
          funext y; exact deriv.neg
        apply isLocalMin_of_deriv_deriv_pos
        · rw [e, deriv.neg]; linarith
        · rw [e]; simp [hl.deriv_eq_zero]
        · exact hc.neg.continuousAt
      have := hn.neg
      simpa using this
    have := key x0 hi h4 hl
    linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_277168.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ω1 ω2 c1 c2 d
    refine ⟨?_, ?_⟩
    · intro h1 h2 e1 e2
      subst e1 e2
      rcases lt_trichotomy μ 0 with h | h | h
      · have a := mul_neg_of_neg_of_pos h h1
        have b := mul_neg_of_neg_of_pos h h2
        refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> linarith [x.1, x.2]
      · subst h
        simp
      · have a := mul_pos h h1
        have b := mul_pos h h2
        refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> linarith [x.1, x.2]
    · intro hd
      have : (0:ℤ) < (d:ℤ) - 1 := by omega
      positivity
  · intro f I M s hI hf
    have key : ∀ t, f t = Real.exp (-t) * (f 0 + ∫ r in (0 : ℝ)..t, Real.exp r * I r) := by
      intro t
      have hcont : Continuous fun r => Real.exp r * I r := Real.continuous_exp.mul hI
      have hd : ∀ r, HasDerivAt (fun r => Real.exp r * f r) (Real.exp r * I r) r := by
        intro r
        exact ((Real.hasDerivAt_exp r).mul (hf r)).congr_deriv (by ring)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun r _ => hd r)
        (hcont.intervalIntegrable _ _)
      rw [this, Real.exp_zero, one_mul, add_sub_cancel, ← mul_assoc, ← Real.exp_add]
      simp
    refine ⟨key s, ?_, ?_⟩
    · intro h0
      have k2 : ∀ t, f t = Real.exp (-t) * f 0 := by
        intro t
        rw [key t]
        simp [h0]
      refine ⟨k2 s, ?_⟩
      have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (f 0)
      rw [zero_mul] at this
      exact this.congr (fun t => (k2 t).symm)
    · intro hs hM hb
      have hcont : Continuous fun r => Real.exp r * I r := Real.continuous_exp.mul hI
      have hint : |∫ r in (0 : ℝ)..s, Real.exp r * I r| ≤ (Real.exp s - 1) * M := by
        have h1 : ‖∫ r in (0 : ℝ)..s, Real.exp r * I r‖ ≤ ∫ r in (0 : ℝ)..s, Real.exp r * M := by
          apply intervalIntegral.norm_integral_le_of_norm_le hs
          · refine MeasureTheory.ae_of_all _ (fun r hr => ?_)
            rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
            exact mul_le_mul_of_nonneg_left (hb r ⟨hr.1.le, hr.2⟩) (Real.exp_pos _).le
          · exact (Real.continuous_exp.mul continuous_const).intervalIntegrable _ _
        rw [intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero] at h1
        simpa using h1
      have h2 : |f s| ≤ Real.exp (-s) * |f 0| + (1 - Real.exp (-s)) * M := by
        rw [key s, abs_mul, Real.abs_exp]
        have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp (-s) * |f 0 + ∫ r in (0 : ℝ)..s, Real.exp r * I r|
            ≤ Real.exp (-s) * (|f 0| + (Real.exp s - 1) * M) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact le_trans (abs_add_le _ _) (by linarith)
          _ = Real.exp (-s) * |f 0| + (Real.exp (-s) * Real.exp s - Real.exp (-s)) * M := by ring
          _ = _ := by rw [h3]
      refine ⟨h2, le_trans h2 ?_⟩
      have e1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e0 := (Real.exp_pos (-s)).le
      have m1 := mul_le_mul_of_nonneg_left (le_max_left |f 0| M) e0
      have m2 := mul_le_mul_of_nonneg_left (le_max_right |f 0| M) (sub_nonneg.2 e1)
      nlinarith
  · intro n a b c lam ha hb hc hl
    unfold OMA.S_mo_277168.volLog
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_self ha.ne', Real.log_one]
    · rw [← Real.log_inv, inv_div]
    · rw [Real.log_div ha.ne' hc.ne', Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' hc.ne']; ring
    · rw [mul_div_assoc, Real.log_mul (pow_ne_zero _ hl.ne') (div_ne_zero ha.ne' hb.ne'), Real.log_pow]
  · intro n a h φ ha hah e
    have p1 : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
    have p2 : 0 < ∏ i, (a i + h i) := Finset.prod_pos fun i _ => hah i
    subst e
    constructor
    · intro hh
      apply Real.log_nonpos (div_pos p2 p1).le
      rw [div_le_one p1]
      exact Finset.prod_le_prod (fun i _ => (hah i).le) (fun i _ => by linarith [hh i])
    · intro hh
      apply Real.log_nonneg
      rw [one_le_div p1]
      exact Finset.prod_le_prod (fun i _ => (ha i).le) (fun i _ => by linarith [hh i])
  · exact OMA_H_S.noMax
