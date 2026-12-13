import OMAStatements.S_mo_466297
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.x213w5_sol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r a b : ℝ) (g : E → E → ℝ) (_hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ x : E, ‖x‖ < r → ∀ v : E, a ^ 2 * ‖v‖ ^ 2 ≤ g x v ∧ g x v ≤ b ^ 2 * ‖v‖ ^ 2)
    (hgc : ∀ v : E, ContinuousOn (fun x => g x v) {x : E | ‖x‖ < r})
    (y z : E) (hy : ‖y‖ < r) (hz : ‖z‖ < r)
    (S : Set ℝ)
    (hS : S = {L : ℝ | ∃ (γ γ' : ℝ → E),
          γ 0 = y ∧ γ 1 = z ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < r) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧
          ContinuousOn γ' (Set.Icc 0 1) ∧
          ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Set.Icc 0 1) ∧
          L = ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t))}) :
    a * ‖y - z‖ ≤ sInf S ∧ sInf S ≤ b * ‖y - z‖ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  -- lower bound for every admissible length
  have hlow : ∀ L ∈ S, a * ‖y - z‖ ≤ L := by
    intro L hL
    rw [hS] at hL
    obtain ⟨γ, γ', h0, h1, hin, hd, hc', hcs, rfl⟩ := hL
    have hint : IntervalIntegrable γ' volume 0 1 :=
      (hc'.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hftc : ∫ t in (0:ℝ)..1, γ' t = γ 1 - γ 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hd t ht
      · exact hint
    rw [h0, h1] at hftc
    have hn : ‖y - z‖ ≤ ∫ t in (0:ℝ)..1, ‖γ' t‖ := by
      rw [norm_sub_rev, ← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    calc a * ‖y - z‖ ≤ a * ∫ t in (0:ℝ)..1, ‖γ' t‖ := mul_le_mul_of_nonneg_left hn ha.le
      _ = ∫ t in (0:ℝ)..1, a * ‖γ' t‖ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in (0:ℝ)..1, Real.sqrt (g (γ t) (γ' t)) := by
        apply intervalIntegral.integral_mono_on zero_le_one
        · exact (hint.norm).const_mul a
        · exact (hcs.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        · intro t ht
          have h2 := (hg (γ t) (hin t ht) (γ' t)).1
          refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
          rw [mul_pow]
          exact h2
  -- the straight segment
  set γ : ℝ → E := fun t => y + t • (z - y) with hγ
  have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < r := by
    intro t ht
    have := (convex_ball (0 : E) r).add_smul_sub_mem (by simpa using hy) (by simpa using hz) ht
    simpa using this
  have hgcont : ContinuousOn (fun t => Real.sqrt (g (γ t) (z - y))) (Set.Icc 0 1) := by
    apply Real.continuous_sqrt.comp_continuousOn
    refine (hgc (z - y)).comp (f := γ) ?_ ?_
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · intro t ht
      exact hseg_in t ht
  have hmem : (∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (z - y))) ∈ S := by
    rw [hS]
    refine ⟨γ, fun _ => z - y, by simp [hγ], by simp [hγ], hseg_in, ?_, continuousOn_const,
      hgcont, rfl⟩
    intro t _
    have := ((hasDerivAt_id t).smul_const (z - y)).const_add y
    exact this.congr_deriv (by simp)
  have hup : (∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (z - y))) ≤ b * ‖y - z‖ := by
    calc (∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (z - y)))
        ≤ ∫ t in (0 : ℝ)..1, b * ‖y - z‖ := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact (hgcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
          · exact intervalIntegrable_const
          · intro t ht
            have h2 := (hg (γ t) (hseg_in t ht) (z - y)).2
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            rw [mul_pow, norm_sub_rev]
            exact h2
      _ = b * ‖y - z‖ := by simp
  have hbdd : BddBelow S := ⟨a * ‖y - z‖, hlow⟩
  exact ⟨le_csInf ⟨_, hmem⟩ hlow, (csInf_le hbdd hmem).trans hup⟩

theorem OMA.solution : type_of% @OMA.S_mo_466297.main := by
  intro E _ _ _ r a b g hr ha hab hg hgc y z hy hz
  exact OMA.x213w5_sol r a b g hr ha hab hg hgc y z hy hz _ rfl
