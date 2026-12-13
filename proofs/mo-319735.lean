import OMAStatements.S_mo_319735
import Mathlib
-- Credit: @pankajarm

open Real Filter Topology

noncomputable def x207u (t x y : ℝ) : ℝ := if 0 < t then exp (-2 * t) * (sin x * sin y) else 0

theorem x207_hd_exp (c t : ℝ) :
    HasDerivAt (fun s => exp (-2 * s) * c) (-2 * exp (-2 * t) * c) t := by
  have h := (((hasDerivAt_id t).const_mul (-2)).exp).mul_const c
  refine h.congr_deriv ?_
  simp only [id]; ring

theorem x207_L1 (a b : ℝ) : deriv (fun s => a * (sin s * b)) = fun s => a * (cos s * b) := by
  funext s; exact (((hasDerivAt_sin s).mul_const b).const_mul a).deriv

theorem x207_L2 (a b r : ℝ) : deriv (fun s => a * (cos s * b)) r = a * (-sin r * b) :=
  (((hasDerivAt_cos r).mul_const b).const_mul a).deriv

theorem x207_dt_pos (t x y : ℝ) (ht : 0 < t) :
    deriv (fun s => x207u s x y) t = -2 * exp (-2 * t) * (sin x * sin y) := by
  have e : (fun s => x207u s x y) =ᶠ[𝓝 t] fun s => exp (-2 * s) * (sin x * sin y) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [x207u, hs]
  rw [e.deriv_eq]
  exact (x207_hd_exp _ t).deriv

theorem x207_dt_neg (t x y : ℝ) (ht : t < 0) : deriv (fun s => x207u s x y) t = 0 := by
  have e : (fun s => x207u s x y) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [x207u, not_lt.mpr hs.le]
  rw [e.deriv_eq]
  simp

theorem x207_dt_zero (x y : ℝ) : deriv (fun s => x207u s x y) 0 = 0 := by
  by_cases hc : sin x * sin y = 0
  · have e : (fun s => x207u s x y) = fun _ => (0 : ℝ) := by
      funext s; simp [x207u, hc]
    rw [e]; simp
  · apply deriv_zero_of_not_differentiableAt
    intro hd
    have h1 : Tendsto (fun s => x207u s x y) (𝓝[>] 0) (𝓝 (x207u 0 x y)) :=
      hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : x207u 0 x y = 0 := by simp [x207u]
    rw [h0] at h1
    have h2 : Tendsto (fun s => exp (-2 * s) * (sin x * sin y)) (𝓝[>] 0)
        (𝓝 (exp (-2 * 0) * (sin x * sin y))) :=
      ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
    have e : (fun s => x207u s x y) =ᶠ[𝓝[>] 0] fun s => exp (-2 * s) * (sin x * sin y) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [x207u, Set.mem_Ioi.mp hs]
    have h3 := tendsto_nhds_unique (h1.congr' e) h2
    apply hc
    simpa using h3.symm

theorem x207_sx_pos (t y : ℝ) (ht : 0 < t) :
    (fun s => x207u t s y) = fun s => exp (-2 * t) * (sin s * sin y) := by
  funext s; simp [x207u, ht]

theorem x207_sy_pos (t x : ℝ) (ht : 0 < t) :
    (fun s => x207u t x s) = fun s => exp (-2 * t) * (sin s * sin x) := by
  funext s; simp [x207u, ht, mul_comm]

theorem x207_s_nonpos (t x y : ℝ) (ht : t ≤ 0) :
    (fun s => x207u t s y) = (fun _ => (0 : ℝ)) ∧ (fun s => x207u t x s) = (fun _ => (0 : ℝ)) := by
  constructor <;> (funext s; simp [x207u, not_lt.mpr ht])

theorem x207_lap_pos (t x y : ℝ) (ht : 0 < t) :
    deriv (fun r => deriv (fun s => x207u t s y) r) x +
      deriv (fun r => deriv (fun s => x207u t x s) r) y =
      -2 * exp (-2 * t) * (sin x * sin y) := by
  rw [x207_sx_pos t y ht, x207_sy_pos t x ht, x207_L1, x207_L1, x207_L2, x207_L2]
  ring

theorem x207_lap_nonpos (t x y : ℝ) (ht : t ≤ 0) :
    deriv (fun r => deriv (fun s => x207u t s y) r) x +
      deriv (fun r => deriv (fun s => x207u t x s) r) y = 0 := by
  obtain ⟨h1, h2⟩ := x207_s_nonpos t x y ht
  rw [h1, h2]; simp

theorem x207_pde (t x y : ℝ) :
    deriv (fun s => x207u s x y) t -
      (deriv (fun r => deriv (fun s => x207u t s y) r) x +
       deriv (fun r => deriv (fun s => x207u t x s) r) y) = 0 := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [x207_dt_neg t x y h, x207_lap_nonpos t x y h.le]; simp
  · subst h; rw [x207_dt_zero x y, x207_lap_nonpos 0 x y le_rfl]; simp
  · rw [x207_dt_pos t x y h, x207_lap_pos t x y h]; simp

theorem x207_bc (t x y : ℝ) (h : x = 0 ∨ x = π ∨ y = 0 ∨ y = π) : x207u t x y = 0 := by
  unfold x207u
  split_ifs
  · rcases h with h | h | h | h <;> subst h <;> simp
  · rfl

theorem x207_inner (t : ℝ) (ht : 0 < t) :
    ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, |deriv (fun s => x207u s x y) t| ^ (2 : ℝ) =
      4 * exp (-2 * t) ^ 2 * (π / 2) * (π / 2) := by
  have hp : ∀ x y, |deriv (fun s => x207u s x y) t| ^ (2 : ℝ) =
      4 * exp (-2 * t) ^ 2 * sin x ^ 2 * sin y ^ 2 := by
    intro x y; rw [x207_dt_pos _ _ _ ht, Real.rpow_two, sq_abs]; ring
  simp only [hp, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_sin_sq]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319735.main) := by
  intro h
  obtain ⟨C, _, hu⟩ := h 1 one_pos 2 (by norm_num)
  have key := hu x207u x207_pde x207_bc
  have hR : (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, |x207u 0 x y| ^ (2 : ℝ)) = 0 := by
    have : ∀ x y, |x207u 0 x y| ^ (2 : ℝ) = 0 := by
      intro x y; simp [x207u]
    simp only [this]; simp
  rw [hR, Real.zero_rpow (by norm_num), mul_zero] at key
  have hT : (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
      |deriv (fun s => x207u s x y) t| ^ (2 : ℝ)) =
      ∫ t in (0 : ℝ)..1, 4 * exp (-2 * t) ^ 2 * (π / 2) * (π / 2) := by
    apply intervalIntegral.integral_congr_ae
    refine MeasureTheory.ae_of_all _ (fun t ht => ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact x207_inner t ht.1
  have hpos : 0 < ∫ t in (0 : ℝ)..1, 4 * exp (-2 * t) ^ 2 * (π / 2) * (π / 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro t _; have := pi_pos; positivity
    · norm_num
  have h1 : 0 < (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
      |deriv (fun s => x207u s x y) t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [hT]; exact Real.rpow_pos_of_pos hpos _
  have h2 : 0 ≤ (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
      |deriv (fun r => deriv (fun s => x207u t s y) r) x +
        deriv (fun r => deriv (fun s => x207u t x s) r) y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    apply Real.rpow_nonneg
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    apply intervalIntegral.integral_nonneg pi_pos.le
    intro x _
    apply intervalIntegral.integral_nonneg pi_pos.le
    intro y _
    exact Real.rpow_nonneg (abs_nonneg _) _
  linarith
