import OMAStatements.S_mo_477841
import Mathlib
-- Credit: @pankajarm

open Filter Topology

theorem OMA.poch477841 (n : ℕ) :
    OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ) * 4 ^ n = ((2 * n).factorial : ℂ) := by
  induction n with
  | zero => simp [OMA.S_mo_477841.pochhammer]
  | succ n ih =>
    unfold OMA.S_mo_477841.pochhammer at *
    rw [Finset.prod_range_succ, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

theorem OMA.pochne477841 (n : ℕ) :
    OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ) ≠ 0 := by
  intro h
  have := OMA.poch477841 n
  rw [h, zero_mul] at this
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))) this.symm

theorem OMA.term477841 (w : ℂ) (n : ℕ) :
    (-w ^ 2 / 4) ^ n / (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)) =
      (-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ) := by
  have h1 := OMA.poch477841 n
  have h2 := OMA.pochne477841 n
  have h3 : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff h2 h3, ← h1, pow_mul, div_pow, neg_pow]
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

theorem OMA.cos477841 (w : ℂ) :
    OMA.S_mo_477841.hyp0F1 (1 / 2) (-w ^ 2 / 4) = Complex.cos w := by
  unfold OMA.S_mo_477841.hyp0F1
  simp_rw [OMA.term477841]
  exact (Complex.hasSum_cos w).tsum_eq

theorem OMA.rew477841 (w a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    OMA.S_mo_477841.pochhammer a n / (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ))
      * (-w ^ 2 / (4 * a)) ^ n =
      (∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹)) *
        ((-w ^ 2 / 4) ^ n / (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ))) := by
  have hp : ∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹) =
      OMA.S_mo_477841.pochhammer a n * a⁻¹ ^ n := by
    unfold OMA.S_mo_477841.pochhammer
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
  rw [hp, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff (OMA.pochne477841 n)
    (OMA.pochne477841 n)]
  rw [div_pow, div_pow, mul_pow, inv_pow]
  field_simp

theorem OMA.prodbound477841 (u : ℂ) (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (1 + (j : ℂ) * u)‖ ≤ (n.factorial : ℝ) := by
  rw [norm_prod, ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
  calc ‖1 + (j : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(j : ℂ) * u‖ := norm_add_le _ _
    _ ≤ (j : ℝ) + 1 := by
      rw [norm_one, norm_mul, Complex.norm_natCast]
      nlinarith [norm_nonneg u, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem OMA.normc477841 (w : ℂ) (n : ℕ) :
    ‖(-w ^ 2 / 4) ^ n / (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ))‖ =
      (‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ) := by
  rw [OMA.term477841, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_natCast, pow_mul]

theorem OMA.fact477841 (n : ℕ) : ((n.factorial : ℝ) * n.factorial) ≤ (2 * n).factorial := by
  have := Nat.factorial_mul_factorial_dvd_factorial_add n n
  rw [two_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) this

theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  refine ⟨OMA.cos477841 w, ?_⟩
  rw [← OMA.cos477841 w]
  unfold OMA.S_mo_477841.hyp1F1
  unfold OMA.S_mo_477841.hyp0F1
  have hev : ∀ᶠ a in cocompact ℂ, 1 < ‖a‖ := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)
  have hinv : Tendsto (fun a : ℂ => a⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => (‖w‖ ^ 2) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial _) (fun n => ?_) ?_
  · have hc : Continuous (fun u : ℂ => (∏ j ∈ Finset.range n, (1 + (j : ℂ) * u)) *
        ((-w ^ 2 / 4) ^ n / (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)))) := by
      fun_prop
    have ht := (hc.tendsto 0).comp hinv
    simp only [mul_zero, add_zero, Finset.prod_const_one, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hev] with a ha
    have ha0 : a ≠ 0 := by
      intro h; rw [h, norm_zero] at ha; linarith
    exact (OMA.rew477841 w a ha0 n).symm
  · filter_upwards [hev] with a ha n
    have ha0 : a ≠ 0 := by
      intro h; rw [h, norm_zero] at ha; linarith
    rw [OMA.rew477841 w a ha0 n, norm_mul, OMA.normc477841]
    have hu : ‖a⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ ha.le
    have hb := OMA.prodbound477841 a⁻¹ hu n
    have hf := OMA.fact477841 n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2pos : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
    have hw : (0 : ℝ) ≤ (‖w‖ ^ 2) ^ n := by positivity
    calc ‖∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹)‖ * ((‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ))
        ≤ (n.factorial : ℝ) * ((‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ)) := by
          gcongr
      _ ≤ (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
          rw [mul_div_assoc', div_le_div_iff₀ h2pos hpos]
          nlinarith [mul_le_mul_of_nonneg_left hf hw]
