import OMAStatements.S_mo_409380
import Mathlib

namespace W280

noncomputable def F (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (2 ^ n)

lemma two_pow_ge (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

lemma summ_pow {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : Summable (fun n : ℕ => s ^ (2 ^ n)) :=
  Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _)
    (fun n => pow_le_pow_of_le_one h0 h1.le (by have := two_pow_ge n; omega))
    (summable_geometric_of_lt_one h0 h1)

lemma summ_z {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n : ℕ => z ^ (2 ^ n)) :=
  Summable.of_norm (by simpa [norm_pow] using summ_pow (norm_nonneg z) hz)

lemma F_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set r := (1 + ‖z‖) / 2 with hr
  have hr1 : r < 1 := by linarith
  have hzr : ‖z‖ < r := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hD : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    show DifferentiableOn ℂ (fun w => ∑' n : ℕ, (fun n w => w ^ (2 ^ n)) n w) _
    refine Complex.differentiableOn_tsum_of_summable_norm (summ_pow hr0 hr1)
      (fun n => (differentiable_pow (2 ^ n)).differentiableOn) Metric.isOpen_ball ?_
    intro n w hw
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le _
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt

lemma tail_le {s : ℝ} (h0 : 0 ≤ s) {k : ℕ} (hsk : s ^ (2 ^ k) ≤ 1 / 2) :
    Summable (fun i : ℕ => s ^ (2 ^ (i + k))) ∧ ∑' i : ℕ, s ^ (2 ^ (i + k)) ≤ 1 := by
  have hb : ∀ i : ℕ, s ^ (2 ^ (i + k)) ≤ (1 / 2 : ℝ) ^ i * (1 / 2) := by
    intro i
    have e : s ^ (2 ^ (i + k)) = (s ^ (2 ^ k)) ^ (2 ^ i) := by
      rw [← pow_mul, pow_add, mul_comm]
    rw [e, ← pow_succ]
    calc (s ^ (2 ^ k)) ^ (2 ^ i) ≤ (1 / 2 : ℝ) ^ (2 ^ i) :=
          pow_le_pow_left₀ (pow_nonneg h0 _) hsk _
      _ ≤ (1 / 2 : ℝ) ^ (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (two_pow_ge i)
  have hg : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2)) := summable_geometric_two.mul_right _
  have hs : Summable (fun i : ℕ => s ^ (2 ^ (i + k))) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg h0 _) hb hg
  refine ⟨hs, ?_⟩
  calc ∑' i : ℕ, s ^ (2 ^ (i + k)) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (1 / 2) :=
        Summable.tsum_le_tsum hb hs hg
    _ = 1 := by rw [tsum_mul_right, tsum_geometric_two]; norm_num

lemma key_bound {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (h34 : 3 / 4 ≤ s) :
    ∑' n : ℕ, s ^ (2 ^ n) ≤ 4 * Real.log (1 / (1 - s)) := by
  set a := 1 - s with ha
  have ha0 : 0 < a := by linarith
  have ha4 : a ≤ 1 / 4 := by linarith
  have hex : ∃ k : ℕ, 1 ≤ 2 ^ k * a := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / a) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ ha0] at hk
    linarith
  classical
  set k := Nat.find hex with hkdef
  have hk : 1 ≤ 2 ^ k * a := Nat.find_spec hex
  have hk2 : (2 : ℝ) ^ k * a ≤ 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]; simp; linarith
    · have := Nat.find_min hex (Nat.sub_lt h one_pos)
      rw [← hkdef] at this
      have e : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      have : (2 : ℝ) ^ (k - 1) * a < 1 := lt_of_not_ge this
      nlinarith
  have hs := summ_pow h0 h1
  rw [← hs.sum_add_tsum_nat_add k]
  have hA : ∑ i ∈ Finset.range k, s ^ (2 ^ i) ≤ k := by
    calc _ ≤ ∑ i ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => pow_le_one₀ h0 h1.le)
      _ = k := by simp
  have hsk : s ^ (2 ^ k) ≤ 1 / 2 := by
    have e1 : s ≤ Real.exp (-a) := by have := Real.add_one_le_exp (-a); linarith
    calc s ^ (2 ^ k) ≤ Real.exp (-a) ^ (2 ^ k) := pow_le_pow_left₀ h0 e1 _
      _ = Real.exp (-(2 ^ k * a)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have := Real.exp_one_gt_d9
        rw [inv_eq_one_div]
        apply div_le_div_of_nonneg_left <;> linarith
  have hB := (tail_le h0 hsk).2
  have hL1 : 1 ≤ Real.log (1 / a) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    rw [le_div_iff₀ ha0]
    nlinarith
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (1 / a) := by
    have h2 : (2 : ℝ) ^ k ≤ 2 * (1 / a) := by
      rw [mul_one_div, le_div_iff₀ ha0]; exact hk2
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at this
    exact this
  have hl2 := Real.log_two_gt_d9
  have hkL : (k : ℝ) ≤ 1 + 2 * Real.log (1 / a) := by
    by_contra hc
    have hc' : 1 + 2 * Real.log (1 / a) < k := lt_of_not_ge hc
    nlinarith
  have e2 : ∑' i : ℕ, s ^ (2 ^ (i + k)) = ∑' i : ℕ, s ^ (2 ^ (i + k)) := rfl
  linarith


noncomputable def u (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ((r ^ (2 ^ n) : ℝ) : ℂ) * Complex.exp (((2 ^ n : ℕ) : ℂ) * θ * Complex.I)

lemma exp_int_integral (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp ((k : ℂ) * θ * Complex.I) =
        Complex.exp ((k : ℂ) * Complex.I * θ) := fun θ => by ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
    rw [h1]; simp

lemma u_cont (r : ℝ) (n : ℕ) : Continuous (u r n) := by
  unfold u; fun_prop

lemma u_mul_conj (r : ℝ) (n m : ℕ) (θ : ℝ) :
    u r n θ * (starRingEnd ℂ) (u r m θ) =
      ((r ^ (2 ^ n) * r ^ (2 ^ m) : ℝ) : ℂ) *
        Complex.exp ((((2 ^ n : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) : ℤ) * θ * Complex.I) := by
  unfold u
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  have : (starRingEnd ℂ) (((2 ^ m : ℕ) : ℂ) * θ * Complex.I) =
      -(((2 ^ m : ℕ) : ℂ) * θ * Complex.I) := by
    rw [map_mul, map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [this]
  have e2 : Complex.exp (((2 ^ n : ℕ) : ℂ) * θ * Complex.I) *
      Complex.exp (-(((2 ^ m : ℕ) : ℂ) * θ * Complex.I)) =
      Complex.exp ((((2 ^ n : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) : ℤ) * θ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e2]; push_cast; ring

lemma term_cont (r : ℝ) (n m : ℕ) : Continuous (fun θ : ℝ =>
    ((r ^ (2 ^ n) * r ^ (2 ^ m) : ℝ) : ℂ) *
      Complex.exp ((((2 ^ n : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) : ℤ) * θ * Complex.I)) := by
  fun_prop

lemma inner_int (r : ℝ) (N n : ℕ) (hn : n < N) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ m ∈ Finset.range N,
        ((r ^ (2 ^ n) * r ^ (2 ^ m) : ℝ) : ℂ) *
          Complex.exp ((((2 ^ n : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) : ℤ) * θ * Complex.I) =
      (((r ^ (2 ^ n)) ^ 2 * (2 * Real.pi) : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_finsetSum (fun m _ => (term_cont r n m).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, exp_int_integral]
  have hne : ∀ m : ℕ, ((((2 ^ n : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ)) = 0 ↔ n = m) := by
    intro m
    rw [sub_eq_zero, Nat.cast_inj]
    exact (Nat.pow_right_injective (le_refl 2)).eq_iff
  simp_rw [hne, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range, if_pos hn]
  push_cast; ring

lemma integral_S (r : ℝ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖∑ n ∈ Finset.range N, u r n θ‖ ^ 2 =
      2 * Real.pi * ∑ n ∈ Finset.range N, (r ^ (2 ^ n)) ^ 2 := by
  have h1 : ∀ θ : ℝ, ((‖∑ n ∈ Finset.range N, u r n θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((r ^ (2 ^ n) * r ^ (2 ^ m) : ℝ) : ℂ) *
          Complex.exp ((((2 ^ n : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) : ℤ) * θ * Complex.I) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    simp_rw [u_mul_conj]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum (fun n _ => (continuous_finsetSum _
    (fun m _ => term_cont r n m)).intervalIntegrable _ _)]
  rw [Finset.sum_congr rfl (fun n hn => inner_int r N n (Finset.mem_range.mp hn))]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

open OMA.S_mo_409380 in
lemma slice_eq (r θ : ℝ) : radialSlice F (1 - r) θ = F ((r : ℂ) * Complex.exp (θ * Complex.I)) := by
  unfold radialSlice; congr 2; push_cast; ring

lemma z_pow (r θ : ℝ) (n : ℕ) : ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 ^ n) = u r n θ := by
  unfold u
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast; ring_nf

lemma norm_z {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr0]

lemma slice_decomp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : r ^ (2 ^ N) ≤ 1 / 2)
    (θ : ℝ) : ‖OMA.S_mo_409380.radialSlice F (1 - r) θ - ∑ n ∈ Finset.range N, u r n θ‖ ≤ 1 := by
  rw [slice_eq]
  set z := (r : ℂ) * Complex.exp (θ * Complex.I) with hz
  have hzn : ‖z‖ = r := norm_z hr0 θ
  have hs := summ_z (z := z) (by rw [hzn]; exact hr1)
  unfold F
  rw [← hs.sum_add_tsum_nat_add N]
  have hzp : ∀ n : ℕ, z ^ (2 ^ n) = u r n θ := fun n => z_pow r θ n
  rw [Finset.sum_congr rfl (fun n _ => hzp n), add_sub_cancel_left]
  obtain ⟨ht1, ht2⟩ := tail_le hr0 hN
  have hn : Summable (fun i : ℕ => ‖z ^ (2 ^ (i + N))‖) := by
    simpa [norm_pow, hzn] using ht1
  calc ‖∑' i : ℕ, z ^ (2 ^ (i + N))‖ ≤ ∑' i : ℕ, ‖z ^ (2 ^ (i + N))‖ := norm_tsum_le_tsum_norm hn
    _ = ∑' i : ℕ, r ^ (2 ^ (i + N)) := by simp [norm_pow, hzn]
    _ ≤ 1 := ht2

lemma slice_cont {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ => OMA.S_mo_409380.radialSlice F (1 - r) θ) := by
  simp_rw [slice_eq]
  refine F_diff.continuousOn.comp_continuous (by fun_prop) (fun θ => ?_)
  rw [mem_ball_zero_iff, norm_z hr0]; exact hr1

lemma lower {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ} (hN : r ^ (2 ^ N) = 1 / 2) :
    Real.pi * N / 2 - 2 * Real.pi ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖OMA.S_mo_409380.radialSlice F (1 - r) θ‖ ^ 2 := by
  have hpt : ∀ θ : ℝ, ‖∑ n ∈ Finset.range N, u r n θ‖ ^ 2 / 2 - 1 ≤
      ‖OMA.S_mo_409380.radialSlice F (1 - r) θ‖ ^ 2 := by
    intro θ
    have h1 := slice_decomp hr0 hr1 hN.le θ
    have h2 := norm_sub_norm_le (∑ n ∈ Finset.range N, u r n θ)
      (OMA.S_mo_409380.radialSlice F (1 - r) θ)
    rw [norm_sub_rev] at h2
    have h3 := norm_nonneg (OMA.S_mo_409380.radialSlice F (1 - r) θ)
    have h4 := norm_nonneg (∑ n ∈ Finset.range N, u r n θ)
    have ha : ‖∑ n ∈ Finset.range N, u r n θ‖ ≤
        ‖OMA.S_mo_409380.radialSlice F (1 - r) θ‖ + 1 := by linarith
    nlinarith [mul_self_le_mul_self h4 ha,
      sq_nonneg (‖OMA.S_mo_409380.radialSlice F (1 - r) θ‖ - 1)]
  have hc1 : Continuous (fun θ => ‖∑ n ∈ Finset.range N, u r n θ‖ ^ 2 / 2 - 1) := by
    have := continuous_finsetSum (Finset.range N) (fun n _ => u_cont r n)
    fun_prop
  have hc2 : Continuous (fun θ => ‖OMA.S_mo_409380.radialSlice F (1 - r) θ‖ ^ 2) := by
    have := slice_cont hr0 hr1
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi) (by positivity)
    (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _) (fun θ _ => hpt θ)
  refine le_trans ?_ hmono
  have hc3 : Continuous (fun θ => ‖∑ n ∈ Finset.range N, u r n θ‖ ^ 2 / 2) := by
    have := continuous_finsetSum (Finset.range N) (fun n _ => u_cont r n)
    fun_prop
  rw [intervalIntegral.integral_sub (hc3.intervalIntegrable _ _)
      ((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).intervalIntegrable _ _),
    intervalIntegral.integral_div, integral_S, intervalIntegral.integral_const]
  have hsum : (N : ℝ) / 2 ≤ ∑ n ∈ Finset.range N, (r ^ (2 ^ n)) ^ 2 := by
    calc (N : ℝ) / 2 = ∑ n ∈ Finset.range N, (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun n hn => by
          rw [← pow_mul, ← hN]
          apply pow_le_pow_of_le_one hr0 hr1.le
          have := Finset.mem_range.mp hn
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) this)
  have hpi := Real.pi_pos
  simp only [smul_eq_mul, sub_zero, mul_one]
  nlinarith

end W280

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409380.main) := by
  intro h
  have hgrowth : ∃ C > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z ∈ Metric.ball (0 : ℂ) 1, r₀ ≤ ‖z‖ →
        ‖W280.F z‖ ≤ C * Real.log (1 / (1 - ‖z‖)) := by
    refine ⟨4, by norm_num, 3 / 4, ⟨by norm_num, by norm_num⟩, fun z hz hz0 => ?_⟩
    rw [mem_ball_zero_iff] at hz
    have hs := W280.summ_pow (norm_nonneg z) hz
    have hn : Summable (fun n : ℕ => ‖z ^ (2 ^ n)‖) := by simpa [norm_pow] using hs
    calc ‖W280.F z‖ ≤ ∑' n : ℕ, ‖z ^ (2 ^ n)‖ := norm_tsum_le_tsum_norm hn
      _ = ∑' n : ℕ, ‖z‖ ^ (2 ^ n) := by simp [norm_pow]
      _ ≤ _ := W280.key_bound (norm_nonneg z) hz hz0
  obtain ⟨η, ⟨hη0, hη1⟩, hη⟩ := h W280.F W280.F_diff hgrowth 1 one_pos
  set M := ∫ θ in (0 : ℝ)..2 * Real.pi,
    ‖OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2 with hM
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hη0 (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((2 + 2 * M + 2 * Real.pi) * 2 / Real.pi)
  set N := N1 + N2 with hN
  have hpi := Real.pi_pos
  set r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 2 ^ N) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hrN : r ^ (2 ^ N) = 1 / 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hrη : 1 - r < η := by
    have e : r = Real.exp (-(Real.log 2 / 2 ^ N)) := by
      rw [hr, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; congr 1; ring
    have h1 := Real.add_one_le_exp (-(Real.log 2 / 2 ^ N))
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log 2 / 2 ^ N ≤ 1 / 2 ^ N :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h4 : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ N1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [one_div_pow] at h4
    linarith
  have hb := hη (1 - r) ⟨by linarith, hrη⟩ (1 - (1 - η / 2)) ⟨by linarith, by linarith⟩
  have hlow := W280.lower hr0.le hr1 hrN
  have hc1 := W280.slice_cont hr0.le hr1
  have hc2 := W280.slice_cont (r := 1 - η / 2) (by linarith) (by linarith)
  have hup : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖OMA.S_mo_409380.radialSlice W280.F (1 - r) θ‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (2 * ‖OMA.S_mo_409380.radialSlice W280.F (1 - r) θ -
          OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2 +
         2 * ‖OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact (by fun_prop : Continuous fun θ =>
        ‖OMA.S_mo_409380.radialSlice W280.F (1 - r) θ‖ ^ 2).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ =>
        (2 * ‖OMA.S_mo_409380.radialSlice W280.F (1 - r) θ -
          OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2 +
         2 * ‖OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2)).intervalIntegrable _ _
    · intro θ _
      have := norm_sub_le (OMA.S_mo_409380.radialSlice W280.F (1 - r) θ -
          OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ)
        (-OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      nlinarith [mul_self_le_mul_self (norm_nonneg _) this,
        sq_nonneg (‖OMA.S_mo_409380.radialSlice W280.F (1 - r) θ -
          OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ -
          ‖OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖),
        norm_nonneg (OMA.S_mo_409380.radialSlice W280.F (1 - r) θ),
        norm_nonneg (OMA.S_mo_409380.radialSlice W280.F (1 - r) θ -
          OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ),
        norm_nonneg (OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ)]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ =>
        2 * ‖OMA.S_mo_409380.radialSlice W280.F (1 - r) θ -
          OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ =>
        2 * ‖OMA.S_mo_409380.radialSlice W280.F (1 - (1 - η / 2)) θ‖ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hM] at hup
  have hNN : (N2 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(N1.cast_nonneg : (0 : ℝ) ≤ N1)]
  have h5 : (2 + 2 * M + 2 * Real.pi) * 2 < Real.pi * N := by
    rw [div_lt_iff₀ hpi] at hN2; nlinarith
  nlinarith
