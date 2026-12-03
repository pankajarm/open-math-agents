import OMAStatements.S_mo_336959
import Mathlib

namespace OMA.W277

noncomputable def S (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 2 n, OMA.S_mo_336959.phase k

theorem norm_phase (n : ℕ) : ‖OMA.S_mo_336959.phase n‖ = 1 := by
  unfold OMA.S_mo_336959.phase
  exact Complex.norm_exp_I_mul_ofReal _

theorem phase_diff (m n : ℕ) :
    ‖OMA.S_mo_336959.phase m - OMA.S_mo_336959.phase n‖
      ≤ Real.pi * |Real.log (Real.log m) - Real.log (Real.log n)| := by
  unfold OMA.S_mo_336959.phase
  set x := Real.pi * Real.log (Real.log m)
  set y := Real.pi * Real.log (Real.log n)
  have h : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))
      = Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs]
  simp only [x, y, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]

theorem loglog_bound (j : ℕ) (hj : 2 ≤ j) :
    |Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ))|
      ≤ 1 / ((j : ℝ) * Real.log j) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < j := by linarith
  have hl : 0 < Real.log j := Real.log_pos (by linarith)
  have hle : Real.log j ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_le_log hjpos (by push_cast; linarith)
  have hl1 : 0 < Real.log ((j + 1 : ℕ) : ℝ) := lt_of_lt_of_le hl hle
  have h0 : Real.log (Real.log j) ≤ Real.log (Real.log ((j + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hl hle
  rw [abs_of_nonneg (by linarith)]
  have h1 : Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log j)
      ≤ Real.log ((j + 1 : ℕ) : ℝ) / Real.log j - 1 := by
    rw [← Real.log_div hl1.ne' hl.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hl1 hl)
  have h2 : Real.log ((j + 1 : ℕ) : ℝ) - Real.log j ≤ 1 / j := by
    rw [← Real.log_div (by positivity) hjpos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have h3 : Real.log ((j + 1 : ℕ) : ℝ) / Real.log j - 1
      = (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) / Real.log j := by
    field_simp
  rw [h3] at h1
  refine h1.trans ?_
  refine (div_le_div_of_nonneg_right h2 hl.le).trans (le_of_eq ?_)
  rw [div_div]

noncomputable def w (j : ℕ) : ℝ :=
  ‖(j : ℂ) * (OMA.S_mo_336959.phase (j + 1) - OMA.S_mo_336959.phase j)‖

theorem w_le (j : ℕ) (hj : 2 ≤ j) : w j ≤ Real.pi / Real.log j := by
  have hjpos : (0 : ℝ) < j := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hl : 0 < Real.log j := Real.log_pos (by exact_mod_cast hj)
  unfold w
  rw [norm_mul, Complex.norm_natCast]
  calc (j : ℝ) * ‖OMA.S_mo_336959.phase (j + 1) - OMA.S_mo_336959.phase j‖
      ≤ j * (Real.pi * (1 / ((j : ℝ) * Real.log j))) := by
        apply mul_le_mul_of_nonneg_left _ hjpos.le
        refine (phase_diff (j + 1) j).trans ?_
        exact mul_le_mul_of_nonneg_left (loglog_bound j hj) Real.pi_pos.le
    _ = Real.pi / Real.log j := by
        field_simp

theorem w_tendsto : Filter.Tendsto w Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun j : ℕ => Real.log j) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Filter.Tendsto (fun j : ℕ => Real.pi / Real.log j) Filter.atTop (nhds 0) := by
    have := hlog.inv_tendsto_atTop.const_mul Real.pi
    rw [mul_zero] at this
    simpa [div_eq_mul_inv] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall (fun j => norm_nonneg _)
  · rw [Filter.eventually_atTop]
    exact ⟨2, fun j hj => w_le j hj⟩

theorem identity (n : ℕ) (hn : 1 ≤ n) :
    S n = (n : ℂ) * OMA.S_mo_336959.phase n - OMA.S_mo_336959.phase 1
      - ∑ j ∈ Finset.range n,
          (j : ℂ) * (OMA.S_mo_336959.phase (j + 1) - OMA.S_mo_336959.phase j) := by
  induction n, hn using Nat.le_induction with
  | base => simp [S]
  | succ n hn ih =>
    rw [S, Finset.sum_Icc_succ_top (by omega), ← S, ih, Finset.sum_range_succ]
    push_cast
    ring

theorem second : Filter.Tendsto
    (fun n : ℕ => S n / (n : ℂ) - OMA.S_mo_336959.phase n)
    Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc := w_tendsto.cesaro
  have hi : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hup : Filter.Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w i) Filter.atTop (nhds 0) := by
    simpa using hi.add hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.Eventually.of_forall (fun j => norm_nonneg _)
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have heq : S n / (n : ℂ) - OMA.S_mo_336959.phase n
        = (-OMA.S_mo_336959.phase 1 - ∑ j ∈ Finset.range n,
          (j : ℂ) * (OMA.S_mo_336959.phase (j + 1) - OMA.S_mo_336959.phase j)) / (n : ℂ) := by
      rw [identity n hn]
      field_simp
      ring
    have hS : ∀ S : ℝ, (n : ℝ)⁻¹ + (n : ℝ)⁻¹ * S = (n : ℝ)⁻¹ * (1 + S) := fun S => by ring
    rw [heq, norm_div, Complex.norm_natCast, div_eq_inv_mul, hS]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnpos.le)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_phase]
    gcongr
    exact norm_sum_le _ _

theorem aux : (¬ ∃ z : ℂ, Filter.Tendsto S Filter.atTop (nhds z)) ∧
    Filter.Tendsto (fun n : ℕ => S n / (n : ℂ) - OMA.S_mo_336959.phase n)
      Filter.atTop (nhds 0) := by
  refine ⟨fun ⟨z, hz⟩ => ?_, second⟩
  have h1 : Filter.Tendsto (fun n : ℕ => S n * ((n : ℂ))⁻¹)
      Filter.atTop (nhds 0) := by
    have := hz.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
    simpa using this
  have h2 : Filter.Tendsto (fun n : ℕ => OMA.S_mo_336959.phase n) Filter.atTop (nhds 0) := by
    have := h1.sub second
    simpa [div_eq_mul_inv] using this
  have h3 := h2.norm
  simp only [norm_phase, norm_zero] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

end OMA.W277

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := OMA.W277.aux

