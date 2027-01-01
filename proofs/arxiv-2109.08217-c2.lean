import OMAStatements.S_arxiv_2109_08217_c2
import Mathlib

namespace W24g
open OMA.S_arxiv_2109_08217_c2 Filter Topology

/-- `F 0 = 0`, `F 1 = 1`, `F (k + 2) = r F (k + 1) - F k`. -/
def F (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => r * F r (k + 1) - F r k

lemma F_mono (r : ℕ) (hr : 2 ≤ r) : ∀ k, 0 ≤ F r k ∧ F r k ≤ F r (k + 1) := by
  intro k
  induction k with
  | zero => simp [F]
  | succ k ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    show F r (k + 1) ≤ r * F r (k + 1) - F r k
    have : (2 : ℤ) ≤ r := by exact_mod_cast hr
    nlinarith [ih.1, ih.2]

lemma F_pos (r : ℕ) (hr : 2 ≤ r) (k : ℕ) : 0 < F r (k + 1) := by
  induction k with
  | zero => simp [F]
  | succ k ih => exact ih.trans_le (F_mono r hr (k + 1)).2

lemma dvec_eq (r : ℕ) (hr : 2 ≤ r) : ∀ n, dvec r (n + 3) = (F r (n + 1), F r n) ∧ dvec r (n + 4) = (F r (n + 2), F r (n + 1)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [dvec, F]
    · simp [dvec, F]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := F_mono r hr (n + 2)
    have h2 := F_mono r hr (n + 1)
    have hr0 : (0 : ℤ) ≤ r := by positivity
    show dvec r (n + 3 + 2) = _
    rw [dvec, show n + 3 + 1 = n + 4 from rfl, ih.2, ih.1]
    simp only [Prod.mk.injEq]
    constructor
    · rw [max_eq_left (mul_nonneg hr0 h1.1)]; rfl
    · rw [max_eq_left (mul_nonneg hr0 h2.1)]; rfl

section real
variable (r : ℕ)

noncomputable def mu : ℝ := (r - Real.sqrt ((r : ℝ) ^ 2 - 4)) / 2

variable {r}

lemma sq_pos' (hr : 3 ≤ r) : 0 < (r : ℝ) ^ 2 - 4 := by
  have : (3 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

lemma lam_mu (hr : 3 ≤ r) : lam r * mu r = 1 := by
  unfold lam mu
  have := Real.sq_sqrt (sq_pos' hr).le
  nlinarith

lemma lam_add (_hr : 3 ≤ r) : lam r + mu r = r := by unfold lam mu; ring

lemma mu_eq (hr : 3 ≤ r) : mu r = (lam r)⁻¹ := by
  have h := lam_mu hr
  have hl : lam r ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  field_simp
  linarith

lemma lam_gt (hr : 3 ≤ r) : 1 < lam r := by
  unfold lam
  have h1 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 := Real.sqrt_pos.2 (sq_pos' hr)
  linarith

lemma lam_sub_pos (hr : 3 ≤ r) : 0 < lam r - mu r := by
  unfold lam mu
  have h2 := Real.sqrt_pos.2 (sq_pos' hr)
  linarith

lemma F_real (hr : 3 ≤ r) : ∀ k, (F r k : ℝ) = (lam r ^ k - mu r ^ k) / (lam r - mu r) := by
  have hne := (lam_sub_pos hr).ne'
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [F]
    | 1 => simp [F, hne]
    | k + 2 =>
      rw [F]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]
      field_simp
      rw [← lam_add hr]
      have := lam_mu hr
      linear_combination (lam r ^ k - mu r ^ k) * this

lemma mu_pos (hr : 3 ≤ r) : 0 < mu r := by
  rw [mu_eq hr]; exact inv_pos.2 (by linarith [lam_gt hr])

lemma mu_lt (hr : 3 ≤ r) : mu r < 1 := by
  rw [mu_eq hr]; exact inv_lt_one_of_one_lt₀ (lam_gt hr)

/-- `log (F (k + 1)) / (k + c) → log λ`. -/
lemma F_log (hr : 3 ≤ r) (c : ℕ) :
    Tendsto (fun k : ℕ => Real.log (F r (k + 1)) / ((k : ℝ) + c)) atTop (𝓝 (Real.log (lam r))) := by
  have hl := lam_gt hr
  have hl0 : 0 < lam r := by linarith
  have hm0 := mu_pos hr
  have hm1 := mu_lt hr
  set q := mu r / lam r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hl0]; linarith
  have hd := lam_sub_pos hr
  -- log F (k+1) = (k+1) log λ + log (1 - q^(k+1)) - log (λ - μ)
  have key : ∀ k : ℕ, Real.log (F r (k + 1)) =
      (k + 1) * Real.log (lam r) + Real.log (1 - q ^ (k + 1)) - Real.log (lam r - mu r) := by
    intro k
    rw [F_real hr]
    have hqk : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
    have e : (lam r ^ (k + 1) - mu r ^ (k + 1)) / (lam r - mu r) =
        lam r ^ (k + 1) * (1 - q ^ (k + 1)) / (lam r - mu r) := by
      rw [hq, div_pow]; field_simp
    rw [e, Real.log_div (by positivity) hd.ne', Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast; ring
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + c)) atTop (𝓝 1) := by
    have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + c) - 1) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k : ℕ => (1 - (c : ℝ)) / ((k : ℝ) + c)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have : (0 : ℝ) < (k : ℝ) + c := by positivity
      field_simp
      ring
    simpa using h2.add_const 1
  have h2 : Tendsto (fun k : ℕ => (Real.log (1 - q ^ (k + 1)) - Real.log (lam r - mu r)) / ((k : ℝ) + c))
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun k : ℕ => Real.log (1 - q ^ (k + 1)) - Real.log (lam r - mu r)) atTop
        (𝓝 (Real.log (1 - 0) - Real.log (lam r - mu r))) := by
      refine Tendsto.sub ?_ tendsto_const_nhds
      refine ((Real.continuousAt_log (by norm_num)).tendsto).comp ?_
      refine tendsto_const_nhds.sub ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
    exact h4.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 := (h1.mul_const (Real.log (lam r))).add h2
  rw [one_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [key]
  ring

end real

lemma comp1 (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ => Real.log (dvec r n).1 / n) atTop (𝓝 (Real.log (lam r))) := by
  have h := (F_log hr 3).comp (tendsto_sub_atTop_nat 3)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [Function.comp, show k + 3 - 3 = k from by omega, (dvec_eq r (by omega) k).1]
  push_cast; ring_nf

lemma comp2 (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ => Real.log (dvec r n).2 / n) atTop (𝓝 (Real.log (lam r))) := by
  have h := (F_log hr 4).comp (tendsto_sub_atTop_nat 4)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [Function.comp, show k + 4 - 4 = k from by omega, (dvec_eq r (by omega) (k + 1)).1]
  push_cast; ring_nf

end W24g

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217_c2.main := by
  intro r hr
  refine ⟨?_, ?_, W24g.comp1 r hr, W24g.comp2 r hr⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e1 := (W24g.dvec_eq r (by omega) k).1
    have e2 := (W24g.dvec_eq r (by omega) (k + 1)).1
    have e3 := (W24g.dvec_eq r (by omega) (k + 2)).1
    rw [show k + 3 + 2 = k + 2 + 3 by omega, show k + 3 + 1 = k + 1 + 3 by omega, e1, e2, e3]
    refine ⟨(W24g.F_mono r (by omega) _).1, (W24g.F_mono r (by omega) _).1, ?_, ?_⟩
    · show W24g.F r (k + 3) + _ = _
      rw [W24g.F]; ring
    · show W24g.F r (k + 2) + _ = _
      rw [W24g.F]; ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [(W24g.dvec_eq r (by omega) k).1, W24g.F_real hr, ← W24g.mu_eq hr, show k + 3 - 2 = k + 1 by omega]
