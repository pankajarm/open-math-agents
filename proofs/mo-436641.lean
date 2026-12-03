import OMAStatements.S_mo_436641
import Mathlib

namespace W242c

lemma abs_log_le {f : ℝ} (hf : 1 / 2 ≤ f) : |Real.log f| ≤ 2 * |f - 1| := by
  have hpos : 0 < f := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : 1 - f⁻¹ = (f - 1) / f := by field_simp
  rw [abs_le]
  constructor
  · have : -(2 * |f - 1|) ≤ (f - 1) / f := by
      rw [le_div_iff₀ hpos]
      rcases le_total 0 (f - 1) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    linarith
  · have := le_abs_self (f - 1); have := abs_nonneg (f - 1); linarith

end W242c

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  set a : ℕ → ℝ := fun j => ((Nat.nth Nat.Prime j : ℕ) : ℝ) ^ (-σ) with ha
  have hp2 : ∀ j, 2 ≤ Nat.nth Nat.Prime j := fun j => by
    have := Nat.add_two_le_nth_prime j; omega
  have ha0 : ∀ j, 0 ≤ a j := fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha_half : ∀ j, a j ≤ 1 / 2 := by
    intro j
    have h1 : a j ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp2 j) (by linarith)
    have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    exact h1.trans (h2.trans h3.le)
  have hsum : Summable a := by
    have h0 : Summable (fun m : ℕ => (m : ℝ) ^ (-σ)) := Real.summable_nat_rpow.mpr (by linarith)
    have h1 := (summable_nat_add_iff 2).mpr h0
    refine Summable.of_nonneg_of_le ha0 (fun j => ?_) h1
    simp only [ha]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    exact_mod_cast Nat.add_two_le_nth_prime j
  have htail := tendsto_sum_nat_add a
  have hδ : 0 < min (1 / 2) (ε / 8) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((htail.eventually (gt_mem_nhds hδ)))
  refine ⟨N, fun n hn t => ?_⟩
  set s : ℂ := -((σ : ℂ) + t * Complex.I) with hs
  set F : ℕ → ℝ := fun k => ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ s‖ with hF
  have hnorm : ∀ k, ‖((Nat.nth Nat.Prime (k + n) : ℕ) : ℂ) ^ s‖ = a (k + n) := by
    intro k
    rw [Complex.norm_natCast_cpow_of_pos (by have := hp2 (k + n); omega)]
    simp [hs, ha]
  have hF1 : ∀ k, |F k - 1| ≤ a (k + n) := by
    intro k
    have := abs_norm_sub_norm_le (1 - ((Nat.nth Nat.Prime (k + n) : ℕ) : ℂ) ^ s) 1
    simp only [norm_one, sub_sub_cancel_left, norm_neg] at this
    rw [hnorm] at this
    exact this
  have hFhalf : ∀ k, 1 / 2 ≤ F k := by
    intro k
    have := hF1 k; have := ha_half (k + n)
    rw [abs_le] at *; linarith
  have hlog : ∀ k, ‖Real.log (F k)‖ ≤ 2 * a (k + n) := by
    intro k
    rw [Real.norm_eq_abs]
    exact (W242c.abs_log_le (hFhalf k)).trans (by linarith [hF1 k])
  have hsumn : Summable (fun k => 2 * a (k + n)) :=
    ((summable_nat_add_iff n).mpr hsum).mul_left 2
  have hlogsum : Summable (fun k => Real.log (F k)) := Summable.of_norm_bounded hsumn hlog
  have hprod : ∏' k, F k = Real.exp (∑' k, Real.log (F k)) :=
    (Real.rexp_tsum_eq_tprod (fun k => by linarith [hFhalf k]) hlogsum).symm
  have hbound : ‖∑' k, Real.log (F k)‖ ≤ ∑' k, 2 * a (k + n) :=
    tsum_of_norm_bounded hsumn.hasSum hlog
  have hT := hN n hn
  rw [tsum_mul_left] at hbound
  rw [Real.norm_eq_abs] at hbound
  have hx1 : |∑' k, Real.log (F k)| ≤ 1 := by
    have := min_le_left (1 / 2) (ε / 8); linarith
  have hx2 : 2 * |∑' k, Real.log (F k)| < ε := by
    have := min_le_right (1 / 2) (ε / 8); linarith
  show |∏' k, F k - 1| < ε
  rw [hprod]
  exact (Real.abs_exp_sub_one_le hx1).trans_lt hx2
