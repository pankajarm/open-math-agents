import OMAStatements.S_mo_479063
import Mathlib

namespace OMA.W243

noncomputable def fz (n m : ℕ) : ℝ :=
  (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)

lemma fz_nonneg (n m : ℕ) : 0 ≤ fz n m := by
  unfold fz; positivity

lemma inner_cosh (m : ℕ) :
    HasSum (fun n => fz n m) (Real.cosh (1 / ((m : ℝ) + 1)) - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh (1 / ((m : ℝ) + 1)))
  simpa [fz, Finset.sum_range_one] using h

lemma summable_row (n : ℕ) : Summable (fun m => fz n m) := by
  have hs : Summable (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1))) := by
    have := (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (show 1 < 2 * (n + 1) by omega))
    refine this.congr (fun m => ?_)
    simp [one_div, inv_pow]
  unfold fz
  exact hs.div_const _

lemma inner_zeta (n : ℕ) :
    riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ)
      = ((∑' m, fz n m : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (show 1 < 2 * (n + 1) by omega)]
  have hs : Summable (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1))) := by
    have := summable_row n
    have h2 := this.mul_right ((2 * (n + 1)).factorial : ℝ)
    refine h2.congr (fun m => ?_)
    unfold fz
    field_simp
  have hsc : Summable (fun m : ℕ => (1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ (2 * (n + 1))) := by
    have := (Complex.summable_ofReal).2 hs
    refine this.congr (fun m => ?_)
    push_cast
    simp [one_div, inv_pow]
  have hfull : Summable (fun b : ℕ => (1 : ℂ) / (b : ℂ) ^ (2 * (n + 1))) :=
    (summable_nat_add_iff 1).1 hsc
  rw [hfull.tsum_eq_zero_add]
  have e : ∀ m : ℕ, fz n m =
      (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1)) * (1 / ((2 * (n + 1)).factorial : ℝ)) := by
    intro m; unfold fz; ring
  simp_rw [e]
  rw [tsum_mul_right, Complex.ofReal_mul, Complex.ofReal_tsum]
  have z : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (2 * (n + 1)) = 0 := by simp
  rw [z, zero_add, div_eq_mul_one_div]
  congr 1
  · congr 1
    funext m
    push_cast
    simp [one_div, inv_pow]
  · push_cast
    rfl

end OMA.W243

theorem OMA.solution : type_of% @OMA.S_mo_479063.main := by
  simp_rw [OMA.W243.inner_zeta]
  rw [← Complex.ofReal_tsum]
  congr 1
  have hprod : Summable (fun p : ℕ × ℕ => OMA.W243.fz p.1 p.2) := by
    have hA : Summable (fun n : ℕ => (1 : ℝ) / ((2 * (n + 1)).factorial : ℝ)) := by
      have := (summable_nat_add_iff 1).2 (Real.hasSum_cosh 1).summable
      simpa using this
    have hB : Summable (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ 2) := by
      have := (summable_nat_add_iff 1).2
        (Real.summable_one_div_nat_pow.2 (show 1 < 2 by omega))
      refine this.congr (fun m => ?_)
      simp [one_div, inv_pow]
    have hAB := hA.mul_of_nonneg hB (fun n => by positivity) (fun m => by positivity)
    refine hAB.of_nonneg_of_le (fun p => OMA.W243.fz_nonneg _ _) (fun p => ?_)
    unfold OMA.W243.fz
    have h0 : (0 : ℝ) ≤ 1 / ((p.2 : ℝ) + 1) := by positivity
    have h1 : 1 / ((p.2 : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
    have hp : (1 / ((p.2 : ℝ) + 1)) ^ (2 * (p.1 + 1)) ≤ (1 / ((p.2 : ℝ) + 1)) ^ 2 :=
      pow_le_pow_of_le_one h0 h1 (by omega)
    have hf : (0 : ℝ) < ((2 * (p.1 + 1)).factorial : ℝ) := by positivity
    rw [div_eq_mul_one_div]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hc := (hprod.prod_symm.tsum_comm' (f := fun m n => OMA.W243.fz n m)
    (fun m => (OMA.W243.inner_cosh m).summable) (fun n => OMA.W243.summable_row n))
  rw [hc]
  exact tsum_congr (fun m => (OMA.W243.inner_cosh m).tsum_eq)
