import OMAStatements.S_mo_262053
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_262053_aux
open MeasureTheory
open scoped BigOperators ENNReal

theorem tsum_pow_eq (a : ℕ → ℝ≥0∞) : ∀ m : ℕ,
    (∑' k, a k) ^ m = ∑' f : Fin m → ℕ, ∏ j, a (f j)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', tsum_pow_eq a m, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod, ← (Fin.consEquiv (fun _ => ℕ)).tsum_eq]
    congr 1
    ext p
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem pow_integral (s : ℕ) : ∫ x in Set.Ioo (0:ℝ) 1, x ^ s = 1 / ((s:ℝ) + 1) := by
  rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

theorem term (n s : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ENNReal.ofReal (c * (∏ i, x i) ^ s) = ENNReal.ofReal (c / ((s:ℝ) + 1) ^ n) := by
  have hS : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0:ℝ) 1)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hμ : (volume : Measure (Fin n → ℝ)).restrict (Set.pi Set.univ (fun _ => Set.Ioo 0 1)) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hint : Integrable (fun x : Fin n → ℝ => ∏ i, x i ^ s)
      (Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Ioo 0 1))) := by
    apply Integrable.fintype_prod (f := fun _ x => x ^ s)
    intro i
    exact ((continuous_pow s).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [hμ]
    simp_rw [← Finset.prod_pow]
    rw [integral_const_mul, integral_fintype_prod_eq_pow (fun x : ℝ => x ^ s), pow_integral]
    simp [div_eq_mul_inv]
  · rw [hμ]; simp_rw [← Finset.prod_pow]; exact hint.const_mul c
  · rw [Filter.EventuallyLE, ae_restrict_iff' hS]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => (hx i (Set.mem_univ _)).1.le)
    simp only [Pi.zero_apply]; positivity

theorem pointwise (m : ℕ) (P : ℝ) (h0 : 0 < P) (h1 : P < 1) :
    ENNReal.ofReal ((-Real.log (1 - P) / P) ^ m) =
      ∑' k : Fin m → ℕ, ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) * P ^ (∑ j, k j)) := by
  have hs0 := Real.hasSum_pow_div_log_of_abs_lt_one (x := P) (by rw [abs_of_pos h0]; exact h1)
  have hs : HasSum (fun k : ℕ => P ^ k / ((k:ℝ) + 1)) (-Real.log (1 - P) / P) := by
    have e : (fun k : ℕ => P ^ k / ((k:ℝ) + 1)) = fun k : ℕ => P ^ (k + 1) / ((k:ℝ) + 1) / P := by
      funext k
      rw [pow_succ]
      field_simp
    rw [e]
    exact hs0.div_const P
  have hnn : ∀ k : ℕ, 0 ≤ P ^ k / ((k:ℝ) + 1) := fun k => by positivity
  rw [ENNReal.ofReal_pow (hs.nonneg hnn), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, tsum_pow_eq]
  congr 1
  ext k
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hnn (k j))]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  ring

theorem prod_bounds (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ)
    (hx : x ∈ Set.pi Set.univ (fun _ => Set.Ioo (0:ℝ) 1)) :
    0 < ∏ i, x i ∧ ∏ i, x i < 1 := by
  have h : ∀ i, 0 < x i ∧ x i < 1 := fun i => hx i (Set.mem_univ _)
  refine ⟨Finset.prod_pos (fun i _ => (h i).1), ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  have : ∏ i : Fin k, x i.succ ≤ 1 :=
    Finset.prod_le_one (fun i _ => (h _).1.le) (fun i _ => (h _).2.le)
  have := (h 0).2
  have := (h 0).1
  nlinarith

end OMA.S_mo_262053_aux

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro n m hn
  have hS : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0:ℝ) 1)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  unfold OMA.S_mo_262053.K
  rw [setLIntegral_congr_fun hS (fun x hx => OMA.S_mo_262053_aux.pointwise m _
    (OMA.S_mo_262053_aux.prod_bounds n hn x hx).1 (OMA.S_mo_262053_aux.prod_bounds n hn x hx).2)]
  rw [lintegral_tsum (fun k => (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable)]
  congr 1
  ext k
  rw [OMA.S_mo_262053_aux.term n _ _ (Finset.prod_nonneg (fun j _ => by positivity))]
  push_cast
  rfl
