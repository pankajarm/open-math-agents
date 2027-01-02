import OMAStatements.S_mo_372029_c2
import Mathlib

namespace W372029

open MeasureTheory Metric

lemma key (n : ℕ) (hn : 0 < n) (s : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) => ‖ξ‖ ^ (-2 * s)) (ball 0 1) ↔
      2 * s < n := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f := fun y : ℝ => y ^ (-2 * s)), finrank_euclideanSpace_fin]
  have hc : Set.EqOn (fun y : ℝ => y ^ (n - 1) • y ^ (-2 * s))
      (fun y : ℝ => y ^ (((n : ℝ) - 1) + -2 * s)) (Set.Ioo 0 1) := by
    intro y hy
    simp only [smul_eq_mul]
    rw [Real.rpow_add hy.1, ← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  rw [integrableOn_congr_fun hc measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

lemma ae_ne_zero (n : ℕ) (hn : 0 < n) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)), x ≠ 0 := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
  exact measure_singleton _

end W372029

open MeasureTheory Metric W372029 in
theorem OMA.solution : type_of% @OMA.S_mo_372029_c2.main := by
  intro n hn s
  refine ⟨key n hn s, ?_, ?_⟩
  · intro hs g hg hint
    have hw := (key n hn s).2 hs
    refine Integrable.mono' (hint.add hw) hg ?_
    filter_upwards [ae_ne_zero n hn] with x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set a := ‖x‖ ^ s with ha
    have hapos : 0 < a := Real.rpow_pos_of_pos hx' s
    have h1 : ‖x‖ ^ (2 * s) = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx'.le]
      ring_nf
    have h2 : ‖x‖ ^ (-2 * s) = (a⁻¹) ^ 2 := by
      rw [ha, ← Real.rpow_neg hx'.le, ← Real.rpow_natCast, ← Real.rpow_mul hx'.le]
      ring_nf
    simp only [Pi.add_apply]
    rw [h1, h2]
    have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ hapos.ne'
    have hb := norm_nonneg (g x)
    nlinarith [sq_nonneg (a * ‖g x‖ - a⁻¹), inv_pos.mpr hapos]
  · intro hs
    constructor
    · have h := (key n hn ((n : ℝ) - s)).2 (by linarith)
      refine h.congr_fun_ae ?_
      filter_upwards [ae_ne_zero n hn] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx' _),
        ← Real.rpow_natCast, ← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
      congr 1
      push_cast
      ring
    · intro h
      have h' : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) => ‖ξ‖ ^ (-2 * ((n : ℝ) / 2)))
          (ball 0 1) := by
        have hnm : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) =>
            ‖((‖ξ‖ ^ (-(n : ℝ)) : ℝ) : ℂ)‖) (ball 0 1) := h.norm
        refine hnm.congr_fun_ae ?_
        filter_upwards [ae_ne_zero n hn] with x hx
        have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx' _)]
        congr 1
        ring
      have := (key n hn ((n : ℝ) / 2)).1 h'
      linarith
