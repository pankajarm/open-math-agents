import OMAStatements.S_mo_200816
import Mathlib
-- Credit: @pankajarm

open Metric
open scoped ENNReal

namespace OMA.S_mo_200816

theorem x240_f_series (K : Type) [NontriviallyNormedField K] [CompleteSpace K] :
    ∃ p : FormalMultilinearSeries K (Fin 2 → K) K,
      HasFPowerSeriesOnBall (fun x : Fin 2 → K => Ring.inverse (1 - x 0)) p 0
        (ENNReal.ofReal 1) := by
  let u : (Fin 2 → K) →L[K] K := ContinuousLinearMap.proj 0
  have hu : ‖u‖ₑ ≤ 1 := by
    have : ‖u‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      simpa [u] using norm_le_pi_norm x 0
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal this
  have h0 := hasFPowerSeriesOnBall_inverse_one_sub K K
  have h1 : HasFPowerSeriesOnBall (fun x : K => Ring.inverse (1 - x))
      (formalMultilinearSeries_geometric K K) (u 0) 1 := by simpa using h0
  have h2 := h1.compContinuousLinearMap
  refine ⟨_, h2.mono (by simp) ?_⟩
  rw [ENNReal.ofReal_one]
  exact (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top)).mpr
    (by simpa using hu)

theorem x240_h_series (K : Type) [NontriviallyNormedField K] :
    ∃ p : FormalMultilinearSeries K (Fin 2 → K) K,
      HasFPowerSeriesOnBall (fun x : Fin 2 → K => 1 - x 0) p 0 ⊤ := by
  let u : (Fin 2 → K) →L[K] K := ContinuousLinearMap.proj 0
  have h := (hasFPowerSeriesOnBall_const (𝕜 := K) (e := (0 : Fin 2 → K)) (c := (1 : K))).sub
    (u.hasFPowerSeriesOnBall 0)
  exact ⟨_, h⟩

theorem x240_inf (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] :
    ¬ (boundaryPoles (fun x : Fin 2 → K => Ring.inverse (1 - x 0)) 0 1).Finite := by
  intro hfin
  have hsub : Set.range (fun m : ℕ => (![1, (m : K)] : Fin 2 → K)) ⊆
      boundaryPoles (fun x : Fin 2 → K => Ring.inverse (1 - x 0)) 0 1 := by
    rintro _ ⟨m, rfl⟩
    refine ⟨?_, ⊤, fun _ => 1, fun x => 1 - x 0, by simp, ⟨_, hasFPowerSeriesOnBall_const⟩,
      x240_h_series K, ⟨0, by simp, by simp⟩, ?_, by simp, by simp⟩
    · rw [dist_zero_right]
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
        fin_cases i
        · simp
        · simpa using IsUltrametricDist.norm_natCast_le_one K m
      · simpa using norm_le_pi_norm (![1, (m : K)] : Fin 2 → K) 0
    · intro x hx
      rw [mem_ball, dist_zero_right] at hx
      have h0 : ‖x 0‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm x 0) hx
      have hne : (1 : K) - x 0 ≠ 0 := by
        intro h
        have : x 0 = 1 := by linear_combination -h
        rw [this, norm_one] at h0
        exact lt_irrefl _ h0
      simp only
      rw [Ring.inverse_eq_inv', mul_inv_cancel₀ hne]
  have hinj : Function.Injective (fun m : ℕ => (![1, (m : K)] : Fin 2 → K)) := by
    intro a b hab
    have := congrFun hab 1
    simpa using this
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

theorem x240_disproof : ¬ (∀ (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
      (n : ℕ) (c : Fin n → K) (r : ℝ), 0 < r →
      ∀ (f : (Fin n → K) → K) (p : FormalMultilinearSeries K (Fin n → K) K),
      HasFPowerSeriesOnBall f p c (ENNReal.ofReal r) →
      (∃ P : MvPolynomial (Option (Fin n)) K, P ≠ 0 ∧
        ∀ x ∈ ball c r, MvPolynomial.eval (fun i => i.elim (f x) x) P = 0) →
      (boundaryPoles f c r).Finite) := by
  intro H
  obtain ⟨p, hp⟩ := x240_f_series ℚ_[2]
  refine x240_inf ℚ_[2] (H ℚ_[2] 2 0 1 one_pos _ p hp ?_)
  let P : MvPolynomial (Option (Fin 2)) ℚ_[2] :=
    (1 - MvPolynomial.X (some 0)) * MvPolynomial.X none - 1
  refine ⟨P, ?_, ?_⟩
  · intro hP
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ_[2]))) hP
    simp [P] at this
  · intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have h0 : ‖x 0‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm x 0) hx
    have hne : (1 : ℚ_[2]) - x 0 ≠ 0 := by
      intro h
      have : x 0 = 1 := by linear_combination -h
      rw [this, norm_one] at h0
      exact lt_irrefl _ h0
    simp only [P, map_sub, map_mul, map_one, MvPolynomial.eval_X, Option.elim]
    rw [Ring.inverse_eq_inv', mul_inv_cancel₀ hne, sub_self]

end OMA.S_mo_200816

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200816.main) := OMA.S_mo_200816.x240_disproof
