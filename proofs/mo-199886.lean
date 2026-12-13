import OMAStatements.S_mo_199886
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w4C

open MeasureTheory Set

theorem pos_case (n m : ℕ) (f : (Fin n → ℝ) → ℝ)
    (x₀ : Fin n → ℝ) (v : Fin m → (Fin n → ℝ)) (hf : Continuous f) (hpos : 0 < f x₀)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ₀ ∧
      0 < (∫ t : Fin m → ℝ in Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε),
            f (x₀ + ∑ i : Fin m, t i • v i)) := by
  set c := f x₀ with hc
  have hev : ∀ᶠ x in nhds x₀, c / 2 < f x :=
    (hf.tendsto x₀).eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set K : ℝ := ∑ i, ‖v i‖ + 1 with hK
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    linarith
  set ε : ℝ := min (δ₀ / 2) (r / (2 * K)) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεδ : ε < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεK : ε * K < r := by
    have h1 : ε ≤ r / (2 * K) := min_le_right _ _
    have h2 : ε * K ≤ r / (2 * K) * K := mul_le_mul_of_nonneg_right h1 hKpos.le
    have h3 : r / (2 * K) * K = r / 2 := by field_simp
    linarith
  refine ⟨ε, hεpos, hεδ, ?_⟩
  have hset : (Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε)) =
      Icc (fun _ => (0 : ℝ)) (fun _ => ε) := Set.pi_univ_Icc _ _
  rw [hset]
  have hcont : Continuous (fun t : Fin m → ℝ => f (x₀ + ∑ i : Fin m, t i • v i)) := by
    apply hf.comp
    apply continuous_const.add
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).smul continuous_const
  have hbound : ∀ t ∈ Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => ε),
      c / 2 ≤ f (x₀ + ∑ i : Fin m, t i • v i) := by
    intro t ht
    apply le_of_lt
    apply hball
    rw [dist_eq_norm, add_sub_cancel_left]
    calc ‖∑ i : Fin m, t i • v i‖ ≤ ∑ i : Fin m, ‖t i • v i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ε * ‖v i‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have h0 : 0 ≤ t i := ht.1 i
          have h1 : t i ≤ ε := ht.2 i
          rw [Real.norm_eq_abs, abs_of_nonneg h0]
          exact h1
      _ = ε * (∑ i : Fin m, ‖v i‖) := by rw [Finset.mul_sum]
      _ ≤ ε * K := by
          apply mul_le_mul_of_nonneg_left _ hεpos.le
          linarith
      _ < r := hεK
  have hvol : volume (Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => ε)) = ENNReal.ofReal ε ^ m := by
    rw [Real.volume_Icc_pi]
    simp
  have hfin : volume (Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => ε)) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hge := setIntegral_ge_of_const_le_real measurableSet_Icc hfin hbound
    (hcont.integrableOn_Icc)
  have hreal : volume.real (Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => ε)) = ε ^ m := by
    rw [Measure.real, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hεpos.le]
  rw [hreal] at hge
  have : 0 < c / 2 * ε ^ m := mul_pos (by linarith) (pow_pos hεpos m)
  linarith

end OMA.X199w4C

theorem OMA.solution : type_of% @OMA.S_mo_199886.main := by
  intro n m α x₀ v hcont ⟨δ₀, hδ₀, hint⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨ε, h1, h2, h3⟩ := OMA.X199w4C.pos_case n m (fun x => -α x v) x₀ v hcont.neg
      (by simpa using hneg) δ₀ hδ₀
    rw [MeasureTheory.integral_neg, hint ε h1 h2] at h3
    simp at h3
  · obtain ⟨ε, h1, h2, h3⟩ := OMA.X199w4C.pos_case n m (fun x => α x v) x₀ v hcont
      hpos δ₀ hδ₀
    rw [hint ε h1 h2] at h3
    exact lt_irrefl _ h3
