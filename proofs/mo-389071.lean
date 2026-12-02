import OMAStatements.S_mo_389071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389071.main := by
  intro m a b v hv
  -- slack for each constraint
  set δ : Fin m → ℝ := fun i =>
    if inner ℝ (a i) v = b i then 1 else (b i - inner ℝ (a i) v) / (‖a i‖ + 1) with hδ
  have hδpos : ∀ i, 0 < δ i := by
    intro i
    simp only [hδ]
    split_ifs with h
    · exact one_pos
    · have : 0 < b i - inner ℝ (a i) v := sub_pos.mpr (lt_of_le_of_ne (hv i) h)
      positivity
  have hsum : 0 ≤ ∑ i, 1 / δ i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hδpos i)).le
  refine ⟨1 / (1 + ∑ i, 1 / δ i), by positivity, ?_⟩
  intro r hr0 hr
  have hrδ : ∀ i, r < δ i := by
    intro i
    have h1 : 1 / δ i ≤ ∑ j, 1 / δ j :=
      Finset.single_le_sum (f := fun j => 1 / δ j)
        (fun j _ => (one_div_pos.mpr (hδpos j)).le) (Finset.mem_univ i)
    have h2 : 1 / (1 + ∑ j, 1 / δ j) ≤ δ i := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : δ i * (1 / δ i) = 1 := by
        field_simp [(hδpos i).ne']
      nlinarith [hδpos i, mul_le_mul_of_nonneg_left h1 (hδpos i).le]
    linarith
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_sphere, Set.mem_iInter]
  constructor
  · rintro ⟨hx, hxr⟩
    refine ⟨hxr, fun i hi => ?_⟩
    rw [inner_sub_right, hi]
    linarith [hx i]
  · rintro ⟨hxr, hx⟩
    refine ⟨fun i => ?_, hxr⟩
    by_cases hi : inner ℝ (a i) v = b i
    · have := hx i hi
      rw [inner_sub_right, hi] at this
      linarith
    · have h1 : inner ℝ (a i) (x - v) ≤ ‖a i‖ * ‖x - v‖ := real_inner_le_norm _ _
      have h2 : ‖x - v‖ = r := by rw [← dist_eq_norm]; exact hxr
      have h3 := hrδ i
      simp only [hδ, if_neg hi] at h3
      rw [lt_div_iff₀ (by positivity)] at h3
      have h4 : inner ℝ (a i) x = inner ℝ (a i) v + inner ℝ (a i) (x - v) := by
        rw [inner_sub_right]; ring
      rw [h4]
      rw [h2] at h1
      nlinarith [norm_nonneg (a i)]
