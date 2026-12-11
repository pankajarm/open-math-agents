import OMAStatements.S_mo_287905
import Mathlib

open Set MeasureTheory MeasureTheory.Measure Filter Topology InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_287905.main := by
  intro M
  set c : ℝ := |M| + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun _ => c, 2 * c ^ 2, ?_, ?_, ?_, ?_⟩
  · exact harmonicOnNhd_const c
  · have : M ≤ |M| := le_abs_self M
    nlinarith
  · -- the inner boundary is a two point set for small ε
    have key : ∀ ε : ℝ, 0 < ε → ε < 1/2 →
        OMA.S_mo_287905.innerBoundary ε = ({ε, 1 - ε} : Set ℝ) := by
      intro ε h0 h1
      ext x
      simp only [OMA.S_mo_287905.innerBoundary, OMA.S_mo_287905.boundaryDistance,
        mem_ofPred_eq, mem_Ioo, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hm⟩
        rcases le_total x (1 - x) with h | h
        · rw [min_eq_left h] at hm; left; exact hm
        · rw [min_eq_right h] at hm; right; linarith
      · rintro (rfl | rfl)
        · refine ⟨⟨h0, by linarith⟩, min_eq_left (by linarith)⟩
        · refine ⟨⟨by linarith, by linarith⟩, by rw [min_eq_right (by linarith)]; ring⟩
    refine tendsto_const_nhds.congr' ?_
    have hmem : Ioo (0 : ℝ) (1/2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ε hε
    rw [key ε hε.1 hε.2, setIntegral_const]
    have hne : ε ≠ 1 - ε := by intro h; linarith [hε.2]
    have hm : (hausdorffMeasure 0 : Measure ℝ) ({ε, 1 - ε} : Set ℝ) = 2 := by
      rw [show ({ε, 1 - ε} : Set ℝ) = {ε} ∪ {1 - ε} from rfl,
        measure_union (by simpa using hne) (measurableSet_singleton _),
        hausdorffMeasure_zero_singleton, hausdorffMeasure_zero_singleton]
      norm_num
    rw [measureReal_def, hm]
    simp [abs_of_pos hc0]
  · intro r hr0 hr1
    have hbd : Measurable OMA.S_mo_287905.boundaryDistance := by
      unfold OMA.S_mo_287905.boundaryDistance
      exact (continuous_id.min (continuous_const.sub continuous_id)).measurable
    let ρ : ℝ → ℝ := fun x => if OMA.S_mo_287905.boundaryDistance x < 1/4 then
      OMA.S_mo_287905.boundaryDistance x else if x = 1/2 then 1 else |x - 1/2| ^ (1/r)
    have hpos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < OMA.S_mo_287905.boundaryDistance x := by
      intro x hx
      unfold OMA.S_mo_287905.boundaryDistance
      exact lt_min hx.1 (by linarith [hx.2])
    refine ⟨ρ, 1/4, ?_, by norm_num, ?_, ?_, ?_⟩
    · refine Measurable.ite (measurableSet_lt hbd measurable_const) hbd ?_
      refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
      exact ((continuous_id.sub continuous_const).abs.measurable).pow_const _
    · intro x hx
      simp only [ρ]
      split_ifs with h1 h2
      · exact hpos x hx
      · norm_num
      · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr h2)) _
    · intro x hx hd
      simp only [ρ, if_pos hd]
      have := hpos x hx
      constructor <;> linarith
    · have hni : ¬ Integrable (fun x => |c| ^ 2 * ρ x ^ (-r))
          (volume.restrict (Ioo (0:ℝ) 1)) := by
        intro hI
        have h2 : IntegrableOn (fun x => |c| ^ 2 * ρ x ^ (-r)) (Ioo (1/2 : ℝ) (3/4)) :=
          IntegrableOn.mono_set (hI : IntegrableOn (fun x => |c| ^ 2 * ρ x ^ (-r)) (Ioo (0:ℝ) 1) volume) (Ioo_subset_Ioo (by norm_num) (by norm_num))
        have h3 : IntegrableOn (fun x : ℝ => (x - 1/2)⁻¹) (Ioo (1/2 : ℝ) (3/4)) := by
          have h4 := h2.const_mul ((|c| ^ 2)⁻¹)
          refine IntegrableOn.congr_fun (h4 : IntegrableOn (fun x => (|c| ^ 2)⁻¹ * (|c| ^ 2 * ρ x ^ (-r))) (Ioo (1/2 : ℝ) (3/4)) volume) (fun x hx => ?_) measurableSet_Ioo
          have hx1 : ¬ OMA.S_mo_287905.boundaryDistance x < 1/4 := by
            unfold OMA.S_mo_287905.boundaryDistance
            rw [not_lt]
            exact le_min (by linarith [hx.1]) (by linarith [hx.2])
          have hx2 : x ≠ 1/2 := by linarith [hx.1]
          have hx3 : 0 < x - 1/2 := by linarith [hx.1]
          simp only [ρ, if_neg hx1, if_neg hx2]
          have he : 1 / r * -r = -1 := by field_simp
          rw [abs_of_pos hx3, ← Real.rpow_mul hx3.le, he, Real.rpow_neg_one]
          have : |c| ^ 2 ≠ 0 := by positivity
          field_simp
        have h5 : IntervalIntegrable (fun x : ℝ => (x - 1/2)⁻¹) volume (1/2) (3/4) := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
          exact h3
        rw [intervalIntegrable_sub_inv_iff] at h5
        rcases h5 with h5 | h5
        · norm_num at h5
        · exact h5 (by rw [uIcc_of_le (by norm_num)]; exact ⟨le_refl _, by norm_num⟩)
      rw [integral_undef hni]
      simp
