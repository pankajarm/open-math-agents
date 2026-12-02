import OMAStatements.S_mo_503425
import Mathlib
namespace OMA.P503425

open OMA.S_mo_503425

lemma small_eq (U : SmallCover) : (U : Set ℝ) = centers := by
  obtain ⟨U, x, hx, rfl⟩ := U
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  ext y
  simp only [centers, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Metric.mem_ball, Real.dist_eq]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases hx with rfl | rfl <;> rcases h with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_nonpos]

lemma large_bad (V : LargeCover) (h : (fun x : ℝ => -x) '' (V : Set ℝ) ⊆ (V : Set ℝ)) : False := by
  obtain ⟨V, x, hx, rfl⟩ := V
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have h1 : (-1 : ℝ) ∈ augmented ∩ Metric.ball (-(1/4)) 1 := by
      simp only [augmented, centers, Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq]
      norm_num [abs_of_nonpos]
    have h2 := h ⟨-1, h1, rfl⟩
    simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq] at h2
    norm_num [abs_of_nonneg] at h2
  · have h1 : (1 : ℝ) ∈ augmented ∩ Metric.ball (1/4) 1 := by
      simp only [augmented, centers, Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq]
      norm_num [abs_of_nonneg]
    have h2 := h ⟨1, h1, rfl⟩
    simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq] at h2
    norm_num [abs_of_nonpos] at h2

end OMA.P503425

theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  rintro ⟨inc, rs, rl, -, -, h3, h4⟩
  let S : OMA.S_mo_503425.SmallCover :=
    ⟨OMA.S_mo_503425.centers, 1/4, by simp [OMA.S_mo_503425.centers], by
      ext y
      simp only [OMA.S_mo_503425.centers, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq]
      constructor
      · intro h
        refine ⟨h, ?_⟩
        rcases h with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_nonpos]
      · exact fun h => h.1⟩
  have hS : rs S = S := Subtype.ext ((OMA.P503425.small_eq _).trans (OMA.P503425.small_eq _).symm)
  have := h4 S
  rw [hS] at this
  apply OMA.P503425.large_bad (inc S)
  have h := h3 (inc S)
  rwa [← this] at h
