import OMAStatements.S_mo_106051
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_106051.main := by
  intro μ s t hs ht _
  have hlaw : ∀ c : ℝ, HasLaw (fun z : ℝ => μ + c * z)
      (gaussianReal μ (.mk (c ^ 2) (sq_nonneg _))) (gaussianReal 0 1) := by
    intro c
    have h1 := gaussianReal_const_add
      (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c) μ
    convert h1 using 3 <;> simp
  have hs2 : (NNReal.mk ((s:ℝ) ^ 2) (sq_nonneg _)) = s ^ 2 := by ext; push_cast; rfl
  have ht2 : (NNReal.mk ((t:ℝ) ^ 2) (sq_nonneg _)) = t ^ 2 := by ext; push_cast; rfl
  have ht2' : (NNReal.mk ((-(t:ℝ)) ^ 2) (sq_nonneg _)) = t ^ 2 := by ext; simp
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  refine ⟨fun z => μ + s * z, fun z => μ + t * z, fun z => μ + (-(t:ℝ)) * z, ?_, ?_, ?_, ?_⟩
  · have := hlaw s; rwa [hs2] at this
  · have := hlaw t; rwa [ht2] at this
  · have := hlaw (-(t:ℝ)); rwa [ht2'] at this
  set P : Measure ℝ := gaussianReal 0 1 with hPdef
  have hA : {z : ℝ | μ < max (μ + s * z) (μ + t * z)} = Set.Ioi 0 := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ioi, lt_max_iff]
    constructor
    · rintro (h | h)
      · by_contra hz; push_neg at hz; nlinarith
      · by_contra hz; push_neg at hz; nlinarith
    · intro hz; left; nlinarith
  have hB : {z : ℝ | μ < max (μ + s * z) (μ + (-(t:ℝ)) * z)} = {(0:ℝ)}ᶜ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, lt_max_iff]
    constructor
    · rintro (h | h) hz <;> subst hz <;> simp at h
    · intro hz
      rcases lt_or_gt_of_ne hz with h | h
      · right; nlinarith
      · left; nlinarith
  rw [hA, hB]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hB1 : P ({(0:ℝ)}ᶜ) = 1 := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton]
    simp
  have hsym : P (Set.Iio 0) = P (Set.Ioi 0) := by
    have hm : P.map (fun x => -x) = P := by
      rw [hPdef, gaussianReal_map_neg]; simp
    conv_lhs => rw [← hm]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1
    ext z; simp
  have hsum : P (Set.Ioi 0) + P (Set.Iio 0) ≤ 1 := by
    rw [← measure_union _ measurableSet_Iio]
    · exact prob_le_one
    · exact Set.disjoint_left.mpr fun z h1 h2 => by
        simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
  rw [hB1, hsym] at *
  refine lt_of_le_of_ne prob_le_one ?_
  intro h
  rw [hsym, h] at hsum
  norm_num at hsum
