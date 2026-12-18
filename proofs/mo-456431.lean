import OMAStatements.S_mo_456431

namespace OMA.S_mo_456431

open MeasureTheory Set

private def boxA : Box where
  center := (0, 0, 0)
  a := 2
  b := 1
  c := 1
  positive := by norm_num
  turned := false

private def boxB : Box where
  center := (0, 0, 0)
  a := 2
  b := 1
  c := 1
  positive := by norm_num
  turned := true

private def boxC : Box where
  center := (3, 0, 0)
  a := 1
  b := 1
  c := 1
  positive := by norm_num
  turned := false

private def boxD : Box where
  center := (0, 0, 0)
  a := 1
  b := 1
  c := 1
  positive := by norm_num
  turned := false

private def boxE : Box where
  center := (2, 2, 2)
  a := 1
  b := 1
  c := 1
  positive := by norm_num
  turned := false

private lemma data_boxA_eq_boxB : data boxA = data boxB := by
  unfold data
  simp only [boxA, boxB, Prod.mk.injEq, true_and]
  funext v w
  unfold squaredDist vertex
  dsimp only [boxA, boxB]
  cases v.1 <;> cases v.2.1 <;> cases v.2.2 <;>
  cases w.1 <;> cases w.2.1 <;> cases w.2.2 <;> norm_num

private lemma disjoint_boxB_boxC : Disjoint (surface boxB) (surface boxC) := by
  rw [Set.disjoint_left]
  intro p hpB hpC
  simp only [surface, boxB, boxC, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at hpB hpC
  have h1 : p.1 ≤ 1 := by linarith [(abs_le.mp hpB.1).2]
  have h2 : 2 ≤ p.1 := by linarith [(abs_le.mp hpC.1).1]
  linarith

private lemma area_pos_boxA_boxC : 0 < μH[2] (surface boxA ∩ surface boxC) := by
  let f : (Fin 2 → ℝ) → Point := fun q => (2, q 0, q 1)
  have hf_iso : Isometry f := by
    rw [isometry_iff_dist_eq]
    intro q1 q2
    simp only [f, Prod.dist_eq, dist_self]
    rw [max_eq_right (le_max_of_le_left dist_nonneg)]
    apply le_antisymm
    · exact max_le (dist_le_pi_dist q1 q2 0) (dist_le_pi_dist q1 q2 1)
    · rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  let S : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)
  have hsub : f '' S ⊆ surface boxA ∩ surface boxC := by
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : q 0 ∈ Set.Icc (-1 : ℝ) 1 := hq 0 (Set.mem_univ _)
    have hq1 : q 1 ∈ Set.Icc (-1 : ℝ) 1 := hq 1 (Set.mem_univ _)
    have habs0 : |q 0| ≤ 1 := abs_le.mpr hq0
    have habs1 : |q 1| ≤ 1 := abs_le.mpr hq1
    refine ⟨?_, ?_⟩
    · simp only [surface, boxA, mem_ofPred_eq, f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by norm_num, by simpa using habs0, by simpa using habs1, Or.inl (by norm_num)⟩
    · simp only [surface, boxC, mem_ofPred_eq, f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by norm_num, by simpa using habs0, by simpa using habs1, Or.inl (by norm_num)⟩
  have hvol : 0 < volume S := by
    dsimp only [S]
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_two]
    norm_num
  have hhaus : μH[2] S = volume S := by
    have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using congrArg (fun μ => μ S) h
  calc (0 : ENNReal) < volume S := hvol
    _ = μH[2] S := hhaus.symm
    _ = μH[2] (f '' S) := (hf_iso.hausdorffMeasure_image (d := 2) (Or.inl (by norm_num)) S).symm
    _ ≤ μH[2] (surface boxA ∩ surface boxC) := measure_mono hsub

private lemma inter_boxD_boxE_eq : surface boxD ∩ surface boxE = {(1, 1, 1)} := by
  ext p
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hpD, hpE⟩
    simp only [surface, boxD, boxE, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at hpD hpE
    have hx1 : p.1 ≤ 1 := by linarith [(abs_le.mp hpD.1).2]
    have hx2 : 1 ≤ p.1 := by linarith [(abs_le.mp hpE.1).1]
    have hy1 : p.2.1 ≤ 1 := by linarith [(abs_le.mp hpD.2.1).2]
    have hy2 : 1 ≤ p.2.1 := by linarith [(abs_le.mp hpE.2.1).1]
    have hz1 : p.2.2 ≤ 1 := by linarith [(abs_le.mp hpD.2.2.1).2]
    have hz2 : 1 ≤ p.2.2 := by linarith [(abs_le.mp hpE.2.2.1).1]
    exact Prod.ext (le_antisymm hx1 hx2) (Prod.ext (le_antisymm hy1 hy2) (le_antisymm hz1 hz2))
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [surface, boxD, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte]; norm_num
    · simp only [surface, boxE, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte]; norm_num

end OMA.S_mo_456431

theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  refine ⟨⟨OMA.S_mo_456431.boxA, OMA.S_mo_456431.boxB, OMA.S_mo_456431.boxC,
           OMA.S_mo_456431.data_boxA_eq_boxB,
           OMA.S_mo_456431.disjoint_boxB_boxC,
           OMA.S_mo_456431.area_pos_boxA_boxC⟩,
          ⟨OMA.S_mo_456431.boxD, OMA.S_mo_456431.boxE, ?_, ?_⟩⟩
  · rw [OMA.S_mo_456431.inter_boxD_boxE_eq]
    exact Set.singleton_nonempty _
  · rw [OMA.S_mo_456431.inter_boxD_boxE_eq]
    let g : (Fin 2 → ℝ) → OMA.S_mo_456431.Point := fun q => (1, q 0, q 1)
    have hg_iso : Isometry g := by
      rw [isometry_iff_dist_eq]
      intro q1 q2
      simp only [g, Prod.dist_eq, dist_self]
      rw [max_eq_right (le_max_of_le_left dist_nonneg)]
      apply le_antisymm
      · exact max_le (dist_le_pi_dist q1 q2 0) (dist_le_pi_dist q1 q2 1)
      · rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
        intro i; fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
    have himg : g '' {fun _ : Fin 2 => (1 : ℝ)} = {(1, 1, 1)} := by
      ext p; simp [g]
    rw [← himg, hg_iso.hausdorffMeasure_image (d := 2) (Or.inl (by norm_num))]
    have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2)
    have h2 : MeasureTheory.Measure.hausdorffMeasure 2 ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)) =
        MeasureTheory.volume ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)) := by
      simpa using congrArg (fun μ => μ {fun _ : Fin 2 => (1 : ℝ)}) h
    rw [h2, MeasureTheory.measure_singleton]
