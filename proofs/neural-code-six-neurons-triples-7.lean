import OMAStatements.S_neural_code_six_neurons_triples_7
import Mathlib
namespace OMA_H_nc
/-- An open half-space of `ℝ^3` is open and convex. -/
theorem hs (a0 a1 a2 c : ℝ) : IsOpen {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} ∧
    Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} := by
  have h : {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} =
      (a0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + a1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) + a2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Set.Iio c := by
    ext x; simp
  rw [h]
  exact ⟨(isOpen_Iio).preimage (ContinuousLinearMap.continuous _),
    (convex_Iio c).is_linear_preimage (LinearMap.isLinear (ContinuousLinearMap.toLinearMap _))⟩
theorem fin6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide
/-- The set of neuron 1: the open convex hull of (2, -30, -10), (2, -30, 5), (2, 30, -10), (2, 30, 5), (30, -30, -10), (30, -30, 5), (30, 30, -10), (30, 30, 5). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (-2)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (10)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (5)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (-1) (0) (0) (-2)).1 (IsOpen.inter (hs (0) (-1) (0) (30)).1 (IsOpen.inter (hs (0) (0) (-1) (10)).1 (IsOpen.inter (hs (0) (0) (1) (5)).1 (IsOpen.inter (hs (0) (1) (0) (30)).1 ((hs (1) (0) (0) (30)).1)))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (-1) (0) (0) (-2)).2 (Convex.inter (hs (0) (-1) (0) (30)).2 (Convex.inter (hs (0) (0) (-1) (10)).2 (Convex.inter (hs (0) (0) (1) (5)).2 (Convex.inter (hs (0) (1) (0) (30)).2 ((hs (1) (0) (0) (30)).2)))))
/-- The set of neuron 2: the open convex hull of (2/5, -1/5, -1/5), (2/5, -1/5, 1/5), (2/5, 1/5, -1/5), (2/5, 1/5, 1/5), (4, -1/5, -1/5), (4, -1/5, 1/5), (4, 1/5, -1/5), (4, 1/5, 1/5), (16/5, 12/5, -1/10), (16/5, 12/5, 1/10), (16/5, 13/5, -1/10), (16/5, 13/5, 1/10), (17/5, 12/5, -1/10), (17/5, 12/5, 1/10), (17/5, 13/5, -1/10), (17/5, 13/5, 1/10), (31/10, -29/10, -1/10), (31/10, -29/10, 1/10), (31/10, -27/10, -1/10), (31/10, -27/10, 1/10), (33/10, -29/10, -1/10), (33/10, -29/10, 1/10), (33/10, -27/10, -1/10), (33/10, -27/10, 1/10), (12/5, -1/10, 19/10), (12/5, -1/10, 21/10), (12/5, 1/10, 19/10), (12/5, 1/10, 21/10), (13/5, -1/10, 19/10), (13/5, -1/10, 21/10), (13/5, 1/10, 19/10), (13/5, 1/10, 21/10). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-5) * x 0 + (0) * x 1 + (0) * x 2 < (-2)} ∩ ({x | (-5) * x 0 + (-5) * x 1 + (0) * x 2 < (-1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-5) * x 2 < (1)} ∩ ({x | (0) * x 0 + (-5) * x 1 + (-135) * x 2 < (28)} ∩ ({x | (-95) * x 0 + (0) * x 1 + (100) * x 2 < (-18)} ∩ ({x | (-2560) * x 0 + (-2665) * x 1 + (2835) * x 2 < (76)} ∩ ({x | (-6) * x 0 + (7) * x 1 + (0) * x 2 < (-1)} ∩ ({x | (0) * x 0 + (1) * x 1 + (-24) * x 2 < (5)} ∩ ({x | (-455) * x 0 + (552) * x 1 + (508) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (4)} ∩ ({x | (135) * x 0 + (-35) * x 1 + (0) * x 2 < (547)} ∩ ({x | (95) * x 0 + (0) * x 1 + (70) * x 2 < (394)} ∩ ({x | (2560) * x 0 + (-735) * x 1 + (1925) * x 2 < (10772)} ∩ ({x | (20) * x 0 + (5) * x 1 + (0) * x 2 < (81)} ∩ ({x | (455) * x 0 + (128) * x 1 + (342) * x 2 < (1914)} ∩ ({x | (0) * x 0 + (5) * x 1 + (0) * x 2 < (13)} ∩ ({x | (0) * x 0 + (40) * x 1 + (50) * x 2 < (109)} ∩ ({x | (0) * x 0 + (-10) * x 1 + (0) * x 2 < (29)} ∩ ({x | (0) * x 0 + (-25) * x 1 + (35) * x 2 < (76)} ∩ ({x | (0) * x 0 + (0) * x 1 + (10) * x 2 < (21)})))))))))))))))))))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (-5) (0) (0) (-2)).1 (IsOpen.inter (hs (-5) (-5) (0) (-1)).1 (IsOpen.inter (hs (0) (0) (-5) (1)).1 (IsOpen.inter (hs (0) (-5) (-135) (28)).1 (IsOpen.inter (hs (-95) (0) (100) (-18)).1 (IsOpen.inter (hs (-2560) (-2665) (2835) (76)).1 (IsOpen.inter (hs (-6) (7) (0) (-1)).1 (IsOpen.inter (hs (0) (1) (-24) (5)).1 (IsOpen.inter (hs (-455) (552) (508) (30)).1 (IsOpen.inter (hs (1) (0) (0) (4)).1 (IsOpen.inter (hs (135) (-35) (0) (547)).1 (IsOpen.inter (hs (95) (0) (70) (394)).1 (IsOpen.inter (hs (2560) (-735) (1925) (10772)).1 (IsOpen.inter (hs (20) (5) (0) (81)).1 (IsOpen.inter (hs (455) (128) (342) (1914)).1 (IsOpen.inter (hs (0) (5) (0) (13)).1 (IsOpen.inter (hs (0) (40) (50) (109)).1 (IsOpen.inter (hs (0) (-10) (0) (29)).1 (IsOpen.inter (hs (0) (-25) (35) (76)).1 ((hs (0) (0) (10) (21)).1)))))))))))))))))))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (-5) (0) (0) (-2)).2 (Convex.inter (hs (-5) (-5) (0) (-1)).2 (Convex.inter (hs (0) (0) (-5) (1)).2 (Convex.inter (hs (0) (-5) (-135) (28)).2 (Convex.inter (hs (-95) (0) (100) (-18)).2 (Convex.inter (hs (-2560) (-2665) (2835) (76)).2 (Convex.inter (hs (-6) (7) (0) (-1)).2 (Convex.inter (hs (0) (1) (-24) (5)).2 (Convex.inter (hs (-455) (552) (508) (30)).2 (Convex.inter (hs (1) (0) (0) (4)).2 (Convex.inter (hs (135) (-35) (0) (547)).2 (Convex.inter (hs (95) (0) (70) (394)).2 (Convex.inter (hs (2560) (-735) (1925) (10772)).2 (Convex.inter (hs (20) (5) (0) (81)).2 (Convex.inter (hs (455) (128) (342) (1914)).2 (Convex.inter (hs (0) (5) (0) (13)).2 (Convex.inter (hs (0) (40) (50) (109)).2 (Convex.inter (hs (0) (-10) (0) (29)).2 (Convex.inter (hs (0) (-25) (35) (76)).2 ((hs (0) (0) (10) (21)).2)))))))))))))))))))
/-- The set of neuron 3: the open convex hull of (-25, 30, -30), (-25, 30, 30), (-24, 30, -30), (-24, 30, 30), (30, -25, -30), (30, -25, 30), (30, -24, -30), (30, -24, 30). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (-1) * x 0 + (-1) * x 1 + (0) * x 2 < (-5)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (1) * x 0 + (1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (0) (1) (0) (30)).1 (IsOpen.inter (hs (-1) (-1) (0) (-5)).1 (IsOpen.inter (hs (0) (0) (-1) (30)).1 (IsOpen.inter (hs (0) (0) (1) (30)).1 (IsOpen.inter (hs (1) (1) (0) (6)).1 ((hs (1) (0) (0) (30)).1)))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (0) (1) (0) (30)).2 (Convex.inter (hs (-1) (-1) (0) (-5)).2 (Convex.inter (hs (0) (0) (-1) (30)).2 (Convex.inter (hs (0) (0) (1) (30)).2 (Convex.inter (hs (1) (1) (0) (6)).2 ((hs (1) (0) (0) (30)).2)))))
/-- The set of neuron 4: the open convex hull of (-30, -30, -30), (-30, -30, 0), (-30, 30, -30), (-30, 30, 0), (-29, -30, -30), (-29, 30, -30), (0, -30, 30), (0, 30, 30), (30, -30, 29), (30, -30, 30), (30, 30, 29), (30, 30, 30). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30)} ∩ ({x | (-1) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (-1) * x 2 < (1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (-1) (0) (0) (30)).1 (IsOpen.inter (hs (0) (-1) (0) (30)).1 (IsOpen.inter (hs (0) (0) (-1) (30)).1 (IsOpen.inter (hs (-1) (0) (1) (30)).1 (IsOpen.inter (hs (0) (1) (0) (30)).1 (IsOpen.inter (hs (1) (0) (-1) (1)).1 (IsOpen.inter (hs (0) (0) (1) (30)).1 ((hs (1) (0) (0) (30)).1)))))))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (-1) (0) (0) (30)).2 (Convex.inter (hs (0) (-1) (0) (30)).2 (Convex.inter (hs (0) (0) (-1) (30)).2 (Convex.inter (hs (-1) (0) (1) (30)).2 (Convex.inter (hs (0) (1) (0) (30)).2 (Convex.inter (hs (1) (0) (-1) (1)).2 (Convex.inter (hs (0) (0) (1) (30)).2 ((hs (1) (0) (0) (30)).2)))))))
/-- The set of neuron 5: the open convex hull of (1/2, -1/10, -1/10), (1/2, -1/10, 1/10), (1/2, 1/10, -1/10), (1/2, 1/10, 1/10), (10, -1/10, -1/10), (10, -1/10, 1/10), (10, 1/10, -1/10), (10, 1/10, 1/10). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-2) * x 0 + (0) * x 1 + (0) * x 2 < (-1)} ∩ ({x | (0) * x 0 + (-10) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-10) * x 2 < (1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (10) * x 2 < (1)} ∩ ({x | (0) * x 0 + (10) * x 1 + (0) * x 2 < (1)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (10)})))))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (-2) (0) (0) (-1)).1 (IsOpen.inter (hs (0) (-10) (0) (1)).1 (IsOpen.inter (hs (0) (0) (-10) (1)).1 (IsOpen.inter (hs (0) (0) (10) (1)).1 (IsOpen.inter (hs (0) (10) (0) (1)).1 ((hs (1) (0) (0) (10)).1)))))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (-2) (0) (0) (-1)).2 (Convex.inter (hs (0) (-10) (0) (1)).2 (Convex.inter (hs (0) (0) (-10) (1)).2 (Convex.inter (hs (0) (0) (10) (1)).2 (Convex.inter (hs (0) (10) (0) (1)).2 ((hs (1) (0) (0) (10)).2)))))
/-- The set of neuron 6: the open convex hull of (-30, -39/2, -30), (-30, -39/2, 30), (-30, -19, -30), (-30, -19, 30), (30, 21/2, -30), (30, 21/2, 30), (30, 11, -30), (30, 11, 30). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (30)} ∩ ({x | (1) * x 0 + (-2) * x 1 + (0) * x 2 < (9)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (-1) * x 0 + (2) * x 1 + (0) * x 2 < (-8)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (-1) (0) (0) (30)).1 (IsOpen.inter (hs (1) (-2) (0) (9)).1 (IsOpen.inter (hs (0) (0) (-1) (30)).1 (IsOpen.inter (hs (0) (0) (1) (30)).1 (IsOpen.inter (hs (-1) (2) (0) (-8)).1 ((hs (1) (0) (0) (30)).1)))))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (-1) (0) (0) (30)).2 (Convex.inter (hs (1) (-2) (0) (9)).2 (Convex.inter (hs (0) (0) (-1) (30)).2 (Convex.inter (hs (0) (0) (1) (30)).2 (Convex.inter (hs (-1) (2) (0) (-8)).2 ((hs (1) (0) (0) (30)).2)))))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 3)) := ![S0, S1, S2, S3, S4, S5]
theorem cw0 : ({0, 1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (369 / 100) ∧ x 1 = (141 / 100) ∧ x 2 = (0) :=
    ⟨!₂[(369 / 100), (141 / 100), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw1 : ({0, 1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (41 / 20) ∧ x 1 = (0) ∧ x 2 = (11 / 10) :=
    ⟨!₂[(41 / 20), (0), (11 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw2 : ({0, 1, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (21 / 10) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(21 / 10), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw3 : ({0, 1, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (431 / 125) ∧ x 1 = (-1163 / 500) ∧ x 2 = (0) :=
    ⟨!₂[(431 / 125), (-1163 / 500), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw4 : ({0, 2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (9 / 4) ∧ x 1 = (3) ∧ x 2 = (3 / 2) :=
    ⟨!₂[(9 / 4), (3), (3 / 2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw5 : ({0, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (51 / 10) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(51 / 10), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw6 : ({0, 2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (133 / 20) ∧ x 1 = (-3 / 4) ∧ x 2 = (0) :=
    ⟨!₂[(133 / 20), (-3 / 4), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw7 : ({0, 3, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (9 / 4) ∧ x 1 = (-3) ∧ x 2 = (3 / 2) :=
    ⟨!₂[(9 / 4), (-3), (3 / 2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw8 : ({0, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (81 / 10) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(81 / 10), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw9 : ({1, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (3 / 5) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(3 / 5), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw10 : ({2, 3, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (13 / 2) ∧ x 1 = (-1) ∧ x 2 = (6) :=
    ⟨!₂[(13 / 2), (-1), (6)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw11 : ({0, 1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (21 / 10) ∧ x 1 = (0) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(21 / 10), (0), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw12 : ({0, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (101 / 20) ∧ x 1 = (0) ∧ x 2 = (1 / 10) :=
    ⟨!₂[(101 / 20), (0), (1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw13 : ({0, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit13 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (11 / 4) ∧ x 1 = (0) ∧ x 2 = (2) :=
    ⟨!₂[(11 / 4), (0), (2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw14 : ({0, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit14 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (4) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(4), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw15 : ({0, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit15 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (83 / 10) ∧ x 1 = (1 / 10) ∧ x 2 = (0) :=
    ⟨!₂[(83 / 10), (1 / 10), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw16 : ({1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit16 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1 / 2) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(1 / 2), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw17 : ({1, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit17 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(1), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw18 : ({2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit18 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (51 / 10) ∧ x 2 = (0) :=
    ⟨!₂[(0), (51 / 10), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw19 : ({2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit19 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (13 / 2) ∧ x 1 = (-1) ∧ x 2 = (5) :=
    ⟨!₂[(13 / 2), (-1), (5)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw20 : ({3, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit20 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (-81 / 20) ∧ x 2 = (0) :=
    ⟨!₂[(0), (-81 / 20), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw21 : ({0} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit21 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (4) ∧ x 1 = (0) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(4), (0), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw22 : ({1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit22 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (9 / 10) ∧ x 1 = (0) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(9 / 10), (0), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw23 : ({2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit23 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (51 / 10) ∧ x 1 = (0) ∧ x 2 = (-10) :=
    ⟨!₂[(51 / 10), (0), (-10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw24 : ({3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit24 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(0), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw25 : ({5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit25 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (81 / 10) ∧ x 1 = (0) ∧ x 2 = (-10) :=
    ⟨!₂[(81 / 10), (0), (-10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw26 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  simp [OMA.S_neural_code_six_neurons_triples_7.code]
theorem wit26 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-30) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(-30), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
set_option maxHeartbeats 4000000 in
/-- The neurons whose sets hold a given point always form a codeword. -/
theorem key (x : EuclideanSpace ℝ (Fin 3)) (σ : Finset (Fin 6))
    (h0 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (-2) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (10) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (5) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((-5) * x 0 + (0) * x 1 + (0) * x 2 < (-2) ∧ (-5) * x 0 + (-5) * x 1 + (0) * x 2 < (-1) ∧ (0) * x 0 + (0) * x 1 + (-5) * x 2 < (1) ∧ (0) * x 0 + (-5) * x 1 + (-135) * x 2 < (28) ∧ (-95) * x 0 + (0) * x 1 + (100) * x 2 < (-18) ∧ (-2560) * x 0 + (-2665) * x 1 + (2835) * x 2 < (76) ∧ (-6) * x 0 + (7) * x 1 + (0) * x 2 < (-1) ∧ (0) * x 0 + (1) * x 1 + (-24) * x 2 < (5) ∧ (-455) * x 0 + (552) * x 1 + (508) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (4) ∧ (135) * x 0 + (-35) * x 1 + (0) * x 2 < (547) ∧ (95) * x 0 + (0) * x 1 + (70) * x 2 < (394) ∧ (2560) * x 0 + (-735) * x 1 + (1925) * x 2 < (10772) ∧ (20) * x 0 + (5) * x 1 + (0) * x 2 < (81) ∧ (455) * x 0 + (128) * x 1 + (342) * x 2 < (1914) ∧ (0) * x 0 + (5) * x 1 + (0) * x 2 < (13) ∧ (0) * x 0 + (40) * x 1 + (50) * x 2 < (109) ∧ (0) * x 0 + (-10) * x 1 + (0) * x 2 < (29) ∧ (0) * x 0 + (-25) * x 1 + (35) * x 2 < (76) ∧ (0) * x 0 + (0) * x 1 + (10) * x 2 < (21)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (-1) * x 0 + (-1) * x 1 + (0) * x 2 < (-5) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (1) * x 0 + (1) * x 1 + (0) * x 2 < (6) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30) ∧ (-1) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (-1) * x 2 < (1) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((-2) * x 0 + (0) * x 1 + (0) * x 2 < (-1) ∧ (0) * x 0 + (-10) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (0) * x 1 + (-10) * x 2 < (1) ∧ (0) * x 0 + (0) * x 1 + (10) * x 2 < (1) ∧ (0) * x 0 + (10) * x 1 + (0) * x 2 < (1) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (10)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (30) ∧ (1) * x 0 + (-2) * x 1 + (0) * x 2 < (9) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (-1) * x 0 + (2) * x 1 + (0) * x 2 < (-8) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_triples_7.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5⟩ := h0.mpr m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7, p1_8, p1_9, p1_10, p1_11, p1_12, p1_13, p1_14, p1_15, p1_16, p1_17, p1_18, p1_19⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          exfalso
          linarith only [p1_19, p1_8, p2_1, p3_5]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p1_9, p2_1, p4_4]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_13, p2_1, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw0
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p0_0, p3_5, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_1, p1_12, p3_5, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw1
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_9, p4_1, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw2
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 1, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p2_1, p3_5, p4_3, p4_4]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p2_1, p3_5, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p2_4, p4_1, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p0_0, p3_5, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw13
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw14
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw15
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw21
  · have n0 := (not_congr h0).mpr m0
    simp only [not_and_or, not_lt] at n0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7, p1_8, p1_9, p1_10, p1_11, p1_12, p1_13, p1_14, p1_15, p1_16, p1_17, p1_18, p1_19⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        exfalso
        rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
        · linarith only [n0, p1_15, p2_1]
        · linarith only [n0, p1_17]
        · linarith only [n0, p1_2]
        · linarith only [n0, p1_19]
        · linarith only [n0, p2_0]
        · linarith only [n0, p2_5]
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_9, p4_1, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_19, p1_5, p3_5, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw16
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_9, p4_1, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw17
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p1_17, p5_4]
              · linarith only [n0, p1_17]
              · linarith only [n0, p1_2]
              · linarith only [n0, p1_19]
              · linarith only [n0, p1_15]
              · linarith only [n0, p5_5]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw22
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p2_1, p3_5, p4_3, p4_4]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {2, 3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw18
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
            · linarith only [n0, p2_1, p4_4]
            · linarith only [n0, p4_1]
            · linarith only [n0, p4_2]
            · linarith only [n0, p4_3]
            · linarith only [n0, p2_0]
            · linarith only [n0, p2_5]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw19
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw23
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            rcases n1 with n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1
            · linarith only [n1, p4_0]
            · linarith only [n1, p4_0, p4_1]
            · linarith only [n1, p4_2]
            · linarith only [n1, p4_1, p4_2]
            · linarith only [n1, p4_0, p4_3]
            · linarith only [n1, p4_0, p4_1, p4_3]
            · linarith only [n1, p4_0, p4_4]
            · linarith only [n1, p4_2, p4_4]
            · linarith only [n1, p4_0, p4_3, p4_4]
            · linarith only [n1, p3_5, p4_3]
            · linarith only [n1, p3_5, p4_1, p4_3]
            · linarith only [n1, p3_5, p4_3]
            · linarith only [n1, p3_5, p4_1, p4_3]
            · linarith only [n1, p3_5, p4_3, p4_4]
            · linarith only [n1, p3_5, p4_3, p4_4]
            · linarith only [n1, p4_4]
            · linarith only [n1, p4_3, p4_4]
            · linarith only [n1, p4_1]
            · linarith only [n1, p4_1, p4_3]
            · linarith only [n1, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw20
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw24
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
            · rcases n1 with n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p4_0]
              · linarith only [n1, p4_0, p4_1]
              · linarith only [n1, p4_2]
              · linarith only [n1, p4_1, p4_2]
              · linarith only [n1, p4_0, p4_3]
              · linarith only [n1, p4_0, p4_1, p4_3]
              · linarith only [n1, p4_0, p4_4]
              · linarith only [n1, p4_2, p4_4]
              · linarith only [n1, p4_0, p4_3, p4_4]
              · linarith only [n0, n1]
              · linarith only [n0, n1, p4_1]
              · linarith only [n0, n1, p4_3]
              · linarith only [n0, n1, p4_1, p4_3]
              · linarith only [n0, n1, p4_4]
              · linarith only [n0, n1, p4_3, p4_4]
              · linarith only [n1, p4_4]
              · linarith only [n1, p4_3, p4_4]
              · linarith only [n1, p4_1]
              · linarith only [n1, p4_1, p4_3]
              · linarith only [n1, p4_3]
            · linarith only [n0, p4_1]
            · linarith only [n0, p4_2]
            · linarith only [n0, p4_3]
            · linarith only [n0, p4_4]
            · linarith only [n0, p4_5]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw25
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw26
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_7.main := by
  refine ⟨3, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 3, 4}, {2, 3, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {2, 3}, {2, 5}, {3, 5}, {0}, {1}, {2}, {3}, {5}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_triples_7.code] using hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12, OMA_H_nc.wit13, OMA_H_nc.wit14, OMA_H_nc.wit15, OMA_H_nc.wit16, OMA_H_nc.wit17, OMA_H_nc.wit18, OMA_H_nc.wit19, OMA_H_nc.wit20, OMA_H_nc.wit21, OMA_H_nc.wit22, OMA_H_nc.wit23, OMA_H_nc.wit24, OMA_H_nc.wit25, OMA_H_nc.wit26]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
