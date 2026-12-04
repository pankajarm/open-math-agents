import OMAStatements.S_mo_363008
import Mathlib

namespace W263G

abbrev P2 := EuclideanSpace ℝ (Fin 2)

lemma bisector_sub (C D O A : P2) (hCD : C ≠ D) (hOA : O ≠ A)
    (hC : dist C O = dist C A) (hD : dist D O = dist D A) (x : P2)
    (hx : dist x O = dist x A) : x ∈ line[ℝ, C, D] := by
  have hle : line[ℝ, C, D] ≤ AffineSubspace.perpBisector O A :=
    affineSpan_pair_le_of_mem_of_mem (AffineSubspace.mem_perpBisector_iff_dist_eq.2 hC)
      (AffineSubspace.mem_perpBisector_iff_dist_eq.2 hD)
  have h1 : Module.finrank ℝ (line[ℝ, C, D]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.2 hCD)
  have h2 : Module.finrank ℝ (AffineSubspace.perpBisector O A).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (A -ᵥ O))
    rw [finrank_span_singleton (vsub_ne_zero.2 hOA.symm), finrank_euclideanSpace_fin] at this
    omega
  have heq : line[ℝ, C, D] = AffineSubspace.perpBisector O A := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ ⟨C, left_mem_affineSpan_pair ℝ C D⟩ hle
    exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [h1, h2])
  rw [heq]
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.2 hx

lemma lower (O1 O2 C D : P2) (a : ℝ) (hCD : C ≠ D)
    (huniq : ∃! p, p ∈ line[ℝ, C, D] ∧ dist p O1 + dist p O2 = 2 * a) (q : P2)
    (hq : q ∈ line[ℝ, C, D]) : 2 * a ≤ dist q O1 + dist q O2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t0, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hq
  set φ : ℝ → ℝ := fun t => dist (AffineMap.lineMap C D t) O1 + dist (AffineMap.lineMap C D t) O2
    with hφ
  have hcont : Continuous φ := by
    have : Continuous fun t : ℝ => AffineMap.lineMap C D t := AffineMap.lineMap_continuous
    fun_prop
  have hdpos : 0 < dist C D := dist_pos.2 hCD
  have h2a : 0 ≤ 2 * a := le_trans (by positivity) hlt.le
  set T : ℝ := |t0| + (2 * a + dist C O1 + 1) / dist C D with hT
  have hTpos : 0 ≤ (2 * a + dist C O1 + 1) / dist C D := by positivity
  have hbig : ∀ s : ℝ, |s| = T → 2 * a ≤ φ s := by
    intro s hs
    have e1 : dist (AffineMap.lineMap C D s) C = |s| * dist C D := by
      rw [dist_lineMap_left, Real.norm_eq_abs]
    have tri := dist_triangle (AffineMap.lineMap C D s) O1 C
    have hTD : T * dist C D ≥ 2 * a + dist C O1 + 1 := by
      rw [hT, add_mul, div_mul_cancel₀ _ hdpos.ne']
      nlinarith [abs_nonneg t0]
    have := dist_nonneg (x := AffineMap.lineMap C D s) (y := O2)
    simp only [hφ]
    rw [dist_comm O1 C] at tri
    rw [hs] at e1
    linarith
  have hT0 : t0 ≤ T := le_trans (le_abs_self t0) (by linarith)
  have hT1 : -T ≤ t0 := by have := neg_abs_le t0; linarith
  obtain ⟨t1, ⟨ht1a, ht1b⟩, ht1⟩ := intermediate_value_Icc hT0 hcont.continuousOn
    ⟨hlt.le, hbig T (abs_of_nonneg (by positivity))⟩
  obtain ⟨t2, ⟨ht2a, ht2b⟩, ht2⟩ := intermediate_value_Icc' hT1 hcont.continuousOn
    ⟨hlt.le, hbig (-T) (by rw [abs_neg]; exact abs_of_nonneg (by positivity))⟩
  have hne1 : t1 ≠ t0 := by rintro rfl; simp only [hφ] at ht1; linarith
  have hne2 : t2 ≠ t0 := by rintro rfl; simp only [hφ] at ht2; linarith
  have := huniq.unique ⟨AffineMap.lineMap_mem_affineSpan_pair t1 C D, ht1⟩
    ⟨AffineMap.lineMap_mem_affineSpan_pair t2 C D, ht2⟩
  have := AffineMap.lineMap_injective ℝ hCD this
  have : t2 < t1 := lt_of_lt_of_le (lt_of_le_of_ne ht2b hne2) (le_of_lt (lt_of_le_of_ne ht1a (Ne.symm hne1)))
  linarith

lemma seg (X Y : P2) (f : P2 → ℝ) (hf : Continuous f) (hX : f X ≤ 0) (hY : 0 ≤ f Y) :
    ∃ q, f q = 0 ∧ dist q X + dist q Y = dist X Y := by
  have hc : Continuous fun t : ℝ => f (AffineMap.lineMap X Y t) :=
    hf.comp AffineMap.lineMap_continuous
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (by simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]; exact ⟨hX, hY⟩)
  refine ⟨_, ht, ?_⟩
  rw [dist_lineMap_left, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h0, abs_of_nonneg (by linarith)]
  ring

lemma key (O1 O2 C D A : P2) (a : ℝ) (hlt : dist O1 O2 < 2 * a) (hCD : C ≠ D)
    (huniq : ∃! p, p ∈ line[ℝ, C, D] ∧ dist p O1 + dist p O2 = 2 * a)
    (hA : A ≠ O1 ∧ dist C A = dist C O1 ∧ dist D A = dist D O1) : dist A O2 = 2 * a := by
  obtain ⟨hAO, hC, hD⟩ := hA
  have hbis := bisector_sub C D O1 A hCD hAO.symm hC.symm hD.symm
  have hlow := lower O1 O2 C D a hCD huniq
  obtain ⟨p, ⟨hpL, hp⟩, -⟩ := huniq
  have hpA : dist p O1 = dist p A := by
    have hle : line[ℝ, C, D] ≤ AffineSubspace.perpBisector O1 A :=
      affineSpan_pair_le_of_mem_of_mem (AffineSubspace.mem_perpBisector_iff_dist_eq.2 hC.symm)
        (AffineSubspace.mem_perpBisector_iff_dist_eq.2 hD.symm)
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.1 (hle hpL)
  apply le_antisymm
  · have := dist_triangle A p O2
    rw [dist_comm A p, ← hpA] at this
    linarith
  · by_contra hcon
    push Not at hcon
    have hfc : Continuous fun x : P2 => dist x O1 - dist x A := by fun_prop
    by_cases hs : dist O2 O1 - dist O2 A ≤ 0
    · obtain ⟨q, hq0, hqd⟩ := seg O2 A (fun x => dist x O1 - dist x A) hfc hs
        (by simp)
      have hqL := hbis q (by linarith)
      have := hlow q hqL
      have : dist q O1 = dist q A := by linarith
      rw [dist_comm O2 A] at hqd
      linarith
    · push Not at hs
      obtain ⟨q, hq0, hqd⟩ := seg O1 O2 (fun x => dist x O1 - dist x A) hfc
        (by simp) hs.le
      have hqL := hbis q (by linarith)
      have := hlow q hqL
      linarith

end W263G

theorem OMA.solution : type_of% @OMA.S_mo_363008.main := by
  intro O₁ O₂ a C A B hlt hC hU hA hB
  refine ⟨O₂, O₁, 2 * a, fun i => ⟨?_, ?_⟩⟩
  · exact W263G.key O₁ O₂ (C i) (C (i + 1)) (A i) a hlt (hC i) (hU i) (hA i)
  · refine W263G.key O₂ O₁ (C i) (C (i + 1)) (B i) a (by rwa [dist_comm]) (hC i) ?_ (hB i)
    simpa only [add_comm] using hU i
