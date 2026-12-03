import OMAStatements.S_arxiv_2608_09327

open OMA.S_arxiv_2608_09327

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hconc : ConcaveOn ℝ Set.univ (margin (d := d)) := by
    refine ⟨convex_univ, fun U _ V _ a b ha hb hab => ?_⟩
    unfold margin
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    have htri : ‖a • U.1 + b • V.1‖ ≤ a * ‖U.1‖ + b * ‖V.1‖ := by
      calc ‖a • U.1 + b • V.1‖ ≤ ‖a • U.1‖ + ‖b • V.1‖ := norm_add_le _ _
        _ = |a| * ‖U.1‖ + |b| * ‖V.1‖ := by simp [norm_smul]
        _ = a * ‖U.1‖ + b * ‖V.1‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hopen : IsOpen (admissible d) := by
    have h1 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.1 0} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin (d + 1))).continuous.comp continuous_fst)
    have h2 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < margin U} :=
      isOpen_lt continuous_const (continuous_snd.sub continuous_fst.norm)
    exact h1.inter h2
  have hconv : Convex ℝ (admissible d) := by
    intro U hU V hV a b ha hb hab
    rcases hU with ⟨hU1, hU2⟩
    rcases hV with ⟨hV1, hV2⟩
    have hmargin := hconc.2 (Set.mem_univ U) (Set.mem_univ V) ha hb hab
    simp only [smul_eq_mul] at hmargin
    have hpos : 0 < a * U.1 0 + b * V.1 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith
    have hpos_m : 0 < a * margin U + b * margin V := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith
    refine ⟨?_, lt_of_lt_of_le hpos_m hmargin⟩
    simpa [PiLp.add_apply, PiLp.smul_apply] using hpos
  exact ⟨hconc, hopen, hconv⟩
