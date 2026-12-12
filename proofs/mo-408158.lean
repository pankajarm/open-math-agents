import OMAStatements.S_mo_408158
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open OMA.S_mo_408158

namespace OMA.X180w5C

theorem shift_apply (a : ℝ) (x : PathR) (r : Time) : shift a x r = x r + a := by
  simp [shift]

theorem shift_neg_shift (a : ℝ) (x : PathR) : shift (-a) (shift a x) = x := by
  ext r; simp [shift_apply]

theorem shift_shift_neg (a : ℝ) (x : PathR) : shift a (shift (-a) x) = x := by
  ext r; simp [shift_apply]

theorem shift_cont (a : ℝ) : Continuous (shift a) := continuous_id.add continuous_const

theorem shift_meas (a : ℝ) : Measurable (shift a) := (shift_cont a).measurable

noncomputable def shiftHomeo (a : ℝ) : PathR ≃ₜ PathR where
  toFun := shift a
  invFun := shift (-a)
  left_inv x := shift_neg_shift a x
  right_inv x := shift_shift_neg a x
  continuous_toFun := shift_cont a
  continuous_invFun := shift_cont (-a)

noncomputable def shiftME (a : ℝ) : PathR ≃ᵐ PathR := (shiftHomeo a).toMeasurableEquiv

theorem shiftME_coe (a : ℝ) : ⇑(shiftME a) = shift a := rfl

theorem shift_emb (a : ℝ) : MeasurableEmbedding (shift a) := by
  rw [← shiftME_coe]; exact (shiftME a).measurableEmbedding

theorem orbit_toMeasure (P : Law) (a : ℝ) :
    (orbit P a).toMeasure = Measure.map (shift a) P.toMeasure := rfl

theorem inc_shift (s t : Time) (a : ℝ) (x : PathR) : inc s t (shift a x) = inc s t x := by
  simp [inc, shift_apply]

theorem orbit_orbit (P : Law) (a : ℝ) : orbit (orbit P a) (-a) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [orbit_toMeasure, orbit_toMeasure, Measure.map_map (shift_meas _) (shift_meas _)]
  have : shift (-a) ∘ shift a = id := by funext x; exact shift_neg_shift a x
  rw [this, Measure.map_id]

theorem elem_shift {F : Info} {W : PathR → PathR} {t : Time} {H : Time → PathR → ℝ}
    {J : PathR → ℝ} (h : Elementary F W t H J) (a : ℝ) :
    Elementary (fun s => (F s).comap (shift (-a))) (fun x => W (shift (-a) x)) t
      (fun r x => H r (shift (-a) x)) (fun x => J (shift (-a) x)) := by
  induction h with
  | rect s u hs hu A hA c =>
    have := Elementary.rect (F := fun s => (F s).comap (shift (-a)))
      (W := fun x => W (shift (-a) x)) (t := t) s u hs hu (shift (-a) ⁻¹' A)
      (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩) c
    convert this using 1
    · funext r x
      rfl
    · funext x
      rfl
  | add _ _ ih1 ih2 => exact Elementary.add ih1 ih2

theorem diff_shift (P : Law) (a : ℝ) (hP : P ∈ diffusions) : orbit P a ∈ diffusions := by
  obtain ⟨F, W, σ, hmono, hle, ⟨hSM1, hSM2⟩, ⟨hWm, hWt, hW0, hWi⟩, hσ, hIto⟩ := hP
  have emb := shift_emb a
  refine ⟨fun s => (F s).comap (shift (-a)), fun x => W (shift (-a) x),
    fun p => σ (p.1, p.2 - a), fun s t hst => MeasurableSpace.comap_mono (hmono hst), ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t S hS
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    exact shift_meas (-a) (hle t B hB)
  · intro t
    refine ⟨?_, ?_⟩
    · have h1 : Measurable[(F t).comap (shift (-a))] (fun x : PathR => shift (-a) x t) :=
        (hSM1 t).1.comp (comap_measurable _)
      have h2 := h1.add_const a
      convert h2 using 1
      funext x; simp [shift_apply]
    · rw [orbit_toMeasure, emb.memLp_map_measure_iff]
      have : ((fun x : PathR => x t) ∘ shift a) = fun x => x t + a := by
        funext x; simp [shift_apply]
      rw [this]
      exact (hSM1 t).2.add (memLp_const a)
  · intro s t hst A hA
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    rw [orbit_toMeasure, emb.integral_map]
    have : (fun x => (shift (-a) ⁻¹' B).indicator (inc s t) (shift a x)) =
        fun x => B.indicator (inc s t) x := by
      funext x
      unfold Set.indicator
      simp only [inc_shift]
      have hiff : (shift a x ∈ shift (-a) ⁻¹' B) ↔ x ∈ B := by
        rw [Set.mem_preimage, shift_neg_shift]
      by_cases hx : x ∈ B
      · rw [if_pos (hiff.mpr hx), if_pos hx]
      · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx]
    rw [this]
    exact hSM2 s t hst B hB
  · exact hWm.comp (shift_meas _)
  · intro t
    exact (hWt t).comp (comap_measurable _)
  · rw [orbit_toMeasure, emb.map_apply]
    convert hW0 using 2
    ext x; simp [shift_neg_shift]
  · intro s t hst A hA B hB
    obtain ⟨A0, hA0, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    rw [orbit_toMeasure, emb.map_apply, emb.map_apply]
    have e1 : shift a ⁻¹' (shift (-a) ⁻¹' A0 ∩
        (inc s t ∘ fun x => W (shift (-a) x)) ⁻¹' B) = A0 ∩ (inc s t ∘ W) ⁻¹' B := by
      ext x; simp [shift_neg_shift]
    have e2 : shift a ⁻¹' (shift (-a) ⁻¹' A0) = A0 := by
      ext x; simp [shift_neg_shift]
    rw [e1, e2]
    exact hWi s t hst A0 hA0 B hB
  · exact hσ.comp (by fun_prop)
  · intro t ε hε
    obtain ⟨H, J, hE, h1, h2⟩ := hIto t ε hε
    refine ⟨fun r x => H r (shift (-a) x), fun x => J (shift (-a) x), elem_shift hE a, ?_, ?_⟩
    · have key : ∀ r : Time, (∫⁻ x, ENNReal.ofReal (((fun p : Time × ℝ => σ (p.1, p.2 - a)) (r, x r)
          - H r (shift (-a) x)) ^ 2) ∂(orbit P a).toMeasure) =
          ∫⁻ x, ENNReal.ofReal ((σ (r, x r) - H r x) ^ 2) ∂P.toMeasure := by
        intro r
        rw [orbit_toMeasure, emb.lintegral_map]
        congr 1
        funext x
        simp [shift_apply, shift_neg_shift]
      simp only [key]
      exact h1
    · rw [orbit_toMeasure, emb.lintegral_map]
      convert h2 using 3
      simp [inc_shift, shift_neg_shift]

theorem diff_iff (P : Law) (a : ℝ) : orbit P a ∈ diffusions ↔ P ∈ diffusions := by
  constructor
  · intro h
    have := diff_shift _ (-a) h
    rwa [orbit_orbit] at this
  · exact diff_shift P a

noncomputable def P0 : Law := ⟨Measure.dirac 0, inferInstance⟩

theorem orbit_P0 (a : ℝ) (h : orbit P0 a = P0) : a = 0 := by
  have h1 : (orbit P0 a).toMeasure {0} = P0.toMeasure {0} := by rw [h]
  rw [orbit_toMeasure, (shift_emb a).map_apply] at h1
  change Measure.dirac (0 : PathR) _ = Measure.dirac (0 : PathR) _ at h1
  rw [Measure.dirac_apply, Measure.dirac_apply] at h1
  by_contra ha
  have hne : shift a 0 ≠ 0 := by
    intro h0
    have := congrArg (fun x : PathR => x ⟨0, by simp⟩) h0
    simp [shift_apply] at this
    exact ha this
  simp [hne] at h1

end OMA.X180w5C

open OMA.X180w5C in
theorem OMA.solution : type_of% @OMA.S_mo_408158.main := by
  refine ⟨?_, fun P a => diff_iff P a, ⟨P0, ?_⟩⟩
  · rw [← @isOpen_compl_iff]
    rw [orbitTopology, isOpen_iSup_iff]
    intro Q
    rw [isOpen_coinduced]
    by_cases hQ : Q ∈ diffusions
    · have : orbit Q ⁻¹' diffusionsᶜ = ∅ := by
        ext a; simp [diff_iff, hQ]
      rw [this]; exact isOpen_empty
    · have : orbit Q ⁻¹' diffusionsᶜ = univ := by
        ext a; simp [diff_iff, hQ]
      rw [this]; exact isOpen_univ
  · intro hopen
    rw [orbitTopology, isOpen_iSup_iff] at hopen
    have h := hopen P0
    rw [isOpen_coinduced] at h
    have : orbit P0 ⁻¹' {P0} = {0} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · exact orbit_P0 a
      · rintro rfl
        apply ProbabilityMeasure.toMeasure_injective
        rw [orbit_toMeasure]
        have : shift 0 = id := by funext x; ext r; simp [shift_apply]
        rw [this, Measure.map_id]
    rw [this] at h
    exact not_isOpen_singleton (0 : ℝ) h
