import OMAStatements.S_mo_74895_c2
import Mathlib

namespace W74895

open OMA.S_mo_74895_c2

lemma zero_mem : (0 : C(ℂ, ℂ)) ∈ conformalStructures := by
  refine ⟨?_, fun z => ?_⟩
  · have h : ((0 : C(ℂ, ℂ)) : ℂ → ℂ) = fun _ => (0 : ℂ) := rfl
    rw [h]
    exact contDiff_const
  · simp

lemma scale_mem (t : unitInterval) (f : conformalStructures) :
    (1 - (t : ℝ)) • (f : C(ℂ, ℂ)) ∈ conformalStructures := by
  obtain ⟨f, hs, hb⟩ := f
  have h0 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have h1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  refine ⟨?_, fun z => ?_⟩
  · have : (((1 - (t : ℝ)) • f : C(ℂ, ℂ)) : ℂ → ℂ) = fun z => (1 - (t : ℝ)) • f z := rfl
    rw [this]
    exact (contDiff_const (c := (1 - (t : ℝ)))).smul hs
  · have e : ((1 - (t : ℝ)) • f : C(ℂ, ℂ)) z = (1 - (t : ℝ)) • f z := rfl
    rw [e, norm_smul, Real.norm_of_nonneg h0]
    calc (1 - (t : ℝ)) * ‖f z‖ ≤ 1 * ‖f z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by simpa using hb z

noncomputable def H : unitInterval × conformalStructures → conformalStructures :=
  fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : C(ℂ, ℂ)), scale_mem p.1 p.2⟩

lemma H_cont : Continuous H := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  have : Function.uncurry (fun (p : unitInterval × conformalStructures) (z : ℂ) =>
      ((1 - (p.1 : ℝ)) • (p.2 : C(ℂ, ℂ))) z) =
      fun q : (unitInterval × conformalStructures) × ℂ =>
        (1 - (q.1.1 : ℝ)) • (q.1.2 : C(ℂ, ℂ)) q.2 := by
    funext q; rfl
  rw [this]
  refine Continuous.smul (f := fun q : (unitInterval × conformalStructures) × ℂ => 1 - (q.1.1 : ℝ))
    (g := fun q : (unitInterval × conformalStructures) × ℂ => (q.1.2 : C(ℂ, ℂ)) q.2) ?_ ?_
  · exact continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  · exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

end W74895

open W74895 in
theorem OMA.solution : type_of% @OMA.S_mo_74895_c2.main := by
  have : Nonempty OMA.S_mo_74895_c2.conformalStructures := ⟨⟨0, zero_mem⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨0, zero_mem⟩, ⟨?_⟩⟩
  refine
    { toFun := H
      continuous_toFun := H_cont
      map_zero_left := fun f => ?_
      map_one_left := fun f => ?_ }
  · apply Subtype.ext
    show (1 - ((0 : unitInterval) : ℝ)) • (f : C(ℂ, ℂ)) = f
    simp
  · apply Subtype.ext
    show (1 - ((1 : unitInterval) : ℝ)) • (f : C(ℂ, ℂ)) = 0
    simp only [Set.Icc.coe_one, sub_self]
    ext z
    show (0 : ℝ) • (f : C(ℂ, ℂ)) z = 0
    exact zero_smul ℝ _
