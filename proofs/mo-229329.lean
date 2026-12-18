import OMAStatements.S_mo_229329

open OMA.S_mo_229329
open scoped unitInterval ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  refine ⟨?_, ?_⟩
  · intro m d diffusion x W t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n q hq0 hqn
      rw [← map_sum, Finset.sum_range_sub (fun i => W (q i)) n, hq0, hqn]
      rfl
    · exact hasFDerivAt_const x W
    · exact hasFDerivAt_id x
    · have h := (hasFDerivAt_const x W).add (((diffusion x).comp (increment t)).hasFDerivAt (x := W))
      simpa [picardOne] using h
    · intro diffusion' hdiff
      have h1 : HasFDerivAt (fun y => diffusion y (increment t W))
          ((ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).comp diffusion') x :=
        (ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).hasFDerivAt.comp x hdiff
      exact (hasFDerivAt_id x).add h1
  · let diff0 : Vec 0 → Diffusion 0 0 := fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 0)
    let H : Path 0 := ⟨fun s _ => (s : ℝ), continuous_pi fun _ => continuous_subtype_val⟩
    refine ⟨diff0, H, contDiff_const, ?_, ?_, ?_⟩
    · refine ⟨2, by norm_num, fun x => ?_⟩
      have hnorm : ‖diff0 x‖ ≤ 2 := by
        dsimp only [diff0]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hid : ‖ContinuousLinearMap.id ℝ (Vec 0)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        linarith
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      linarith
    · intro s
      rw [intervalIntegral.integral_const, sub_zero]
      ext i
      simp [H]
    · intro x W
      have hd : HasFDerivAt (picardOne diff0 1 x) ((diff0 x).comp (increment 1)) W := by
        have h := (hasFDerivAt_const x W).add (((diff0 x).comp (increment 1)).hasFDerivAt (x := W))
        simpa [picardOne] using h
      rw [hd.fderiv]
      intro heq
      have h0 := congr_fun heq 0
      simp [diff0, increment, H] at h0
