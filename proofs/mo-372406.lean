import OMAStatements.S_mo_372406
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_372406.main := by
  refine ⟨fun z => (2 : ℕ) • z,
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap, ?_, ?_⟩
  · intro a b hab
    have key : ∀ y : ℝ, |y| ≤ 1 / 2 → ‖(y : AddCircle (1 : ℝ))‖ = |y| := fun y hy =>
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hy)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← AddCircle.coe_sub, ← AddCircle.coe_nsmul,
      key, key]
    · rw [nsmul_eq_mul, Nat.cast_ofNat, abs_mul]; norm_num
    · linarith
    · rw [nsmul_eq_mul, Nat.cast_ofNat, abs_mul]; norm_num; linarith
  · intro x γ hγ hf heq
    let h : unitInterval → AddCircle (1 : ℝ) := fun t => γ t - γ 0 - (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
    have hc : Continuous h := by
      have : Continuous (fun t : unitInterval => (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))) :=
        (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.div_const 2)
      exact (hγ.sub continuous_const).sub this
    have hT : Set.MapsTo h Set.univ {u : AddCircle (1 : ℝ) | (2 : ℕ) • u = 0} := by
      intro t _
      simp only [Set.mem_ofPred_eq, h, smul_sub, hf]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      have e : (((2 : ℕ) : ℝ) * ((t : ℝ) / 2)) = (t : ℝ) := by push_cast; ring
      rw [e]
      simp only [Set.Icc.coe_zero, AddCircle.coe_zero, add_zero]
      abel
    have hd := (AddCircle.finite_torsion (1 : ℝ) (n := 2) (by norm_num)).isDiscrete
    have h01 := isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn hT
      (x := 0) (y := 1) trivial trivial
    simp only [h, Set.Icc.coe_zero, Set.Icc.coe_one, sub_self, zero_div, AddCircle.coe_zero,
      heq] at h01
    have h2 := congrArg (fun z : AddCircle (1 : ℝ) => ‖z‖) h01
    simp only [norm_zero, zero_sub, norm_neg] at h2
    rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero |>.2 (by norm_num)] at h2
    norm_num at h2
