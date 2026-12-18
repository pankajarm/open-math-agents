import OMAStatements.S_mo_61568

open OMA.S_mo_61568

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61568.main) := by
  intro hmain
  let ρ : Representation ℂ (Multiplicative ℤ) ℂ :=
    { toFun := fun g => ((2 : ℂ) ^ (Multiplicative.toAdd g)) • LinearMap.id
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun g h => LinearMap.ext fun x => by
        simp only [toAdd_mul, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          smul_eq_mul, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
        ring }
  have hirr : ρ.IsIrreducible := by
    have hnt : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun h => by
        have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation ρ) := trivial
        rw [← h] at h1
        exact one_ne_zero h1⟩⟩
    exact
      { eq_bot_or_eq_top := fun W => by
          by_cases h0 : ∀ x ∈ W, x = 0
          · left
            ext x
            exact ⟨fun hx => h0 x hx, fun hx => by rw [hx]; exact W.toSubmodule.zero_mem⟩
          · right
            push Not at h0
            obtain ⟨x, hxW, hx0⟩ := h0
            ext y
            refine ⟨fun _ => trivial, fun _ => ?_⟩
            have hsmul : (y * x⁻¹) • x ∈ W.toSubmodule := W.toSubmodule.smul_mem (y * x⁻¹) hxW
            simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using hsmul }
  obtain ⟨k, hk, v, f, hfv, hv_inv, _⟩ := hmain (Multiplicative ℤ) ℂ ρ hirr
  have hact : tensorPowerAction ρ k (Multiplicative.ofAdd (1 : ℤ)) v = ((2 : ℂ) ^ k) • v := by
    have hfun : tensorPowerAction ρ k (Multiplicative.ofAdd (1 : ℤ)) =
        ((2 : ℂ) ^ k) • LinearMap.id := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro m
      simp only [tensorPowerAction, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.smul_apply, LinearMap.id_apply]
      have hρ1 : ∀ i : Fin k, ρ (Multiplicative.ofAdd (1 : ℤ)) (m i) = (2 : ℂ) • m i := by
        intro i
        simp [ρ]
      simp_rw [hρ1, MultilinearMap.map_smul_univ]
      simp
    rw [hfun]
    simp
  have hv_fix := hv_inv (Multiplicative.ofAdd (1 : ℤ))
  rw [hact] at hv_fix
  have hsub : ((2 : ℂ) ^ k - 1) • v = 0 := by
    rw [sub_smul, one_smul, hv_fix, sub_self]
  have hne : (2 : ℂ) ^ k - 1 ≠ 0 := by
    intro h0
    have h2k : (2 : ℂ) ^ k = 1 := sub_eq_zero.mp h0
    have hnorm := congrArg (fun z : ℂ => ‖z‖) h2k
    simp only [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
    have hge : (2 : ℝ) ^ k ≥ 2 ^ 3 := by
      gcongr
      · norm_num
      · omega
    norm_num at hge
    linarith
  have hv0 : v = 0 := (smul_eq_zero.mp hsub).resolve_left hne
  rw [hv0, map_zero] at hfv
  exact zero_ne_one hfv
