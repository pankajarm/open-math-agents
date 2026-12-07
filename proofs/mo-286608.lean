import OMAStatements.S_mo_286608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  have hzero : ∀ x : Fin (n + 1) → ℂ, OMA.S_mo_286608.Flat x → x 0 = 0 → x = 0 := by
    intro x hx h0
    funext j
    have := hx j 0
    rw [h0, norm_zero] at this
    simpa using this
  constructor
  · intro H
    obtain ⟨i, hi⟩ : t ∈ Set.range hA.eigenvalues := ht.elim (fun h => h.1) (fun h => h.1)
    set u : Fin (n + 1) → ℂ := ⇑(hA.eigenvectorBasis i) with hu_def
    have hu : Matrix.mulVec A u = (t : ℂ) • u := by
      rw [hu_def, hA.mulVec_eigenvectorBasis i, hi]
      funext j
      simp [Complex.real_smul]
    have hu0 : u ≠ 0 := by
      intro h
      apply hA.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      simpa using congrFun h j
    have hflat := H u hu0 hu
    have hu00 : u 0 ≠ 0 := fun h => hu0 (hzero u hflat h)
    refine ⟨(u 0)⁻¹ • u, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hu, smul_comm]
    · simp [hu00]
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [hflat j 0]
      field_simp [norm_ne_zero_iff.mpr hu00]
    · intro w hw hw0
      by_contra hne
      have hd : w - (u 0)⁻¹ • u ≠ 0 := sub_ne_zero.mpr hne
      apply hd
      apply hzero
      · apply H _ hd
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hw, smul_sub, smul_comm]
      · simp [hw0, hu00]
  · rintro ⟨v, hv, hv0, hvn, huniq⟩ x hx hxe
    by_cases hx0 : x 0 = 0
    · exfalso
      have h := huniq (v + x) (by rw [Matrix.mulVec_add, hv, hxe, smul_add]) (by simp [hv0, hx0])
      apply hx
      simpa using h
    · have h := huniq ((x 0)⁻¹ • x) (by rw [Matrix.mulVec_smul, hxe, smul_comm])
        (by simp [hx0])
      have hxv : x = x 0 • v := by
        rw [← h, smul_smul, mul_inv_cancel₀ hx0, one_smul]
      intro j k
      rw [hxv]
      simp [hvn]
