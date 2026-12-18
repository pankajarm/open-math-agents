import OMAStatements.S_mo_486469

open OMA.S_mo_486469

private lemma jpss_twist_shift (J : RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
    (π : J.Rep n) (σ : J.Rep m) (χ : J.Char) (ψ : J.AddChar) :
    J.gamma s (J.twist π χ) σ ψ = J.gamma s π (J.twist σ χ) ψ := by
  obtain ⟨W₁, W', hnz⟩ := J.exists_nonzero_zeta s (J.twist π χ) σ
  obtain ⟨W, rfl⟩ := J.twistWhit_surj χ W₁
  have h1 := J.func_eq s (J.twist π χ) σ ψ (J.twistWhit χ W) W'
  have h2 := J.func_eq s π (J.twist σ χ) ψ W (J.twistWhit χ W')
  rw [J.dualZeta_twist_shift s π σ χ W W', J.zeta_twist_shift s π σ χ W W'] at h1
  have hnz' : J.zeta s W (J.twistWhit χ W') ≠ J.zero := by
    rwa [← J.zeta_twist_shift s π σ χ W W']
  exact J.mul_right_cancel _ _ _ hnz' (h1.symm.trans h2)

theorem OMA.solution : type_of% @OMA.S_mo_486469.main := by
  refine ⟨fun J _ _ s π σ χ ψ => jpss_twist_shift J s π σ χ ψ, ?_, ?_⟩
  · intro L n m s π σ χ ψ
    have hiso : L.WDIso (L.tensor (L.llc (L.twist π χ)) (L.llc σ))
        (L.tensor (L.llc π) (L.llc (L.twist σ χ))) := by
      have h1 := L.tensor_congr (L.llc_twist π χ) (L.iso_refl (L.llc σ))
      have h2 := L.tensor_assoc (L.llc π) (L.charWD χ) (L.llc σ)
      have h3 := L.tensor_congr (L.iso_refl (L.llc π)) (L.tensor_comm (L.charWD χ) (L.llc σ))
      have h4 := L.tensor_congr (L.iso_refl (L.llc π)) (L.iso_symm (L.llc_twist σ χ))
      exact L.iso_trans h1 (L.iso_trans h2 (L.iso_trans h3 h4))
    have hiso_dual : L.WDIso (L.tensor (L.llc (L.dual (L.twist π χ))) (L.llc (L.dual σ)))
        (L.tensor (L.llc (L.dual π)) (L.llc (L.dual (L.twist σ χ)))) := by
      have h1 := L.tensor_congr (L.llc_dual_twist π χ) (L.llc_dual σ)
      have h2 := L.tensor_assoc (L.wdDual (L.llc π)) (L.charWD (L.charInv χ)) (L.wdDual (L.llc σ))
      have h3 := L.tensor_congr (L.iso_refl (L.wdDual (L.llc π)))
        (L.tensor_comm (L.charWD (L.charInv χ)) (L.wdDual (L.llc σ)))
      have h4 := L.tensor_congr (L.iso_symm (L.llc_dual π)) (L.iso_symm (L.llc_dual_twist σ χ))
      exact L.iso_trans h1 (L.iso_trans h2 (L.iso_trans h3 h4))
    have hL : L.L s (L.twist π χ) σ = L.L s π (L.twist σ χ) := by
      rw [L.L_eq, L.L_eq]
      exact L.L_wd_iso s hiso
    have hL_dual : L.L (L.oneMinus s) (L.dual (L.twist π χ)) (L.dual σ) =
        L.L (L.oneMinus s) (L.dual π) (L.dual (L.twist σ χ)) := by
      rw [L.L_eq, L.L_eq]
      exact L.L_wd_iso (L.oneMinus s) hiso_dual
    have heps : L.eps s (L.twist π χ) σ ψ = L.eps s π (L.twist σ χ) ψ := by
      rw [L.eps_eq, L.eps_eq]
      exact L.eps_wd_iso s ψ hiso
    refine ⟨hL, heps, ?_⟩
    rw [L.gamma_def, L.gamma_def, heps, hL_dual, hL]
  · intro J n m s π σ χ₁ χ₂ ψ
    have hdouble : J.gamma s (J.twist π χ₁) (J.twist σ χ₂) ψ =
        J.gamma s (J.twist π (J.charMul χ₁ χ₂)) σ ψ := by
      rw [← jpss_twist_shift J s (J.twist π χ₁) σ χ₂ ψ, J.twist_mul]
    refine ⟨hdouble, ?_⟩
    rw [← jpss_twist_shift J s (J.twist π χ₁) σ (J.charInv χ₁) ψ, J.twist_mul,
      J.charMul_inv_right, J.twist_one]
