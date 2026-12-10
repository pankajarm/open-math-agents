import OMAStatements.S_mo_392414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392414.main := by
  intro E F _ _ _ _ _ _ D hD sV tV hsV htV
  obtain ⟨g, hg⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
  have hDg : ∀ y, D (g y) = y := fun y => by simpa using LinearMap.congr_fun hg y
  let bF := Module.finBasis ℝ F
  let bK := Module.finBasis ℝ D.ker
  let Φ : (F × D.ker) →ₗ[ℝ] E := g.coprod D.ker.subtype
  have hΦ : ∀ p : F × D.ker, Φ p = g p.1 + (p.2 : E) := fun p => by simp [Φ]
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hΦ] at hp
    have h1 : p.1 = 0 := by
      have := congrArg D hp
      rw [map_add, hDg, LinearMap.mem_ker.1 p.2.2, map_zero, add_zero] at this
      exact this
    have h2 : (p.2 : E) = 0 := by rw [h1, map_zero, zero_add] at hp; exact hp
    exact Prod.ext h1 (Subtype.ext h2)
  have hΦsurj : Function.Surjective Φ := by
    intro x
    refine ⟨(D x, ⟨x - g (D x), by simp [LinearMap.mem_ker, hDg]⟩), ?_⟩
    rw [hΦ]; simp
  obtain ⟨eΦ, heΦ⟩ : ∃ e : (F × D.ker) ≃ₗ[ℝ] E, ∀ p, e p = g p.1 + (p.2 : E) :=
    ⟨LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩, fun p => hΦ p⟩
  have hs1 : ∀ y, (eΦ.symm y).1 = D y := by
    intro y
    conv_rhs => rw [← eΦ.apply_symm_apply y]
    rw [heΦ, map_add, hDg, LinearMap.mem_ker.1 (eΦ.symm y).2.2, add_zero]
  have hs2 : ∀ k : D.ker, (eΦ.symm (k : E)) = (0, k) := by
    intro k
    rw [LinearEquiv.symm_apply_eq, heΦ]
    simp
  let eE : Module.Basis (Fin (Module.finrank ℝ F) ⊕ Fin (Module.finrank ℝ D.ker)) ℝ E :=
    (bF.prod bK).map eΦ
  have key : ∀ (v : Fin (Module.finrank ℝ F) → E) (w : Fin (Module.finrank ℝ D.ker) → D.ker),
      eE.det (Sum.elim v (fun i => (w i : E))) = bF.det (D ∘ v) * bK.det w := by
    intro v w
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply,
      ← Matrix.fromBlocks_toBlocks (eE.toMatrix _)]
    have h12 : (eE.toMatrix (Sum.elim v (fun i => (w i : E)))).toBlocks₁₂ = 0 := by
      ext i j
      simp [Matrix.toBlocks₁₂, Module.Basis.toMatrix_apply, eE, hs2]
    have h11 : (eE.toMatrix (Sum.elim v (fun i => (w i : E)))).toBlocks₁₁ = bF.toMatrix (D ∘ v) := by
      ext i j
      simp [Matrix.toBlocks₁₁, Module.Basis.toMatrix_apply, eE, hs1]
    have h22 : (eE.toMatrix (Sum.elim v (fun i => (w i : E)))).toBlocks₂₂ = bK.toMatrix w := by
      ext i j
      simp [Matrix.toBlocks₂₂, Module.Basis.toMatrix_apply, eE, hs2]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h11, h22]
  have htb : tV bF ≠ 0 := by
    intro h; apply htV; rw [tV.eq_smul_basis_det bF, h, zero_smul]
  have hse : sV eE ≠ 0 := by
    intro h; apply hsV; rw [sV.eq_smul_basis_det eE, h, zero_smul]
  have ht : ∀ x, tV x = tV bF * bF.det x := fun x => by
    conv_lhs => rw [tV.eq_smul_basis_det bF]
    rfl
  have hs : ∀ x, sV x = sV eE * eE.det x := fun x => by
    conv_lhs => rw [sV.eq_smul_basis_det eE]
    rfl
  have hmain : ∀ (v : Fin (Module.finrank ℝ F) → E) (w : Fin (Module.finrank ℝ D.ker) → D.ker),
      sV (Sum.elim v (fun i => (w i : E))) =
        tV (D ∘ v) * (((sV eE / tV bF) • bK.det) w) := by
    intro v w
    rw [hs, key, ht (D ∘ v), AlternatingMap.smul_apply, smul_eq_mul]
    field_simp
  have hDb : D ∘ (g ∘ bF) = bF := by funext i; simp [hDg]
  refine ⟨(sV eE / tV bF) • bK.det, ⟨?_, hmain⟩, ?_⟩
  · intro h
    have := congrArg (fun f => f bK) h
    simp only [AlternatingMap.smul_apply, Module.Basis.det_self, smul_eq_mul, mul_one,
      AlternatingMap.zero_apply] at this
    exact div_ne_zero hse htb this
  · rintro f ⟨-, hf⟩
    ext w
    have h1 := hf (g ∘ bF) w
    rw [hmain, hDb] at h1
    exact (mul_left_cancel₀ htb h1).symm


