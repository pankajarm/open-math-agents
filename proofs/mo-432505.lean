import OMAStatements.S_mo_432505

namespace OMA_mo_432505

open OMA.S_mo_432505 Polynomial

private noncomputable def rFun : Fin 6 → ℂ := fun i => ((i.val + 2 : ℕ) : ℂ)
private noncomputable def sFun : Fin 6 → ℂ := fun i => 1 - rFun i

private lemma rFun_inj : Function.Injective rFun := by
  intro i j h
  have h1 : (i.val + 2 : ℕ) = j.val + 2 := Nat.cast_injective h
  exact Fin.ext (by omega)

private lemma sFun_inj : Function.Injective sFun := by
  intro i j h
  apply rFun_inj
  have : 1 - rFun i = 1 - rFun j := h
  linear_combination -this

private lemma rFun_ne_zero (i : Fin 6) : rFun i ≠ 0 := by
  unfold rFun
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma rFun_ne_one (i : Fin 6) : rFun i ≠ 1 := by
  unfold rFun
  intro h
  have h1 : (i.val + 2 : ℕ) = 1 := Nat.cast_injective (by simpa using h)
  omega

private lemma sFun_ne_zero (i : Fin 6) : sFun i ≠ 0 := by
  unfold sFun
  intro h
  exact rFun_ne_one i (sub_eq_zero.mp h).symm

private lemma sFun_ne_one (i : Fin 6) : sFun i ≠ 1 := by
  unfold sFun
  intro h
  exact rFun_ne_zero i (by linear_combination -h)

private lemma range_rFun_ne_sFun : Set.range rFun ≠ Set.range sFun := by
  intro h
  have h2 : (2 : ℂ) ∈ Set.range rFun := ⟨⟨0, by decide⟩, by simp [rFun]⟩
  rw [h] at h2
  rcases h2 with ⟨i, hi⟩
  have hre := congrArg Complex.re hi
  simp only [sFun, rFun, Complex.sub_re, Complex.one_re, Complex.natCast_re, Complex.re_ofNat] at hre
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  linarith

private noncomputable def flipHom : ℂ[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.aeval (1 - Polynomial.X)

private lemma flipHom_comp : flipHom.comp flipHom = AlgHom.id ℂ ℂ[X] := by
  apply Polynomial.algHom_ext
  simp [flipHom]

private noncomputable def flipEquiv : ℂ[X] ≃ₐ[ℂ] ℂ[X] :=
  AlgEquiv.ofAlgHom flipHom flipHom flipHom_comp flipHom_comp

private lemma flipEquiv_branch :
    flipEquiv (branchPolynomial rFun) = branchPolynomial sFun := by
  unfold branchPolynomial
  have hX : flipEquiv Polynomial.X = 1 - Polynomial.X := by
    simp [flipEquiv, flipHom]
  have hC : ∀ c : ℂ, flipEquiv (Polynomial.C c) = Polynomial.C c := by
    intro c; simp [flipEquiv, flipHom]
  simp only [map_mul, map_sub, map_one, map_prod, hX, hC]
  have h1 : (1 - Polynomial.X : ℂ[X]) * (1 - Polynomial.X - 1) = Polynomial.X * (Polynomial.X - 1) := by ring
  have hprod : ∏ i : Fin 6, (1 - Polynomial.X - Polynomial.C (rFun i)) =
      ∏ i : Fin 6, (Polynomial.X - Polynomial.C (sFun i)) := by
    have hneg : ∀ i : Fin 6, 1 - Polynomial.X - Polynomial.C (rFun i) =
        -(Polynomial.X - Polynomial.C (sFun i)) := by
      intro i; simp only [sFun, map_sub, map_one]; ring
    simp_rw [hneg]
    rw [Finset.prod_neg]
    simp only [Finset.card_univ, Fintype.card_fin]
    ring
  rw [h1, hprod]

private noncomputable def curveRingEquiv : CurveRing rFun ≃ₐ[ℂ] CurveRing sFun where
  toFun x := ⟨flipEquiv x.re, flipEquiv x.im⟩
  invFun y := ⟨flipEquiv.symm y.re, flipEquiv.symm y.im⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul, flipEquiv_branch]
    · simp only [QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul, add_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp
  commutes' c := by
    apply QuadraticAlgebra.ext
    · change flipEquiv (Polynomial.C c) = Polynomial.C c
      simp [flipEquiv, flipHom]
    · change flipEquiv 0 = 0
      simp

private noncomputable def curveFieldEquiv : CurveField rFun ≃ₐ[ℂ] CurveField sFun := by
  let eR : CurveRing rFun ≃+* CurveRing sFun := curveRingEquiv.toRingEquiv
  have hM : Submonoid.map eR.toMonoidHom (nonZeroDivisors (CurveRing rFun)) =
      nonZeroDivisors (CurveRing sFun) := by
    ext y
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_right]
    constructor
    · rintro ⟨x, hx, rfl⟩ z hz
      have h1 : eR (eR.symm z * x) = 0 := by rw [map_mul, eR.apply_symm_apply]; exact hz
      have h2 : eR.symm z * x = 0 := eR.injective (by rw [h1, map_zero])
      have h3 : eR.symm z = 0 := hx (eR.symm z) h2
      have h4 := congrArg eR h3
      rwa [eR.apply_symm_apply, map_zero] at h4
    · intro hy
      refine ⟨eR.symm y, fun z hz => ?_, eR.apply_symm_apply y⟩
      have h1 : eR z * y = 0 := by
        have h2 := congrArg eR hz
        rwa [map_mul, eR.apply_symm_apply, map_zero] at h2
      exact eR.injective (by rw [hy (eR z) h1, map_zero])
  let eF : CurveField rFun ≃+* CurveField sFun :=
    IsLocalization.ringEquivOfRingEquiv (CurveField rFun) (CurveField sFun) eR hM
  refine AlgEquiv.ofRingEquiv (f := eF) ?_
  intro c
  change eF (algebraMap (CurveRing rFun) (CurveField rFun) (algebraMap ℂ (CurveRing rFun) c)) =
    algebraMap (CurveRing sFun) (CurveField sFun) (algebraMap ℂ (CurveRing sFun) c)
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  congr 1
  exact curveRingEquiv.commutes c

end OMA_mo_432505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432505.main) := by
  intro h
  exact OMA_mo_432505.range_rFun_ne_sFun
    (h (by decide : 5 ≤ 6) (by decide : 5 ≤ 6)
      OMA_mo_432505.rFun OMA_mo_432505.sFun
      OMA_mo_432505.rFun_inj OMA_mo_432505.sFun_inj
      OMA_mo_432505.rFun_ne_zero OMA_mo_432505.rFun_ne_one
      OMA_mo_432505.sFun_ne_zero OMA_mo_432505.sFun_ne_one
      ⟨OMA_mo_432505.curveFieldEquiv⟩)
