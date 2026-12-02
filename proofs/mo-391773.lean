import OMAStatements.S_mo_391773
import Mathlib

open scoped TensorProduct in
theorem OMA.W217.aux.{u} (k : Type u) [Field k] (n : ℕ) (m : Ideal (MvPolynomial (Fin n) k))
    [m.IsMaximal] [FiniteDimensional k (MvPolynomial (Fin n) k ⧸ m)]
    [Algebra.IsSeparable k (MvPolynomial (Fin n) k ⧸ m)] :
    ∃ e : AlgebraicClosure k ⊗[k] (MvPolynomial (Fin n) k ⧸ m) ≃ₐ[AlgebraicClosure k]
        ((AlgebraicClosure k ⊗[k] MvPolynomial (Fin n) k) ⧸ OMA.S_mo_391773.overIdeal k n m),
      ∀ (a : AlgebraicClosure k) (f : MvPolynomial (Fin n) k),
        e (a ⊗ₜ[k] Ideal.Quotient.mk m f) = Ideal.Quotient.mk _ (a ⊗ₜ[k] f) := by
  let _ : Field (MvPolynomial (Fin n) k ⧸ m) := Ideal.Quotient.field m
  let g : MvPolynomial (Fin n) k →ₐ[k] (MvPolynomial (Fin n) k ⧸ m) := Ideal.Quotient.mkₐ k m
  have hg : Function.Surjective g := Ideal.Quotient.mkₐ_surjective k m
  let φ : AlgebraicClosure k ⊗[k] MvPolynomial (Fin n) k →ₐ[AlgebraicClosure k]
      AlgebraicClosure k ⊗[k] (MvPolynomial (Fin n) k ⧸ m) :=
    Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure k) (AlgebraicClosure k)) g
  have hφ : Function.Surjective φ := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a b =>
      obtain ⟨f, rfl⟩ := hg b
      exact ⟨a ⊗ₜ[k] f, by simp [φ]⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
  have hker : RingHom.ker φ = m.map
      (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)
        (B := MvPolynomial (Fin n) k)).toRingHom := by
    have h1 := Algebra.TensorProduct.lTensor_ker (R := k) (A := AlgebraicClosure k) (g := g) hg
    have hkg : RingHom.ker g = m := Ideal.Quotient.mkₐ_ker k m
    rw [hkg] at h1
    refine Eq.trans ?_ h1
    ext x
    simp only [RingHom.mem_ker]
    rfl
  have hU : Algebra.FormallyUnramified k (MvPolynomial (Fin n) k ⧸ m) :=
    Algebra.FormallyUnramified.of_isSeparable k _
  have hred : IsReduced (AlgebraicClosure k ⊗[k] (MvPolynomial (Fin n) k ⧸ m)) :=
    Algebra.FormallyUnramified.isReduced_of_field (AlgebraicClosure k) _
  have hrad : (RingHom.ker φ).radical = RingHom.ker φ := 
    ((RingHom.ker_isRadical_iff_reduced_of_surjective hφ).2 hred).radical
  have hJ : IsJacobsonRing (AlgebraicClosure k ⊗[k] MvPolynomial (Fin n) k) :=
    isJacobsonRing_of_finiteType (A := AlgebraicClosure k)
  have hover : OMA.S_mo_391773.overIdeal k n m = RingHom.ker φ := by
    rw [← hrad, Ideal.radical_eq_jacobson, hker]
    unfold OMA.S_mo_391773.overIdeal Ideal.jacobson
    congr 1
    ext M
    constructor
    · rintro ⟨hM, hc⟩
      exact ⟨Ideal.map_le_iff_le_comap.2 hc.ge, hM⟩
    · rintro ⟨hI, hM⟩
      have hle := Ideal.map_le_iff_le_comap.1 hI
      have hne := Ideal.comap_ne_top (Algebra.TensorProduct.includeRight (R := k)
        (A := AlgebraicClosure k) (B := MvPolynomial (Fin n) k)).toRingHom hM.ne_top
      exact ⟨hM, ((Ideal.IsMaximal.eq_of_le inferInstance hne hle)).symm⟩
  let e1 := Ideal.quotientKerAlgEquivOfSurjective hφ
  let e2 := Ideal.quotientEquivAlgOfEq (AlgebraicClosure k) hover
  refine ⟨(e2.trans e1).symm, ?_⟩
  intro a f
  rw [AlgEquiv.symm_apply_eq]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_391773.main := OMA.W217.aux
