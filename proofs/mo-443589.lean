import OMAStatements.S_mo_443589
import Mathlib

namespace OMA.W218

universe u v

open MvPolynomial in
theorem gen443 {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] (t : ℕ)
    (w : Fin t → M) (hsurj : Function.Surjective (Fintype.linearCombination R w))
    (G : Set (Fin t → R))
    (hG : Submodule.span R G = LinearMap.ker (Fintype.linearCombination R w)) :
    RingHom.ker (MvPolynomial.aeval (fun i => SymmetricAlgebra.ι R M (w i))).toRingHom =
      Ideal.span ((Fintype.linearCombination R
        (fun i : Fin t => (X i : MvPolynomial (Fin t) R))) '' G) := by
  classical
  set lin := Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R))
    with hlin
  set J : Ideal (MvPolynomial (Fin t) R) := Ideal.span (lin '' G) with hJ
  set φ : MvPolynomial (Fin t) R →ₐ[R] SymmetricAlgebra R M :=
    MvPolynomial.aeval (fun i => SymmetricAlgebra.ι R M (w i)) with hφ
  have hφlin : ∀ c : Fin t → R,
      φ (lin c) = SymmetricAlgebra.ι R M (Fintype.linearCombination R w c) := by
    intro c
    simp [hlin, hφ, Fintype.linearCombination_apply, Algebra.smul_def]
  let g : (Fin t → R) →ₗ[R] (MvPolynomial (Fin t) R ⧸ J) :=
    (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ lin
  have hle : LinearMap.ker (Fintype.linearCombination R w) ≤ LinearMap.ker g := by
    rw [← hG, Submodule.span_le]
    intro c hc
    change g c = 0
    change Ideal.Quotient.mk J (lin c) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨c, hc, rfl⟩
  let e := (Fintype.linearCombination R w).quotKerEquivOfSurjective hsurj
  let f : M →ₗ[R] (MvPolynomial (Fin t) R ⧸ J) :=
    ((LinearMap.ker (Fintype.linearCombination R w)).liftQ g hle) ∘ₗ e.symm.toLinearMap
  have hf : ∀ c : Fin t → R, f (Fintype.linearCombination R w c) = g c := by
    intro c
    have : e.symm (Fintype.linearCombination R w c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ hsurj c).symm
    change (LinearMap.ker (Fintype.linearCombination R w)).liftQ g hle
      (e.symm (Fintype.linearCombination R w c)) = g c
    rw [this, Submodule.liftQ_apply]
  let ψ : SymmetricAlgebra R M →ₐ[R] (MvPolynomial (Fin t) R ⧸ J) := SymmetricAlgebra.lift f
  have hcomp : ψ.comp φ = Ideal.Quotient.mkₐ R J := by
    apply MvPolynomial.algHom_ext
    intro i
    have h1 : φ (X i) = SymmetricAlgebra.ι R M (w i) := by simp [hφ]
    have h2 : w i = Fintype.linearCombination R w (Pi.single i 1) := by
      simp [Fintype.linearCombination_apply, Pi.single_apply]
    have h3 : lin (Pi.single i 1) = X i := by
      simp [hlin, Fintype.linearCombination_apply, Pi.single_apply]
    rw [AlgHom.comp_apply, h1]
    change SymmetricAlgebra.lift f (SymmetricAlgebra.ι R M (w i)) = _
    rw [SymmetricAlgebra.lift_ι_apply, h2, hf]
    change Ideal.Quotient.mkₐ R J (lin (Pi.single i 1)) = _
    rw [h3]
  apply le_antisymm
  · intro p hp
    have hp0 : φ p = 0 := hp
    have : Ideal.Quotient.mkₐ R J p = 0 := by
      rw [← hcomp, AlgHom.comp_apply, hp0, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · rw [hJ, Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    change φ (lin c) = 0
    rw [hφlin]
    have : c ∈ LinearMap.ker (Fintype.linearCombination R w) := by
      rw [← hG]; exact Submodule.subset_span hc
    rw [LinearMap.mem_ker.mp this, map_zero]

theorem aux443.{u1} : ∀ (k : Type u1) [Field k] (n t : ℕ) (B : Ideal (MvPolynomial (Fin n) k)),
    (∃ generators : Set (MvPolynomial (Fin n) k),
      B = Ideal.span generators ∧ ∀ p ∈ generators, p.support.card ≤ 2) →
    ∀ d : Fin t → (Fin n →₀ ℕ),
    let R := MvPolynomial (Fin n) k ⧸ B
    let m : Fin t → R := fun i => Ideal.Quotient.mk B (MvPolynomial.monomial (d i) (1 : k))
    let I := Ideal.span (Set.range m)
    let v := fun i => (⟨m i, Ideal.subset_span (Set.mem_range_self i)⟩ : I)
    ∀ G : Set (Fin t → R),
      Submodule.span R G = LinearMap.ker (Fintype.linearCombination R v) →
      let φ := MvPolynomial.aeval (fun i => SymmetricAlgebra.ι R I (v i))
      RingHom.ker φ.toRingHom =
        Ideal.span ((Fintype.linearCombination R
          (fun i : Fin t => (MvPolynomial.X i : MvPolynomial (Fin t) R))) '' G) := by
  intro k _ n t B _ d R m I v G hG φ
  refine gen443 t v ?_ G hG
  intro x
  have hx : (x : R) ∈ Submodule.span R (Set.range m) := x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  apply Subtype.ext
  rw [← hc, Fintype.linearCombination_apply]
  simp [v]

end OMA.W218

theorem OMA.solution : type_of% @OMA.S_mo_443589.main := OMA.W218.aux443
