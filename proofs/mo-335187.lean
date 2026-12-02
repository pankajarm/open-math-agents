import OMAStatements.S_mo_335187
import Mathlib

theorem OMA.key335 {k A B : Type*} [Field k] [IsSepClosed k] [CommRing A] [CommRing B]
    (g : A →+* B) (hg : g.Etale) (x : A →+* k) (K : Type*) [Field K] [Algebra k K]
    (z : B →+* K) (hz : ∀ a, z (g a) = algebraMap k K (x a)) :
    ∃ y : B →+* k, ∀ a, y (g a) = x a := by
  let _ : Algebra A B := g.toAlgebra
  let _ : Algebra A k := x.toAlgebra
  have : Algebra.Etale A B := hg
  let _ : Algebra A K := ((algebraMap k K).comp x).toAlgebra
  let F := TensorProduct A k B
  let f1 : k →ₐ[A] K := { toRingHom := algebraMap k K, commutes' := fun _ => rfl }
  let g1 : B →ₐ[A] K := { toRingHom := z, commutes' := fun a => hz a }
  let φ : F →ₐ[A] K := Algebra.TensorProduct.lift f1 g1 (fun _ _ => Commute.all _ _)
  have : Nontrivial F := RingHom.domain_nontrivial φ.toRingHom
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum F) := inferInstance
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed k F
  refine ⟨((Pi.evalRingHom (fun _ : PrimeSpectrum F => k) p).comp e.toRingHom).comp
    (Algebra.TensorProduct.includeRight : B →ₐ[A] F).toRingHom, ?_⟩
  intro a
  have h1 : (Algebra.TensorProduct.includeRight : B →ₐ[A] F) (g a) =
      algebraMap k F (x a) := by
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.algebraMap_apply]
    change (1 : k) ⊗ₜ[A] (algebraMap A B a) = (algebraMap A k a) ⊗ₜ[A] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_335187.main := by
  intro k _ _ n f hf hsurj x
  obtain ⟨z, hz⟩ := hsurj ((Algebra.ofId k (AlgebraicClosure k)).comp x)
  have hz' : ∀ a, z.toRingHom (f.toRingHom a) =
      algebraMap k (AlgebraicClosure k) (x.toRingHom a) := by
    intro a
    have := congrArg (fun h => h a) hz
    simpa using this
  obtain ⟨y, hy⟩ := OMA.key335 f.toRingHom hf x.toRingHom (AlgebraicClosure k) z.toRingHom hz'
  refine ⟨{ toRingHom := y, commutes' := ?_ }, ?_⟩
  · intro c
    have h1 := hy (algebraMap k _ c)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at h1
    simpa using h1
  · refine AlgHom.ext fun a => ?_
    simpa using hy a
