import OMAStatements.S_mo_326100
import Mathlib

namespace OMA.W275c

open scoped TensorProduct IntermediateField

lemma intI : IsIntegral ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
  simp

noncomputable abbrev QI : IntermediateField ℚ ℂ := ℚ⟮Complex.I⟯

instance : FiniteDimensional ℚ QI := IntermediateField.adjoin.finiteDimensional intI

instance : Algebra.IsSeparable ℚ QI := inferInstance
instance fe : Algebra.FormallyEtale ℚ QI := Algebra.FormallyEtale.of_isSeparable ℚ QI
lemma test1 : Algebra.FormallyUnramified ℚ QI := inferInstance

lemma test2 (K : Type) [Field K] [Algebra ℚ K] : IsReduced (K ⊗[ℚ] QI) :=
  Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[ℚ] QI)

lemma hyp (K : Type) [Field K] [Algebra ℚ K] : Nontrivial (QI ⊗[ℚ] K) ∧ IsReduced (QI ⊗[ℚ] K) := by
  refine ⟨?_, ?_⟩
  · exact (Algebra.TensorProduct.includeLeft_injective (R := ℚ) (S := ℚ) (A := QI) (B := K)
      (algebraMap ℚ K).injective).nontrivial
  · have := test2 K
    exact isReduced_of_injective (Algebra.TensorProduct.comm ℚ QI K).toAlgHom
      (Algebra.TensorProduct.comm ℚ QI K).injective

end OMA.W275c

open scoped TensorProduct IntermediateField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro h
  obtain ⟨I, hI, _, hK⟩ := h ℚ OMA.W275c.QI OMA.W275c.hyp
  have hI0 : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI
  have hc := hK ℂ
  let φp : OMA.W275c.QI →ₐ[ℚ] ℂ := OMA.W275c.QI.val
  let φm : OMA.W275c.QI →ₐ[ℚ] ℂ := ((starRingEnd ℂ).toRatAlgHom).comp OMA.W275c.QI.val
  have hker (φ : OMA.W275c.QI →ₐ[ℚ] ℂ) : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    rw [hI0, Ideal.mem_bot] at ha
    simp [ha]
  let fp : OMA.W275c.QI ⧸ I →ₐ[ℚ] ℂ := Ideal.Quotient.liftₐ I φp (hker φp)
  let fm : OMA.W275c.QI ⧸ I →ₐ[ℚ] ℂ := Ideal.Quotient.liftₐ I φm (hker φm)
  let ψp : ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ) →ₐ[ℚ] ℂ := Algebra.TensorProduct.productMap fp (AlgHom.id ℚ ℂ)
  let ψm : ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ) →ₐ[ℚ] ℂ := Algebra.TensorProduct.productMap fm (AlgHom.id ℚ ℂ)
  let g : OMA.W275c.QI := IntermediateField.AdjoinSimple.gen ℚ Complex.I
  have hg : (g : ℂ) = Complex.I := rfl
  let u : ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ) := Ideal.Quotient.mk I g ⊗ₜ Complex.I
  have hgg : g * g = -1 := by
    apply Subtype.ext
    simp [hg]
  have hu : u * u = 1 := by
    show (Ideal.Quotient.mk I g ⊗ₜ[ℚ] Complex.I) * (Ideal.Quotient.mk I g ⊗ₜ[ℚ] Complex.I) = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, hgg, Complex.I_mul_I, map_neg, map_one,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    rfl
  let c : ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ) := Algebra.TensorProduct.includeRight (R := ℚ) (A := OMA.W275c.QI ⧸ I) (B := ℂ) (1 / 2)
  have hc2 : 2 * c = 1 := by
    rw [show (2 : ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ)) =
      Algebra.TensorProduct.includeRight (R := ℚ) (A := OMA.W275c.QI ⧸ I) (B := ℂ) 2 from
      (map_ofNat _ 2).symm, ← map_mul]
    norm_num
    rfl
  have hψp : ψp u = -1 := by
    show φp g * Complex.I = -1
    show (g : ℂ) * Complex.I = -1
    rw [hg, Complex.I_mul_I]
  have hψm : ψm u = 1 := by
    show φm g * Complex.I = 1
    show (starRingEnd ℂ) (g : ℂ) * Complex.I = 1
    rw [hg, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  have hcl := PrimeSpectrum.isClopen_basicOpen_of_mul_add (c * (1 + u)) (c * (1 - u))
    (by linear_combination (- c ^ 2) * hu) (by linear_combination hc2)
  have : PreconnectedSpace (PrimeSpectrum ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ)) := ⟨hc.isPreconnected⟩
  have hcp : ψp c = 1 / 2 := by
    show fp 1 * (1 / 2 : ℂ) = 1 / 2
    rw [map_one, one_mul]
  have hcm : ψm c = 1 / 2 := by
    show fm 1 * (1 / 2 : ℂ) = 1 / 2
    rw [map_one, one_mul]
  let pp : PrimeSpectrum ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ) := ⟨RingHom.ker ψp.toRingHom, RingHom.ker_isPrime _⟩
  let pm : PrimeSpectrum ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ) := ⟨RingHom.ker ψm.toRingHom, RingHom.ker_isPrime _⟩
  have hpp : pp ∉ (PrimeSpectrum.basicOpen (c * (1 + u)) : Set (PrimeSpectrum ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ))) := by
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not]
    show ψp (c * (1 + u)) = 0
    rw [map_mul, map_add, hψp, hcp]
    erw [ψp.map_one]
    norm_num
  have hpm : pm ∈ (PrimeSpectrum.basicOpen (c * (1 + u)) : Set (PrimeSpectrum ((OMA.W275c.QI ⧸ I) ⊗[ℚ] ℂ))) := by
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    show ¬ ψm (c * (1 + u)) = 0
    rw [map_mul, map_add, hψm, hcm]
    erw [ψm.map_one]
    norm_num
  rcases isClopen_iff.mp hcl with h1 | h1
  · rw [h1] at hpm
    exact hpm
  · rw [h1] at hpp
    exact hpp (Set.mem_univ _)
