import OMAStatements.S_mo_133069_c2
import Mathlib

open AlgebraicGeometry CategoryTheory Limits

namespace NisnevichC2

open OMA.S_mo_133069_c2

theorem affine_cover (X : Scheme.{0}) (hX : CompactSpace X) :
    ∃ (U : Scheme.{0}) (f : U ⟶ X), IsAffine U ∧ IsNisnevichCover f := by
  let 𝒰 := X.affineCover.finiteSubcover
  refine ⟨∐ 𝒰.X, Sigma.desc 𝒰.f, inferInstance, ?_⟩
  have key : ∀ x : X, ∃ u : ↥(∐ 𝒰.X), (Sigma.desc 𝒰.f).base u = x ∧
      IsIso ((Sigma.desc 𝒰.f).residueFieldMap u) := by
    intro x
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    refine ⟨(Sigma.ι 𝒰.X i).base y, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]; exact hy
    · have h1 : IsIso ((Sigma.ι 𝒰.X i ≫ Sigma.desc 𝒰.f).residueFieldMap y) := by
        rw [Sigma.ι_desc]; infer_instance
      rw [Scheme.residueFieldMap_comp] at h1
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _ h1
  refine ⟨?_, fun x => ?_, key⟩
  · have : IsZariskiLocalAtSource @Etale :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    exact IsZariskiLocalAtSource.sigmaDesc (fun i => inferInstance)
  · obtain ⟨u, hu, -⟩ := key x; exact ⟨u, hu⟩

theorem etale_complexToReal : Etale complexToReal := by
  unfold complexToReal
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap ℝ ℂ).Etale
  rw [RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  have : Algebra.FinitePresentation ℝ ℂ := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  constructor <;> assumption

theorem surjective_complexToReal : Function.Surjective complexToReal.base := by
  intro y
  let u₀ : Spec (CommRingCat.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  refine ⟨u₀, ?_⟩
  apply PrimeSpectrum.ext
  have h1 : (complexToReal.base u₀).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have h2 : y.asIdeal.IsPrime := PrimeSpectrum.isPrime y
  rw [Ideal.eq_bot_of_prime (complexToReal.base u₀).asIdeal, Ideal.eq_bot_of_prime y.asIdeal]

theorem not_iso (u : Spec (CommRingCat.of ℂ)) : ¬ IsIso (complexToReal.residueFieldMap u) := by
  intro h
  have hp : u.asIdeal.IsPrime := PrimeSpectrum.isPrime u
  have hq : (complexToReal.base u).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  let e := asIso (complexToReal.residueFieldMap u)
  let A := Scheme.Spec.residueFieldIso (CommRingCat.of ℂ) u
  let B := Scheme.Spec.residueFieldIso (CommRingCat.of ℝ) (complexToReal.base u)
  let ψ : (complexToReal.base u).asIdeal.ResidueField ≃+* u.asIdeal.ResidueField :=
    ((B.symm ≪≫ e ≪≫ A).commRingCatIsoToRingEquiv)
  have hmax : (complexToReal.base u).asIdeal.IsMaximal := by
    rw [Ideal.eq_bot_of_prime (complexToReal.base u).asIdeal]; exact Ideal.bot_isMaximal
  obtain ⟨r, hr⟩ := Ideal.algebraMap_residueField_surjective (complexToReal.base u).asIdeal
    (ψ.symm (algebraMap ℂ _ Complex.I))
  have h2 : algebraMap ℝ (complexToReal.base u).asIdeal.ResidueField (r * r) =
      algebraMap ℝ _ (-1) := by
    rw [map_mul, hr, ← map_mul, ← map_mul, Complex.I_mul_I, map_neg, map_neg, map_one, map_one,
      map_neg, map_one]
  have h3 := (algebraMap ℝ (complexToReal.base u).asIdeal.ResidueField).injective h2
  nlinarith [mul_self_nonneg r]

end NisnevichC2

theorem OMA.solution : type_of% @OMA.S_mo_133069_c2.main := by
  refine ⟨NisnevichC2.affine_cover, NisnevichC2.etale_complexToReal,
    NisnevichC2.surjective_complexToReal, ?_⟩
  rintro ⟨-, -, h⟩
  obtain ⟨u, -, hu⟩ := h (⊥ : PrimeSpectrum ℝ)
  exact NisnevichC2.not_iso u hu
