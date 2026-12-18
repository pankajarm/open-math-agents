import OMAStatements.S_mo_108722
import Mathlib
-- Credit: @pankajarm

namespace OMA.X108722

open Polynomial KaehlerDifferential OMA.S_mo_108722

theorem cL_nat {B : Type} [CommRing B] (f : B[X]) (n : ℕ) :
    (f.toLaurent).coeff (n : ℤ) = f.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n

theorem cL_neg {B : Type} [CommRing B] (f : B[X]) (n : ℤ) (hn : n < 0) :
    (f.toLaurent).coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  simp only [Nat.castEmbedding_apply] at hm
  omega

theorem compat_iff (B : Type) [CommRing B] (f g : B[X]) :
    Compatible f g ↔ ∃! b : B, f = C b ∧ g = C b := by
  constructor
  · intro h
    have key : ∀ n : ℤ, (f.toLaurent).coeff n = (g.toLaurent).coeff (-n) := by
      intro n
      rw [h, LaurentPolynomial.invert_apply]
    have hf : ∀ n : ℕ, f.coeff (n + 1) = 0 := by
      intro n
      rw [← cL_nat, key, cL_neg]
      omega
    have hg : ∀ n : ℕ, g.coeff (n + 1) = 0 := by
      intro n
      have := key (-((n + 1 : ℕ) : ℤ))
      rw [neg_neg, cL_nat, cL_neg _ _ (by omega)] at this
      exact this.symm
    have h0 : f.coeff 0 = g.coeff 0 := by
      have := key 0
      rw [neg_zero] at this
      have e0 : ((0 : ℕ) : ℤ) = 0 := rfl
      rw [← e0, cL_nat, cL_nat] at this
      exact this
    have ef : f = C (f.coeff 0) := by
      ext n
      cases n with
      | zero => simp
      | succ n => rw [hf, coeff_C]; simp
    have eg : g = C (f.coeff 0) := by
      ext n
      cases n with
      | zero => simp [h0]
      | succ n => rw [hg, coeff_C]; simp
    refine ⟨f.coeff 0, ⟨ef, eg⟩, ?_⟩
    rintro b ⟨hb, -⟩
    rw [hb, coeff_C_zero]
  · rintro ⟨b, ⟨rfl, rfl⟩, -⟩
    unfold Compatible
    rw [toLaurent_C, LaurentPolynomial.invert_C]

theorem dual_part (K : Type) [Field K] (f g : (DualNumber K)[X]) :
    (Compatible f g ∧ f.map (TrivSqZeroExt.fstHom K K K).toRingHom = 0 ∧
          g.map (TrivSqZeroExt.fstHom K K K).toRingHom = 0) ↔
        ∃! v : K, f = C (TrivSqZeroExt.inr v) ∧ g = C (TrivSqZeroExt.inr v) := by
  rw [compat_iff]
  constructor
  · rintro ⟨⟨b, ⟨rfl, rfl⟩, -⟩, h1, -⟩
    rw [Polynomial.map_C, Polynomial.C_eq_zero] at h1
    have hb : b = TrivSqZeroExt.inr b.snd := by
      ext
      · exact h1
      · rfl
    refine ⟨b.snd, ⟨hb ▸ rfl, hb ▸ rfl⟩, ?_⟩
    rintro v ⟨hv, -⟩
    have := congrArg (fun p => (p.coeff 0).snd) hv
    simpa using this.symm
  · rintro ⟨v, ⟨rfl, rfl⟩, -⟩
    refine ⟨⟨TrivSqZeroExt.inr v, ⟨rfl, rfl⟩, fun b hb => ?_⟩, ?_, ?_⟩
    · exact (C_injective hb.1).symm
    all_goals
      rw [Polynomial.map_C, Polynomial.C_eq_zero]
      rfl

theorem omega_iso (K : Type) [Field K] :
    ∃ e : Ω[K[X]⁄K] ≃ₗ[K[X]] K[X], e (D K K[X] X) = 1 :=
  ⟨polynomialEquiv K, by simp⟩

theorem not_inj (K : Type) [Field K] (p : Ideal K[X]) [hp : p.IsPrime]
    (F : (Ω[K[X]⁄K] →ₗ[K[X]] Localization.AtPrime p) → K)
    (hF : ∀ (a : K) d, F (C a • d) = a * F d) : ¬ Function.Injective F := by
  intro hinj
  set R := Localization.AtPrime p
  have hRinj : Function.Injective (algebraMap K[X] R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors p)
  let φ1 : Ω[K[X]⁄K] →ₗ[K[X]] R :=
    (Algebra.linearMap K[X] R).comp (polynomialEquiv K).toLinearMap
  let φ2 : Ω[K[X]⁄K] →ₗ[K[X]] R := (X : K[X]) • φ1
  have hφ1 : φ1 (D K K[X] X) = algebraMap K[X] R 1 := by simp [φ1]
  have hφ2 : φ2 (D K K[X] X) = algebraMap K[X] R X := by
    simp only [φ2, LinearMap.smul_apply, hφ1, map_one, Algebra.smul_def, mul_one]
  have hF0 : F 0 = 0 := by
    have := hF 0 0
    simpa using this
  by_cases hc2 : F φ2 = 0
  · have : φ2 = 0 := hinj (hc2.trans hF0.symm)
    have h := hφ2
    rw [this, LinearMap.zero_apply] at h
    have : (X : K[X]) = 0 := hRinj (by rw [← h, map_zero])
    exact X_ne_zero this
  · have heq : F (C (F φ1 / F φ2) • φ2) = F φ1 := by
      rw [hF, div_mul_cancel₀ _ hc2]
    have h := congrArg (fun φ => φ (D K K[X] X)) (hinj heq)
    simp only [LinearMap.smul_apply, hφ2, hφ1] at h
    rw [Algebra.smul_def, ← map_mul] at h
    have h2 := congrArg (Polynomial.eval 0) (hRinj h)
    simp at h2

end OMA.X108722

theorem OMA.solution : type_of% @OMA.S_mo_108722.main :=
  ⟨OMA.X108722.compat_iff, fun K _ =>
    ⟨OMA.X108722.dual_part K, OMA.X108722.omega_iso K, OMA.X108722.not_inj K _ (hp := RingHom.ker_isPrime _)⟩⟩
