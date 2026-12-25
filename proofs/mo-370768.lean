import OMAStatements.S_mo_370768
import Mathlib

namespace OMA_H_S
open Polynomial

theorem kd {R : Type*} [CommRing R] (f : R[X]) :
    Nonempty (KaehlerDifferential R (AdjoinRoot f) ≃ₗ[AdjoinRoot f]
      (AdjoinRoot f ⧸ Ideal.span {AdjoinRoot.mk f (derivative f)})) := by
  letI : Algebra R[X] (AdjoinRoot f) := Ideal.Quotient.algebra R[X]
  haveI : IsScalarTower R R[X] (AdjoinRoot f) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsurj : Function.Surjective (algebraMap R[X] (AdjoinRoot f)) := AdjoinRoot.mk_surjective
  have h1 := KaehlerDifferential.mapBaseChange_surjective R R[X] (AdjoinRoot f) hsurj
  have h2 := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R R[X] (AdjoinRoot f) hsurj
  let e : TensorProduct R[X] (AdjoinRoot f) (KaehlerDifferential R R[X]) ≃ₗ[AdjoinRoot f] AdjoinRoot f :=
    (LinearEquiv.baseChange R[X] (AdjoinRoot f) _ _ (KaehlerDifferential.polynomialEquiv R)).trans
      (TensorProduct.AlgebraTensorModule.rid R[X] (AdjoinRoot f) (AdjoinRoot f))
  let g : AdjoinRoot f →ₗ[AdjoinRoot f] KaehlerDifferential R (AdjoinRoot f) :=
    (KaehlerDifferential.mapBaseChange R R[X] (AdjoinRoot f)).comp e.symm.toLinearMap
  have hg : Function.Surjective g := h1.comp e.symm.surjective
  have he : ∀ p : R[X], e (1 ⊗ₜ KaehlerDifferential.D R R[X] p) = AdjoinRoot.mk f (derivative p) := by
    intro p
    simp [e, KaehlerDifferential.polynomialEquiv_D, Algebra.smul_def, AdjoinRoot.algebraMap_eq']
    all_goals rfl
  have hker : LinearMap.ker g = Ideal.span {AdjoinRoot.mk f (derivative f)} := by
    apply le_antisymm
    · intro x hx
      have : e.symm x ∈ Set.range (KaehlerDifferential.kerCotangentToTensor R R[X] (AdjoinRoot f)) :=
        (h2 _).1 hx
      obtain ⟨y, hy⟩ := this
      obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
      rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hy
      have hz' : AdjoinRoot.mk f z = 0 := hz
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_eq_zero.1 hz'
      have := congrArg e hy
      rw [e.apply_symm_apply] at this
      rw [← this, he, Ideal.mem_span_singleton]
      simp [derivative_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hf : f ∈ RingHom.ker (algebraMap R[X] (AdjoinRoot f)) := AdjoinRoot.mk_self
      have := (h2 _).2 ⟨(RingHom.ker (algebraMap R[X] (AdjoinRoot f))).toCotangent ⟨f, hf⟩, rfl⟩
      rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at this
      have h3 : e.symm (AdjoinRoot.mk f (derivative f)) = 1 ⊗ₜ KaehlerDifferential.D R R[X] f := by
        rw [← he, e.symm_apply_apply]
      show g _ = 0
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, h3]
      exact this
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)).symm⟩

theorem supp {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (a : S)
    (e : M ≃ₗ[S] (S ⧸ Ideal.span {a})) : Module.support S M = PrimeSpectrum.zeroLocus {a} := by
  rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient,
    PrimeSpectrum.zeroLocus_span]

theorem coeffs {k : Type*} [CommRing k] (p : k[X]) (hp : p ∈ Algebra.adjoin k {(X:k[X]) ^ 2, X ^ 3}) :
    p.coeff 1 = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl <;> simp [coeff_X_pow]
  | algebraMap r => simp [Polynomial.algebraMap_eq, coeff_C]
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hx, hy]

theorem sep {A : Type*} [CommRing A] (t2 t3 r : A)
    (h : algebraMap A (AdjoinRoot (X ^ 2 - C t2)) r ∈
      (Ideal.span {algebraMap A (AdjoinRoot (X ^ 2 - C t2)) t2, algebraMap A (AdjoinRoot (X ^ 2 - C t2)) t3,
        AdjoinRoot.root (X ^ 2 - C t2)}) ^ 2) : r ∈ Ideal.span {t3 * t3, t2} := by
  set I : Ideal A := Ideal.span {t2}
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hq : q t2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hroot : (X ^ 2 - C t2 : A[X]).eval₂ q 0 = 0 := by simp [hq]
  let ψ : AdjoinRoot (X ^ 2 - C t2) →+* A ⧸ I := AdjoinRoot.lift q 0 hroot
  have ψa : ∀ a, ψ (algebraMap A _ a) = q a := fun a => AdjoinRoot.lift_of hroot
  have ψx : ψ (AdjoinRoot.root _) = 0 := AdjoinRoot.lift_root hroot
  have h1 : Ideal.map ψ (Ideal.span {algebraMap A (AdjoinRoot (X ^ 2 - C t2)) t2,
      algebraMap A (AdjoinRoot (X ^ 2 - C t2)) t3, AdjoinRoot.root (X ^ 2 - C t2)}) ≤ Ideal.span {q t3} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro x ⟨y, (rfl | rfl | rfl), rfl⟩
    · rw [ψa, hq]; exact zero_mem _
    · rw [ψa]; exact Ideal.mem_span_singleton_self _
    · rw [ψx]; exact zero_mem _
  have h2 := Ideal.mem_map_of_mem ψ h
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 2 h2
  rw [ψa, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at h3
  obtain ⟨d, hd⟩ := h3
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  change q r = q (t3 * t3 * d) at hd
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hd)
  exact Ideal.mem_span_pair.2 ⟨d, s, by linear_combination -hs⟩

end OMA_H_S

open Polynomial OMA.S_mo_370768 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_370768.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n f hn S xBar
    have hm : (radPoly n f).Monic := monic_X_pow_sub_C f (by omega)
    have hd : AdjoinRoot.mk (radPoly n f) (derivative (radPoly n f)) = (n : S) * xBar ^ (n - 1) := by
      simp only [radPoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow,
        AdjoinRoot.mk_X, map_natCast]
      rfl
    obtain ⟨e⟩ := kd (radPoly n f)
    rw [hd] at e
    have hs : ramLocus R S = PrimeSpectrum.zeroLocus {(n : S) * xBar ^ (n - 1)} := supp _ e
    refine ⟨hm.finite_adjoinRoot, ⟨e⟩, hs, fun p => ?_⟩
    rw [hs]; simp
  · intro k _ R S t2 t3
    have hint : Algebra.IsIntegral R S := by
      constructor
      intro p
      have hX : IsIntegral R (X : k[X]) := by
        refine ⟨X ^ 2 - C t2, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
        have : algebraMap R S t2 = X ^ 2 := rfl
        simp [this]
        exact sub_self _
      induction p using Polynomial.induction_on with
      | C a =>
        have : (C a : S) = algebraMap R S (algebraMap k R a) := rfl
        rw [this]; exact isIntegral_algebraMap
      | add p q hp hq => exact hp.add hq
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc]; exact ih.mul hX
    have htop : Algebra.adjoin R {(X : S)} = ⊤ := by
      rw [eq_top_iff]
      rintro p -
      induction p using Polynomial.induction_on with
      | C a =>
        have : (C a : S) = algebraMap R S (algebraMap k R a) := rfl
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => exact add_mem hp hq
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc]; exact mul_mem ih (Algebra.subset_adjoin rfl)
    have hft : Algebra.FiniteType R S := ⟨⟨{X}, by simpa using htop⟩⟩
    have hfin : Module.Finite R S := Algebra.IsIntegral.finite
    have h2 : algebraMap R S t2 = X ^ 2 := rfl
    have h3 : algebraMap R S t3 = X ^ 3 := rfl
    let D := KaehlerDifferential.D R S
    let I : Ideal S := Ideal.span {(2 : S) * X, (3 : S) * X ^ 2}
    let d : Derivation R S (S ⧸ I) :=
      { toLinearMap :=
          { toFun := fun p => Ideal.Quotient.mk I (derivative p)
            map_add' := by simp
            map_smul' := by
              intro r p
              have hr : derivative (r.1 : k[X]) ∈ I := by
                have : ∀ q ∈ Algebra.adjoin k {(X:k[X]) ^ 2, X ^ 3}, derivative q ∈ I := by
                  intro q hq
                  induction hq using Algebra.adjoin_induction with
                  | mem x hx =>
                    rcases hx with rfl | rfl
                    · rw [derivative_X_pow]; exact Ideal.subset_span (Or.inl (by simp [C_ofNat]))
                    · rw [derivative_X_pow]; exact Ideal.subset_span (Or.inr (by simp [C_ofNat]))
                  | algebraMap c => simp [Polynomial.algebraMap_eq]
                  | add x y _ _ hx hy => rw [derivative_add]; exact add_mem hx hy
                  | mul x y _ _ hx hy =>
                    rw [derivative_mul]; exact add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hy)
                exact this _ r.2
              have : r • p = (r.1 : k[X]) * p := rfl
              rw [this]
              show Ideal.Quotient.mk I (derivative ((r.1 : k[X]) * (p : k[X]))) = r • Ideal.Quotient.mk I (derivative (p : k[X]))
              rw [derivative_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right _ hr), zero_add]
              rfl }
        map_one_eq_zero' := by simp
        leibniz' := by
          intro a b
          show Ideal.Quotient.mk I (derivative (a * b)) = a • Ideal.Quotient.mk I (derivative b)
            + b • Ideal.Quotient.mk I (derivative a)
          rw [derivative_mul, add_comm, mul_comm (derivative a)]
          rfl }
    have hD : ∀ p : S, D p = derivative p • D X := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
        have : (C a : S) = algebraMap R S (algebraMap k R a) := rfl
        rw [this, D.map_algebraMap]
        rw [← this, derivative_C, zero_smul]
      | add p q hp hq => rw [map_add, hp, hq, derivative_add, add_smul]
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc, D.leibniz, ih, derivative_mul (g := X), derivative_X, mul_one,
          add_smul, smul_smul, add_comm, mul_comm (X : S)]
    let g : S →ₗ[S] KaehlerDifferential R S := LinearMap.toSpanSingleton S _ (D X)
    have hg : I ≤ LinearMap.ker g := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · have := hD (X ^ 2)
        rw [← h2, D.map_algebraMap, h2, derivative_X_pow] at this
        simpa [g, C_ofNat] using this.symm
      · have := hD (X ^ 3)
        rw [← h3, D.map_algebraMap, h3, derivative_X_pow] at this
        simpa [g, C_ofNat] using this.symm
    let F : (S ⧸ I) →ₗ[S] KaehlerDifferential R S := Submodule.liftQ I g hg
    let G := d.liftKaehlerDifferential
    have hGD : ∀ p, G (D p) = Ideal.Quotient.mk I (derivative p) := fun p =>
      d.liftKaehlerDifferential_comp_D p
    have e : KaehlerDifferential R S ≃ₗ[S] (S ⧸ I) := by
      refine LinearEquiv.ofLinear G F ?_ ?_
      · apply Submodule.linearMap_qext
        apply LinearMap.ext_ring
        show G (F (Submodule.Quotient.mk 1)) = Submodule.Quotient.mk 1
        have : F (Submodule.Quotient.mk 1) = D X := by
          show (1 : S) • D X = D X
          rw [one_smul]
        rw [this, hGD, derivative_X]
        rfl
      · apply Derivation.liftKaehlerDifferential_unique
        ext p
        show F (G (D p)) = D p
        rw [hGD, hD p]
        rfl
    have hI : I = Ideal.span {(2 : S) * X, (3 : S) * X ^ 2} := rfl
    have hs : ramLocus R S = PrimeSpectrum.zeroLocus {X} := by
      unfold ramLocus
      rw [e.support_eq, Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
      ext p
      simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
      constructor
      · intro h
        have a : (2 : S) * X ∈ p.asIdeal := h (Ideal.subset_span (Or.inl rfl))
        have b : (3 : S) * X ^ 2 ∈ p.asIdeal := h (Ideal.subset_span (Or.inr rfl))
        have : (X : S) ^ 2 ∈ p.asIdeal := by
          have : (X:S) ^ 2 = 3 * X ^ 2 - X * (2 * X) := by ring
          rw [this]; exact sub_mem b (p.asIdeal.mul_mem_left _ a)
        exact p.isPrime.mem_of_pow_mem _ this
      · intro h
        refine SetLike.coe_subset_coe.2 (Ideal.span_le.2 ?_)
        rintro x (rfl | rfl)
        · exact p.asIdeal.mul_mem_left _ h
        · exact p.asIdeal.mul_mem_left _ (Ideal.pow_mem_of_mem _ h 2 two_pos)
    refine ⟨hfin, ⟨e⟩, hs, ?_, ?_⟩
    · intro a b hab
      have key : ∀ z ∈ (cuspOrigin k) ^ 2, (X : k[X]) ^ 4 ∣ (z.1 : k[X]) := by
        intro z hz
        have h1 : ∀ w ∈ cuspOrigin k, (X : k[X]) ^ 2 ∣ (w.1 : k[X]) := by
          intro w hw
          have : cuspOrigin k ≤ (Ideal.span {(X : k[X]) ^ 2}).comap (cuspSubalg k).val := by
            refine Ideal.span_le.2 ?_
            rintro x (rfl | rfl)
            · exact Ideal.mem_span_singleton.2 dvd_rfl
            · exact Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by norm_num))
          exact Ideal.mem_span_singleton.1 (this hw)
        rw [pow_two] at hz
        refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun x y hx hy => dvd_add hx hy)
        have := mul_dvd_mul (h1 x hx) (h1 y hy)
        rwa [← pow_add] at this
      have := key _ hab
      have hv : ((algebraMap k R a * t2 + algebraMap k R b * t3 : R) : k[X]) = C a * X ^ 2 + C b * X ^ 3 := rfl
      rw [hv, X_pow_dvd_iff] at this
      have c2 := this 2 (by norm_num)
      have c3 := this 3 (by norm_num)
      simp [coeff_X_pow] at c2 c3
      exact ⟨c2, c3⟩
    · rintro ⟨r, hr⟩
      have : (r.1 : k[X]) = X := by
        apply mul_right_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := k)))
        rw [hr]; ring
      have h := coeffs _ r.2
      rw [this] at h
      simp at h
  · intro k _ R t2 t3 S xBar mS
    have hm : (radPoly 2 t2).Monic := monic_X_pow_sub_C t2 two_ne_zero
    have hd : AdjoinRoot.mk (radPoly 2 t2) (derivative (radPoly 2 t2)) = (2 : S) * xBar := by
      simp only [radPoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow,
        AdjoinRoot.mk_X, map_natCast, Nat.cast_ofNat, C_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one]
      rfl
    obtain ⟨e⟩ := kd (radPoly 2 t2)
    rw [hd] at e
    have hs : ramLocus R S = PrimeSpectrum.zeroLocus {(2 : S) * xBar} := supp _ e
    refine ⟨hm.finite_adjoinRoot, ⟨e⟩, ?_, ?_, ?_⟩
    · intro h2
      rw [hs]
      have hu : IsUnit (2 : S) := by
        have := (isUnit_iff_ne_zero.2 h2).map (algebraMap k S)
        rwa [map_ofNat] at this
      rw [← PrimeSpectrum.zeroLocus_span, Ideal.span_singleton_mul_left_unit hu,
        PrimeSpectrum.zeroLocus_span]
    · intro h2
      have : (2 : S) = 0 := by
        have := congrArg (algebraMap k S) h2
        rwa [map_ofNat, map_zero] at this
      rw [hs, this, zero_mul]
      exact PrimeSpectrum.zeroLocus_singleton_zero
    · intro b c h
      -- map S to k[t][e] with X -> t
      have hroot : (radPoly 2 t2).eval₂ (cuspSubalg k).val.toRingHom (X : k[X]) = 0 := by
        simp [radPoly, t2]
      let φ : S →+* k[X] := AdjoinRoot.lift (cuspSubalg k).val.toRingHom X hroot
      have φx : φ xBar = X := AdjoinRoot.lift_root hroot
      have φa : ∀ r : R, φ (algebraMap R S r) = r.1 := fun r => AdjoinRoot.lift_of hroot
      have φk : ∀ a : k, φ (algebraMap k S a) = C a := by
        intro a
        rw [IsScalarTower.algebraMap_apply k R S, φa]; rfl
      have hle : mS ≤ (Ideal.span {(X : k[X])}).comap φ := by
        refine Ideal.span_le.2 ?_
        rintro x (rfl | rfl | rfl)
        · simp only [SetLike.mem_coe, Ideal.mem_comap]
          rw [φa]; exact Ideal.mem_span_singleton.2 (dvd_pow_self _ two_ne_zero)
        · simp only [SetLike.mem_coe, Ideal.mem_comap]
          rw [φa]; exact Ideal.mem_span_singleton.2 (dvd_pow_self _ three_ne_zero)
        · simp only [SetLike.mem_coe, Ideal.mem_comap]
          rw [φx]; exact Ideal.mem_span_singleton_self _
      have h2le : mS ^ 2 ≤ (Ideal.span {(X : k[X]) ^ 2}).comap φ := by
        rw [pow_two, Ideal.mul_le]
        intro x hx y hy
        rw [Ideal.mem_comap]
        rw [map_mul, Ideal.mem_span_singleton, pow_two]
        exact mul_dvd_mul (Ideal.mem_span_singleton.1 (hle hx)) (Ideal.mem_span_singleton.1 (hle hy))
      have hc : c = 0 := by
        have := Ideal.mem_span_singleton.1 (h2le h)
        rw [map_add, map_mul, map_mul, φk, φk, φa, φx, X_pow_dvd_iff] at this
        have c1 := this 1 (by norm_num)
        simpa [t3, coeff_X_pow] using c1
      refine ⟨?_, hc⟩
      rw [hc, map_zero, zero_mul, add_zero] at h
      rw [IsScalarTower.algebraMap_apply k R S, ← map_mul] at h
      obtain ⟨d, e, hde⟩ := Ideal.mem_span_pair.1 (sep t2 t3 _ h)
      have hv : (d.1 : k[X]) * (X ^ 3 * X ^ 3) + (e.1 : k[X]) * X ^ 2 = C b * X ^ 3 :=
        congrArg Subtype.val hde
      have := congrArg (fun p : k[X] => p.coeff 3) hv
      have h6 : (X:k[X]) ^ 3 * X ^ 3 = X ^ 6 := by ring
      rw [h6] at this
      simpa [coeff_mul_X_pow', coeffs _ e.2] using this.symm
