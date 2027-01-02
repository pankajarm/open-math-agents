import OMAStatements.S_mo_256060_c2
import Mathlib

namespace P256060
open AlgebraicGeometry OMA.S_mo_256060_c2 Polynomial

lemma crit (X Y : Scheme.{0}) (f : X ⟶ Y) (y : Y) (hX : IrreducibleSpace X) :
    BaseChangeSurjective f y ↔ PreconnectedSpace {x : X // f x = y} := by
  constructor
  · intro H
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    classical
    let g : LocallyConstant {x : X // f x = y} ℤ := LocallyConstant.charFn ℤ hs
    obtain ⟨U, hU, hy, h, hh⟩ := H g
    have hpre : PreconnectedSpace {x : X // f x ∈ U} := by
      have : IsPreconnected (f ⁻¹' U) :=
        ((PreirreducibleSpace.isPreirreducible_univ (X := X)).open_subset
          (hU.preimage f.continuous) (Set.subset_univ _)).isPreconnected
      exact Subtype.preconnectedSpace this
    by_cases hne : s = ∅
    · exact Or.inl hne
    · right
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hne
      ext b
      simp only [Set.mem_univ, iff_true]
      have e : g b = g a := by
        rw [hh, hh]; exact h.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
      by_contra hb
      have h1 : g a = 1 := by simp [g, LocallyConstant.charFn, ha]
      have h0 : g b = 0 := by simp [g, LocallyConstant.charFn, hb]
      omega
  · intro H g
    refine ⟨Set.univ, isOpen_univ, trivial, ?_⟩
    by_cases hne : Nonempty {x : X // f x = y}
    · obtain ⟨a⟩ := hne
      exact ⟨LocallyConstant.const _ (g a), fun x =>
        g.isLocallyConstant.apply_eq_of_preconnectedSpace _ _⟩
    · exact ⟨0, fun x => (hne ⟨x⟩).elim⟩

instance fact5 : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).2 (Int.prime_iff_natAbs_prime.2 (by norm_num))

abbrev R : Type := Localization.AtPrime (Ideal.span {(5 : ℤ)})

lemma unitR (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (n : R) := by
  have := IsLocalization.map_units R
    (⟨n, by simpa [Ideal.primeCompl, Ideal.mem_span_singleton] using h⟩ : (Ideal.span {(5 : ℤ)}).primeCompl)
  simpa using this

noncomputable def toQ : R →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(5 : ℤ)}).primeCompl) (g := Int.castRingHom ℚ) (by
    rintro ⟨y, hy⟩
    refine IsUnit.mk0 _ ?_
    intro h
    apply hy
    have : y = 0 := by simpa using h
    simp [this])

noncomputable def toF : R →+* ZMod 5 :=
  IsLocalization.lift (M := (Ideal.span {(5 : ℤ)}).primeCompl) (g := Int.castRingHom (ZMod 5)) (by
    rintro ⟨y, hy⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine IsUnit.mk0 _ ?_
    intro h
    apply hy
    exact Ideal.mem_span_singleton.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd y 5).1 (by simpa using h)))

noncomputable abbrev F : R[X] := X ^ 2 + 1

lemma F_monic : F.Monic := by unfold F; monicity!
lemma F_deg : F.natDegree = 2 := by unfold F; compute_degree!

lemma F_irr : Irreducible F := by
  rw [F_monic.irreducible_iff_roots_eq_zero_of_degree_le_three F_deg.ge (F_deg.le.trans (by norm_num))]
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  have h : a ^ 2 + 1 = 0 := by simpa [F] using (mem_roots'.1 ha).2
  have := congrArg toQ h
  simp only [map_add, map_pow, map_one, map_zero] at this
  nlinarith [sq_nonneg (toQ a)]

instance : IsPrincipalIdealRing R := by
  refine ⟨fun J => ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (J.comap (algebraMap ℤ R))
  refine ⟨algebraMap ℤ R a, ?_⟩
  have h := IsLocalization.map_under (Ideal.span {(5 : ℤ)}).primeCompl R J
  have ha' : Ideal.under ℤ J = Ideal.span {a} := ha
  rw [ha', Ideal.map_span, Set.image_singleton] at h
  exact h.symm

abbrev S : Type := AdjoinRoot F

instance : IsDomain S := AdjoinRoot.isDomain_of_prime F_irr.prime

noncomputable def pair : StandardEtalePair R where
  f := F
  monic_f := F_monic
  g := 1
  cond := by
    obtain ⟨u, hu⟩ := (unitR 2 (by norm_num)).exists_left_inv
    refine ⟨-(C u * X), 1, 0, ?_⟩
    have : C u * (2 : R[X]) = 1 := by
      have h2 : (2 : R[X]) = C ((2 : ℤ) : R) := by rw [Int.cast_ofNat]; exact (map_ofNat C 2).symm
      rw [h2, ← C_mul, hu, C_1]
    simp [F]
    linear_combination (-X ^ 2) * this

instance : Algebra.Etale R S := by
  change Algebra.Etale R (AdjoinRoot pair.f)
  have e := pair.equivAwayAdjoinRoot
  have h1 : IsUnit (AdjoinRoot.mk pair.f pair.g) := by
    have : pair.g = 1 := rfl
    rw [this, map_one]; exact isUnit_one
  let e2 : AdjoinRoot pair.f ≃ₐ[AdjoinRoot pair.f] Localization.Away (AdjoinRoot.mk pair.f pair.g) :=
    IsLocalization.atUnit (AdjoinRoot pair.f) (Localization.Away (AdjoinRoot.mk pair.f pair.g)) _ h1
  exact Algebra.Etale.of_equiv (e.trans (e2.restrictScalars R).symm)

instance : Module.Finite R S := F_monic.finite_adjoinRoot

noncomputable abbrev φ : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)

noncomputable def ev (a : ZMod 5) (h : a ^ 2 + 1 = 0) : S →+* ZMod 5 :=
  AdjoinRoot.lift toF a (by simpa [F] using h)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

noncomputable def y : Spec (CommRingCat.of R) := PrimeSpectrum.comap toF ⊥

noncomputable def pt (a : ZMod 5) (h : a ^ 2 + 1 = 0) : Spec (CommRingCat.of S) :=
  PrimeSpectrum.comap (ev a h) ⊥

lemma pt_map (a : ZMod 5) (h : a ^ 2 + 1 = 0) : Spec.map φ (pt a h) = y := by
  change PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap (ev a h) ⊥) = PrimeSpectrum.comap toF ⊥
  rw [← PrimeSpectrum.comap_comp_apply]
  congr 1
  ext x
  simp [ev]

noncomputable abbrev ii : S := AdjoinRoot.root F

lemma ev_ii (a : ZMod 5) (h : a ^ 2 + 1 = 0) : ev a h ii = a := by simp [ev]

lemma ii_sq : ii ^ 2 + 1 = 0 := by
  have := AdjoinRoot.eval₂_root F
  simpa [F] using this

lemma fib5 (x : Spec (CommRingCat.of S)) (hx : Spec.map φ x = y) : (5 : S) ∈ x.asIdeal := by
  have h : (5 : R) ∈ (Spec.map φ x).asIdeal := by
    rw [hx]
    change toF 5 ∈ (⊥ : Ideal (ZMod 5))
    rw [map_ofNat]; exact (by decide : (5 : ZMod 5) = 0)
  have h' : algebraMap R S 5 ∈ x.asIdeal := h
  rwa [map_ofNat] at h'

lemma notconn : ¬ PreconnectedSpace {x : Spec (CommRingCat.of S) // Spec.map φ x = y} := by
  intro H
  rw [preconnectedSpace_iff_clopen] at H
  let s : Set {x : Spec (CommRingCat.of S) // Spec.map φ x = y} := {x | ii - 2 ∈ x.1.asIdeal}
  have hs : sᶜ = {x | ii + 2 ∈ x.1.asIdeal} := by
    ext x
    have h5 := fib5 x.1 x.2
    have hp := x.1.isPrime
    constructor
    · intro h
      have : (ii - 2) * (ii + 2) ∈ x.1.asIdeal := by
        have e : (ii - 2) * (ii + 2) = -5 := by linear_combination ii_sq
        rw [e]; exact neg_mem h5
      exact (hp.mem_or_mem this).resolve_left h
    · intro h h2
      have h4 : (4 : S) ∈ x.1.asIdeal := by
        have := sub_mem (show ii + 2 ∈ x.1.asIdeal from h) (show ii - 2 ∈ x.1.asIdeal from h2)
        ring_nf at this; exact this
      have := sub_mem h5 h4
      norm_num at this
      exact hp.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have cl : ∀ a : S, IsClosed {x : {x : Spec (CommRingCat.of S) // Spec.map φ x = y} | a ∈ x.1.asIdeal} := by
    intro a
    have : IsClosed (PrimeSpectrum.zeroLocus ({a} : Set S)) := PrimeSpectrum.isClosed_zeroLocus _
    have := this.preimage (continuous_subtype_val (p := fun x : PrimeSpectrum S => Spec.map φ x = y))
    have e : {x : {x : Spec (CommRingCat.of S) // Spec.map φ x = y} | a ∈ x.1.asIdeal} =
        (Subtype.val : {x : PrimeSpectrum S // Spec.map φ x = y} → PrimeSpectrum S) ⁻¹'
          PrimeSpectrum.zeroLocus ({a} : Set S) := by
      ext x; exact (Set.singleton_subset_iff (s := (x.1.asIdeal : Set S))).symm
    rw [e]; exact this
  have hc : IsClopen s := ⟨cl _, by rw [← isClosed_compl_iff, hs]; exact cl _⟩
  rcases H s hc with h | h
  · have : (⟨pt 2 (by decide), pt_map _ _⟩ : {x : Spec (CommRingCat.of S) // Spec.map φ x = y}) ∈ s := by
      change ev 2 _ (ii - 2) ∈ (⊥ : Ideal (ZMod 5))
      rw [map_sub, map_ofNat, ev_ii]; exact (by decide : (2 : ZMod 5) - 2 = 0)
    rw [h] at this; exact this
  · have : (⟨pt 3 (by decide), pt_map _ _⟩ : {x : Spec (CommRingCat.of S) // Spec.map φ x = y}) ∈ sᶜ := by
      rw [hs]
      change ev 3 _ (ii + 2) ∈ (⊥ : Ideal (ZMod 5))
      rw [map_add, map_ofNat, ev_ii]; exact (by decide : (3 : ZMod 5) + 2 = 0)
    rw [h] at this; exact this trivial

end P256060

open P256060 AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_256060_c2.main := by
  refine ⟨crit, Spec (CommRingCat.of S), Spec (CommRingCat.of R), Spec.map φ, y, ?_⟩
  have hirr : IrreducibleSpace (Spec (CommRingCat.of S)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum S))
  have het : Etale (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  have hfin : IsFinite (Spec.map φ) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  exact ⟨hirr, inferInstance, inferInstance, het, hfin, fun h => notconn ((crit _ _ _ _ hirr).1 h)⟩
