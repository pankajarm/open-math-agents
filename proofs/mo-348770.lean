import OMAStatements.S_mo_348770
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

namespace OMA.X348770

open OMA.S_mo_348770

lemma coeff_one_invert_toLaurent {R : Type} [CommRing R] (p : Polynomial R) :
    (invert (Polynomial.toLaurent p)).coeff 1 = 0 := by
  rw [invert_apply, coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp only [Nat.castEmbedding_apply] at hn
  omega

lemma intoInfinityChart_eq (R : Type) [CommRing R] :
    intoInfinityChart R = Spec.map (CommRingCat.ofHom
      ((invert (R := R)).toRingEquiv.toRingHom.comp Polynomial.toLaurent)) := by
  rw [intoInfinityChart, intoZeroChart, torusInversion]
  simp
  rfl

lemma restrict_mem (R : Type) [CommRing R] (s : Γ(projectiveLine R, ⊤)) :
    ∃ p : Polynomial R, restrictOverlap R s = invert (Polynomial.toLaurent p) := by
  have hc : overlap R = intoInfinityChart R ≫ infinityChart R := by
    let _ := projectiveLinePushout R
    exact pushout.condition
  refine ⟨(Scheme.ΓSpecIso _).hom ((infinityChart R).appTop s), ?_⟩
  rw [restrictOverlap, hc, Scheme.Hom.comp_appTop, intoInfinityChart_eq]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
      ((invert (R := R)).toRingEquiv.toRingHom.comp Polynomial.toLaurent))
  have h2 := congrArg (fun f => f.hom ((infinityChart R).appTop s)) this
  rw [Category.assoc, this]; rfl

lemma restrict_coeff (R : Type) [CommRing R] (s : Γ(projectiveLine R, ⊤)) :
    (restrictOverlap R s).coeff 1 = 0 := by
  obtain ⟨p, hp⟩ := restrict_mem R s
  rw [hp]; exact coeff_one_invert_toLaurent p

noncomputable def eUnit (k : Type) [CommRing k] : (LaurentPolynomial (DualNumber k))ˣ where
  val := 1 + C DualNumber.eps * T 1
  inv := 1 - C DualNumber.eps * T 1
  val_inv := by
    have : (C DualNumber.eps * T 1 : LaurentPolynomial (DualNumber k)) *
        (C DualNumber.eps * T 1) = 0 := by
      rw [show (C DualNumber.eps * T 1 : LaurentPolynomial (DualNumber k)) *
        (C DualNumber.eps * T 1) = C (DualNumber.eps * DualNumber.eps) * (T 1 * T 1) by
          rw [map_mul]; ring, DualNumber.eps_mul_eps, map_zero, zero_mul]
    linear_combination (-1 : LaurentPolynomial (DualNumber k)) * this
  inv_val := by
    have : (C DualNumber.eps * T 1 : LaurentPolynomial (DualNumber k)) *
        (C DualNumber.eps * T 1) = 0 := by
      rw [show (C DualNumber.eps * T 1 : LaurentPolynomial (DualNumber k)) *
        (C DualNumber.eps * T 1) = C (DualNumber.eps * DualNumber.eps) * (T 1 * T 1) by
          rw [map_mul]; ring, DualNumber.eps_mul_eps, map_zero, zero_mul]
    linear_combination (-1 : LaurentPolynomial (DualNumber k)) * this

lemma spec_e (k : Type) [Field k] : specialize k (eUnit k) = specialize k 1 := by
  rw [map_one]
  ext1
  simp only [specialize, eUnit, Units.coe_map, Units.val_one]
  rw [← single_eq_C_mul_T]
  change AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient k) _ = _
  rw [map_add, map_one,
    AddMonoidAlgebra.mapRingHom_single]
  have : dualNumberQuotient k DualNumber.eps = 0 := rfl
  rw [this, AddMonoidAlgebra.single_zero, add_zero]

end OMA.X348770

open OMA.S_mo_348770 OMA.X348770 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348770.main) := by
  intro h
  obtain ⟨v, hv⟩ := h (ZMod 2) 1 (eUnit (ZMod 2)) (spec_e (ZMod 2)).symm
  have h1 := congrArg (fun f : LaurentPolynomial (DualNumber (ZMod 2)) => f.coeff 1) hv
  simp only [Units.val_one, mul_one, eUnit] at h1
  have c1 : (C DualNumber.eps * T 1 : LaurentPolynomial (DualNumber (ZMod 2))).coeff 1 =
      DualNumber.eps := by
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have c2 : (1 : LaurentPolynomial (DualNumber (ZMod 2))).coeff 1 = 0 := by
    rw [← map_one C, C_apply]; simp
  rw [restrict_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, c1, c2, zero_add] at h1
  have := congrArg TrivSqZeroExt.snd h1
  simp at this
