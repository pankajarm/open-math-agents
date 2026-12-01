import OMAStatements.S_mo_34829
import Mathlib

namespace OMA.S_mo_34829.Proof

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

/-- The base ring `R = ℚ[t] ⊕ ℚ ε` with `ε² = 0` and `t ε = 0`, representing the affine line
with an embedded point at `t = 0`. -/
private structure BaseRing where
  poly : Polynomial ℚ
  eps : ℚ

private lemma BaseRing.ext {a b : BaseRing} (h1 : a.poly = b.poly) (h2 : a.eps = b.eps) : a = b := by
  cases a; cases b; congr

private instance : Zero BaseRing := ⟨⟨0, 0⟩⟩
private instance : One BaseRing := ⟨⟨1, 0⟩⟩
private instance : Add BaseRing := ⟨fun x y => ⟨x.poly + y.poly, x.eps + y.eps⟩⟩
private instance : Neg BaseRing := ⟨fun x => ⟨-x.poly, -x.eps⟩⟩
private instance : Sub BaseRing := ⟨fun x y => ⟨x.poly - y.poly, x.eps - y.eps⟩⟩
private instance : Mul BaseRing :=
  ⟨fun x y => ⟨x.poly * y.poly, x.poly.eval 0 * y.eps + y.poly.eval 0 * x.eps⟩⟩

private instance : CommRing BaseRing where
  add_assoc a b c := BaseRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := BaseRing.ext (zero_add _) (zero_add _)
  add_zero a := BaseRing.ext (add_zero _) (add_zero _)
  add_comm a b := BaseRing.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := BaseRing.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := BaseRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := BaseRing.ext (mul_assoc _ _ _) (by
    change (a.poly * b.poly).eval 0 * c.eps + c.poly.eval 0 * (a.poly.eval 0 * b.eps + b.poly.eval 0 * a.eps) =
      a.poly.eval 0 * (b.poly.eval 0 * c.eps + c.poly.eval 0 * b.eps) + (b.poly * c.poly).eval 0 * a.eps
    simp only [Polynomial.eval_mul]
    ring)
  one_mul a := BaseRing.ext (one_mul _) (by
    change (1 : Polynomial ℚ).eval 0 * a.eps + a.poly.eval 0 * 0 = a.eps
    simp)
  mul_one a := BaseRing.ext (mul_one _) (by
    change a.poly.eval 0 * 0 + (1 : Polynomial ℚ).eval 0 * a.eps = a.eps
    simp)
  left_distrib a b c := BaseRing.ext (left_distrib _ _ _) (by
    change a.poly.eval 0 * (b.eps + c.eps) + (b.poly + c.poly).eval 0 * a.eps =
      (a.poly.eval 0 * b.eps + b.poly.eval 0 * a.eps) + (a.poly.eval 0 * c.eps + c.poly.eval 0 * a.eps)
    simp only [Polynomial.eval_add]
    ring)
  right_distrib a b c := BaseRing.ext (right_distrib _ _ _) (by
    change (a.poly + b.poly).eval 0 * c.eps + c.poly.eval 0 * (a.eps + b.eps) =
      (a.poly.eval 0 * c.eps + c.poly.eval 0 * a.eps) + (b.poly.eval 0 * c.eps + c.poly.eval 0 * b.eps)
    simp only [Polynomial.eval_add]
    ring)
  zero_mul a := BaseRing.ext (zero_mul _) (by
    change (0 : Polynomial ℚ).eval 0 * a.eps + a.poly.eval 0 * 0 = 0
    simp)
  mul_zero a := BaseRing.ext (mul_zero _) (by
    change a.poly.eval 0 * 0 + (0 : Polynomial ℚ).eval 0 * a.eps = 0
    simp)
  mul_comm a b := BaseRing.ext (mul_comm _ _) (by
    change a.poly.eval 0 * b.eps + b.poly.eval 0 * a.eps =
      b.poly.eval 0 * a.eps + a.poly.eval 0 * b.eps
    ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

private def tElem : BaseRing := ⟨Polynomial.X, 0⟩
private def epsElem : BaseRing := ⟨0, 1⟩

private lemma tElem_mul_epsElem : tElem * epsElem = 0 :=
  BaseRing.ext (by change (Polynomial.X : Polynomial ℚ) * 0 = 0; simp)
    (by change (Polynomial.X : Polynomial ℚ).eval 0 * 1 + (0 : Polynomial ℚ).eval 0 * 0 = 0; simp)

private lemma epsElem_ne_zero : epsElem ≠ 0 := by
  intro h
  have h1 : epsElem.eps = (0 : BaseRing).eps := congrArg BaseRing.eps h
  change (1 : ℚ) = 0 at h1
  norm_num at h1

private def projPoly : BaseRing →+* Polynomial ℚ where
  toFun x := x.poly
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma sq_eq_zero_of_poly_eq_zero {x : BaseRing} (hx : x.poly = 0) : x ^ 2 = 0 := by
  rw [sq]
  exact BaseRing.ext (by change x.poly * x.poly = 0; simp [hx])
    (by change x.poly.eval 0 * x.eps + x.poly.eval 0 * x.eps = 0; simp [hx])

private abbrev Poly2 := MvPolynomial (Fin 2) BaseRing
private abbrev 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) BaseRing

private instance : GradedRing 𝒜 := MvPolynomial.gradedAlgebra

private abbrev R₀ : Type := 𝒜 0

private def baseRingEquivR₀ : BaseRing ≃+* R₀ where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  invFun x := MvPolynomial.constantCoeff x.1
  left_inv r := MvPolynomial.constantCoeff_C (σ := Fin 2) r
  right_inv x := by
    apply Subtype.ext
    ext s
    rw [MvPolynomial.coeff_C]
    by_cases hs : s = 0
    · subst hs; simp [MvPolynomial.constantCoeff_eq]
    · rw [if_neg (Ne.symm hs)]
      symm
      by_contra hne
      have hdeg : ∑ i ∈ s.support, s i = 0 := by
        have hw := x.2 hne
        simpa [Finsupp.weight_apply, Finsupp.sum] using hw
      have hs0 : s = 0 := by
        ext k
        by_cases hk : s k = 0
        · exact hk
        · have hle : s k ≤ ∑ i ∈ s.support, s i :=
            Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hk)
          omega
      exact hs hs0
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

private def t₀ : R₀ := baseRingEquivR₀ tElem
private def ε₀ : R₀ := baseRingEquivR₀ epsElem

private lemma ε₀_ne_zero : ε₀ ≠ 0 := by
  intro h
  exact epsElem_ne_zero (baseRingEquivR₀.injective (by simpa [ε₀] using h))

private abbrev X₀ : Poly2 := MvPolynomial.X 0
private abbrev X₁ : Poly2 := MvPolynomial.X 1

private lemma X₀_mem : X₀ ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X BaseRing (0 : Fin 2)
private lemma X₁_mem : X₁ ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X BaseRing (1 : Fin 2)
private lemma tX₁_mem : MvPolynomial.C tElem * X₁ ∈ 𝒜 1 := by
  have h0 : MvPolynomial.C tElem ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C _ tElem
  simpa using SetLike.mul_mem_graded h0 X₁_mem

private def valRingHom (x : Submonoid Poly2) :
    HomogeneousLocalization 𝒜 x →+* Localization x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

private lemma val_fromZero (x : Submonoid Poly2) (r : R₀) :
    (HomogeneousLocalization.fromZeroRingHom 𝒜 x r).val = algebraMap Poly2 (Localization x) r.1 := by
  change Localization.mk r.1 1 = algebraMap Poly2 (Localization x) r.1
  exact Localization.mk_one_eq_algebraMap r.1

private instance : Algebra.FiniteType R₀ Poly2 := by
  refine Algebra.FiniteType.of_surjective
    (MvPolynomial.aeval (R := R₀) (fun i : Fin 2 => (MvPolynomial.X i : Poly2))) ?_
  intro p
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨MvPolynomial.C (baseRingEquivR₀ r), ?_⟩
    simp [baseRingEquivR₀]
  | add p q hp hq =>
    rcases hp with ⟨p', hp'⟩
    rcases hq with ⟨q', hq'⟩
    exact ⟨p' + q', by simp [hp', hq']⟩
  | mul_X p i hp =>
    rcases hp with ⟨p', hp'⟩
    exact ⟨p' * MvPolynomial.X i, by simp [hp']⟩

private lemma poly_finitePresentation (R : Type 0) [CommRing R] :
    (algebraMap R (Polynomial R)).FinitePresentation := by
  rw [RingHom.finitePresentation_algebraMap]
  have : Algebra.FinitePresentation R (MvPolynomial PUnit.{1} R) :=
    Algebra.FinitePresentation.mvPolynomial R R PUnit.{1}
  exact Algebra.FinitePresentation.equiv (MvPolynomial.uniqueAlgEquiv R PUnit.{1})

private lemma poly_flat (R : Type 0) [CommRing R] :
    (algebraMap R (Polynomial R)).Flat := by
  have : Module.Free R (Polynomial R) :=
    Module.Free.of_basis (Polynomial.basisMonomials R)
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private def awayEvalMap (i : Fin 2) : Poly2 →+* Polynomial R₀ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp baseRingEquivR₀.toRingHom)
    (fun k => if k = i then (1 : Polynomial R₀) else Polynomial.X)

private lemma awayEvalMap_self (i : Fin 2) : awayEvalMap i (MvPolynomial.X i) = 1 := by
  simp [awayEvalMap]

private lemma awayEvalMap_other (i : Fin 2) :
    awayEvalMap i (MvPolynomial.X (if i = 0 then 1 else 0)) = Polynomial.X := by
  fin_cases i <;> simp [awayEvalMap]

private lemma awayEvalMap_C (i : Fin 2) (r : BaseRing) :
    awayEvalMap i (MvPolynomial.C r) = Polynomial.C (baseRingEquivR₀ r) := by
  simp [awayEvalMap]

private lemma awayEvalMap_pow_one (i : Fin 2) (q : Submonoid.powers (MvPolynomial.X i : Poly2)) :
    awayEvalMap i q.1 = 1 := by
  rcases q with ⟨q, hq⟩
  rcases hq with ⟨n, hn⟩
  change awayEvalMap i q = 1
  rw [← hn, map_pow, awayEvalMap_self, one_pow]

private def awayLocToPoly (i : Fin 2) :
    Localization.Away (MvPolynomial.X i : Poly2) →+* Polynomial R₀ :=
  IsLocalization.Away.lift (MvPolynomial.X i)
    (show IsUnit (awayEvalMap i (MvPolynomial.X i)) by rw [awayEvalMap_self]; exact isUnit_one)

private def awayToPoly (i : Fin 2) :
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) →+* Polynomial R₀ :=
  (awayLocToPoly i).comp (valRingHom (Submonoid.powers (MvPolynomial.X i)))

private def awayZFrac (i : Fin 2) : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) :=
  HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X (if i = 0 then 1 else 0), MvPolynomial.isHomogeneous_X BaseRing _⟩,
        ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X BaseRing i⟩, ⟨1, by simp⟩⟩

private def awayFromPoly (i : Fin 2) :
    Polynomial R₀ →+* HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) :=
  Polynomial.eval₂RingHom (HomogeneousLocalization.fromZeroRingHom 𝒜 _) (awayZFrac i)

private lemma awayLocToPoly_algebraMap (i : Fin 2) (p : Poly2) :
    awayLocToPoly i (algebraMap Poly2 (Localization.Away (MvPolynomial.X i : Poly2)) p) =
      awayEvalMap i p := by
  exact IsLocalization.Away.lift_eq (x := (MvPolynomial.X i : Poly2))
    (show IsUnit (awayEvalMap i (MvPolynomial.X i)) by rw [awayEvalMap_self]; exact isUnit_one) p

private lemma awayLocToPoly_mk (i : Fin 2) (p : Poly2)
    (q : Submonoid.powers (MvPolynomial.X i : Poly2)) :
    awayLocToPoly i (Localization.mk p q) = awayEvalMap i p := by
  have hmul : Localization.mk p q *
      algebraMap Poly2 (Localization.Away (MvPolynomial.X i : Poly2)) q.1 =
      algebraMap Poly2 (Localization.Away (MvPolynomial.X i : Poly2)) p := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp [mul_comm]
  have h1 := congrArg (awayLocToPoly i) hmul
  rw [map_mul, awayLocToPoly_algebraMap, awayLocToPoly_algebraMap, awayEvalMap_pow_one i q,
    mul_one] at h1
  exact h1

private lemma awayToPoly_fromZero (i : Fin 2) (r : R₀) :
    awayToPoly i (HomogeneousLocalization.fromZeroRingHom 𝒜 _ r) = Polynomial.C r := by
  show awayLocToPoly i (HomogeneousLocalization.fromZeroRingHom 𝒜 _ r).val = Polynomial.C r
  rw [val_fromZero, awayLocToPoly_algebraMap]
  have hr : r.1 = MvPolynomial.C (baseRingEquivR₀.symm r) :=
    (congrArg Subtype.val (baseRingEquivR₀.apply_symm_apply r)).symm
  rw [hr, awayEvalMap_C, baseRingEquivR₀.apply_symm_apply]

private lemma awayToPoly_zFrac (i : Fin 2) :
    awayToPoly i (awayZFrac i) = Polynomial.X := by
  show awayLocToPoly i (awayZFrac i).val = Polynomial.X
  rw [awayZFrac, HomogeneousLocalization.val_mk, awayLocToPoly_mk, awayEvalMap_other]

private lemma awayToPoly_comp_fromPoly (i : Fin 2) :
    (awayToPoly i).comp (awayFromPoly i) = RingHom.id (Polynomial R₀) := by
  apply Polynomial.ringHom_ext
  · intro r
    change awayToPoly i (Polynomial.eval₂ (HomogeneousLocalization.fromZeroRingHom 𝒜 _)
      (awayZFrac i) (Polynomial.C r)) = Polynomial.C r
    rw [Polynomial.eval₂_C]
    exact awayToPoly_fromZero i r
  · change awayToPoly i (Polynomial.eval₂ (HomogeneousLocalization.fromZeroRingHom 𝒜 _)
      (awayZFrac i) Polynomial.X) = Polynomial.X
    rw [Polynomial.eval₂_X]
    exact awayToPoly_zFrac i

private lemma awayFromPoly_toPoly (i : Fin 2)
    (x : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) :
    awayFromPoly i (awayToPoly i x) = x := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hXi : (MvPolynomial.X i : Poly2) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X BaseRing i
  obtain ⟨⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqmem⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
  rcases hqmem with ⟨n, hn⟩
  have hq_eq : q = (MvPolynomial.X i) ^ n := hn.symm
  have hd_eq : d = n := by
    by_cases h0 : (MvPolynomial.X i : Poly2) ^ n = 0
    · exfalso
      have h10 : (1 : BaseRing) = 0 := by
        have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : BaseRing))) h0
        simpa using this
      have := congrArg BaseRing.poly h10
      change (1 : Polynomial ℚ) = 0 at this
      exact one_ne_zero this
    · have hmem : (MvPolynomial.X i : Poly2) ^ n ∈ 𝒜 n := by
        simpa using SetLike.pow_mem_graded n hXi
      have hq' : (MvPolynomial.X i : Poly2) ^ n ∈ 𝒜 d := hq_eq ▸ hq
      by_contra hne
      exact h0 ((DirectSum.decompose_of_mem_same 𝒜 hq').symm.trans
        (DirectSum.decompose_of_mem_ne 𝒜 hmem (Ne.symm hne)))
  subst d
  have hq_sub : q ∈ Submonoid.powers (MvPolynomial.X i : Poly2) := ⟨n, hn⟩
  show awayFromPoly i (awayLocToPoly i (Localization.mk p ⟨q, hq_sub⟩)) = _
  rw [awayLocToPoly_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk]
  have hp_sum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) :=
    MvPolynomial.as_sum p
  have hp_deg : ∀ s ∈ p.support, s i + s j = n := by
    intro s hs
    have hdeg : ∑ k ∈ s.support, s k = n := by
      have hw := hp (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    have htot : ∑ k : Fin 2, s k = n := by
      rw [← hdeg]
      exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk =>
        Finsupp.notMem_support_iff.mp hk).symm
    fin_cases i
    · simpa [j, Fin.sum_univ_two] using htot
    · simpa [j, Fin.sum_univ_two, add_comm] using htot
  have hterm : ∀ s ∈ p.support,
      (awayFromPoly i (awayEvalMap i (MvPolynomial.monomial s (p.coeff s)))).val =
        Localization.mk (MvPolynomial.monomial s (p.coeff s)) ⟨q, hq_sub⟩ := by
    intro s hs
    have hdeg := hp_deg s hs
    have hev : awayEvalMap i (MvPolynomial.monomial s (p.coeff s)) =
        Polynomial.C (baseRingEquivR₀ (p.coeff s)) * Polynomial.X ^ (s j) := by
      rw [MvPolynomial.monomial_eq]
      simp only [map_mul, awayEvalMap_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      fin_cases i
      · simp [j, Fin.prod_univ_two, awayEvalMap]
      · simp [j, Fin.prod_univ_two, awayEvalMap]
    rw [hev, map_mul, map_pow]
    have hC : awayFromPoly i (Polynomial.C (baseRingEquivR₀ (p.coeff s))) =
        HomogeneousLocalization.fromZeroRingHom 𝒜 _ (baseRingEquivR₀ (p.coeff s)) := by
      show Polynomial.eval₂ _ _ (Polynomial.C _) = _
      exact Polynomial.eval₂_C _ _
    have hX : awayFromPoly i Polynomial.X = awayZFrac i := by
      show Polynomial.eval₂ _ _ Polynomial.X = _
      exact Polynomial.eval₂_X _ _
    rw [hC, hX, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      val_fromZero, awayZFrac, HomogeneousLocalization.val_mk,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hq_eq, ← hdeg, pow_add]
    fin_cases i
    · simp [j, Fin.prod_univ_two, baseRingEquivR₀]; ring
    · simp [j, Fin.prod_univ_two, baseRingEquivR₀]; ring
  have hsumL : (awayFromPoly i (awayEvalMap i p)).val =
      ∑ s ∈ p.support, (awayFromPoly i (awayEvalMap i (MvPolynomial.monomial s (p.coeff s)))).val := by
    conv_lhs => rw [hp_sum]
    rw [map_sum, map_sum]
    change (valRingHom (Submonoid.powers (MvPolynomial.X i))) _ = _
    rw [map_sum]
    rfl
  rw [hsumL, Finset.sum_congr rfl hterm]
  change _ = Localization.mk p ⟨q, hq_sub⟩
  conv_rhs => rw [hp_sum]
  clear hterm hsumL
  induction p.support using Finset.cons_induction with
  | empty => simp [Localization.mk_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih, Localization.add_mk_self]

private def awayXEquivPoly (i : Fin 2) :
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) ≃+* Polynomial R₀ where
  toFun := awayToPoly i
  invFun := awayFromPoly i
  left_inv := awayFromPoly_toPoly i
  right_inv p := DFunLike.congr_fun (awayToPoly_comp_fromPoly i) p
  map_mul' := (awayToPoly i).map_mul
  map_add' := (awayToPoly i).map_add

private lemma awayXEquivPoly_fromZero (i : Fin 2) (r : R₀) :
    awayXEquivPoly i (HomogeneousLocalization.fromZeroRingHom 𝒜 _ r) = Polynomial.C r :=
  awayToPoly_fromZero i r

private lemma awayXEquivPoly_zFrac (i : Fin 2) :
    awayXEquivPoly i (awayZFrac i) = Polynomial.X :=
  awayToPoly_zFrac i

private lemma irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      Ideal.span (Set.range (fun i : Fin 2 => (MvPolynomial.X i : Poly2))) := by
  classical
  intro p hp
  have hconst : MvPolynomial.constantCoeff p = 0 := by
    have h0 : (DirectSum.decompose 𝒜 p 0).1 = 0 := by
      simpa [GradedRing.proj_apply] using (HomogeneousIdeal.mem_irrelevant_iff 𝒜 p).mp hp
    have heq : (DirectSum.decompose 𝒜 p 0).1 = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      have hdecomp : p = ∑ d ∈ (DirectSum.decompose 𝒜 p).support, (DirectSum.decompose 𝒜 p d).1 :=
        (DirectSum.sum_support_decompose 𝒜 p).symm
      have hc := congrArg MvPolynomial.constantCoeff hdecomp
      rw [map_sum] at hc
      have hsum : ∑ d ∈ (DirectSum.decompose 𝒜 p).support,
          MvPolynomial.constantCoeff (DirectSum.decompose 𝒜 p d).1 =
          MvPolynomial.constantCoeff (DirectSum.decompose 𝒜 p 0).1 := by
        by_cases hmem : (0 : ℕ) ∈ (DirectSum.decompose 𝒜 p).support
        · rw [Finset.sum_eq_single 0]
          · intro d _ hd0
            have hd : (DirectSum.decompose 𝒜 p d).1.IsHomogeneous d := (DirectSum.decompose 𝒜 p d).2
            rw [MvPolynomial.constantCoeff_eq]
            by_contra hne
            have hdeg := hd hne
            simp at hdeg
            exact hd0 hdeg.symm
          · intro h; exact absurd hmem h
        · rw [Finset.sum_eq_zero]
          · have hz : DirectSum.decompose 𝒜 p 0 = 0 := by
              simpa [DFinsupp.mem_support_toFun] using hmem
            simp [hz]
          · intro d hd
            have hd0 : d ≠ 0 := fun h => hmem (h ▸ hd)
            have hdg : (DirectSum.decompose 𝒜 p d).1.IsHomogeneous d := (DirectSum.decompose 𝒜 p d).2
            rw [MvPolynomial.constantCoeff_eq]
            by_contra hne
            have hdeg := hdg hne
            simp at hdeg
            exact hd0 hdeg.symm
      rw [hsum] at hc
      have h0_eq : (DirectSum.decompose 𝒜 p 0).1 =
          MvPolynomial.C (MvPolynomial.constantCoeff (DirectSum.decompose 𝒜 p 0).1) := by
        have := baseRingEquivR₀.right_inv (DirectSum.decompose 𝒜 p 0)
        exact (congrArg Subtype.val this).symm
      rw [h0_eq, ← hc]
    have hC0 : MvPolynomial.C (MvPolynomial.constantCoeff p) = (0 : Poly2) := by
      rw [← heq, h0]
    simpa using congrArg MvPolynomial.constantCoeff hC0
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun s hs => ?_
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    have : MvPolynomial.coeff 0 p = 0 := by simpa [MvPolynomial.constantCoeff_eq] using hconst
    exact MvPolynomial.mem_support_iff.mp hs this
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, s k ≠ 0 := by
    by_contra h
    push Not at h
    exact hs0 (Finsupp.ext h)
  have hmon : MvPolynomial.monomial s (p.coeff s) =
      MvPolynomial.monomial (s - Finsupp.single k 1) (p.coeff s) * MvPolynomial.X k := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (p.coeff s)) ?_
    ext j
    by_cases hjk : j = k
    · subst hjk; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [hjk]
  rw [hmon]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

private abbrev projCover : (Proj 𝒜).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 (fun i : Fin 2 => (MvPolynomial.X i : Poly2))
    (m := fun _ => 1) (fun i => MvPolynomial.isHomogeneous_X BaseRing i) (fun _ => Nat.one_pos)
    irrelevant_le_span_X

private lemma flat_proj_toSpecZero : Flat (Proj.toSpecZero 𝒜) := by
  have : ∀ i : projCover.openCover.I₀, IsAffine (projCover.openCover.X i) := fun i =>
    inferInstanceAs (IsAffine (Spec (projCover.X i)))
  refine (HasRingHomProperty.iff_of_source_openCover (P := @Flat) projCover.openCover).mpr fun i => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  let i' : Fin 2 := i
  have hi_mem : (MvPolynomial.X i' : Poly2) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X BaseRing i'
  change Flat (Proj.awayι 𝒜 (MvPolynomial.X i') hi_mem
    Nat.one_pos ≫ Proj.toSpecZero 𝒜)
  rw [Proj.awayι_toSpecZero, Flat.SpecMap_iff]
  have heq : (HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (MvPolynomial.X i' : Poly2))) =
      (awayXEquivPoly i').symm.toRingHom.comp (algebraMap R₀ (Polynomial R₀)) := by
    apply RingHom.ext; intro r
    apply (awayXEquivPoly i').injective
    simp [awayXEquivPoly_fromZero]
  change (HomogeneousLocalization.fromZeroRingHom 𝒜 _).Flat
  rw [heq]
  exact RingHom.Flat.comp (poly_flat R₀)
    (RingHom.Flat.of_bijective (awayXEquivPoly i').symm.bijective)

private lemma lfp_proj_toSpecZero : LocallyOfFinitePresentation (Proj.toSpecZero 𝒜) := by
  have : ∀ i : projCover.openCover.I₀, IsAffine (projCover.openCover.X i) := fun i =>
    inferInstanceAs (IsAffine (Spec (projCover.X i)))
  refine (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFinitePresentation)
    projCover.openCover).mpr fun i => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  let i' : Fin 2 := i
  have hi_mem : (MvPolynomial.X i' : Poly2) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X BaseRing i'
  change LocallyOfFinitePresentation (Proj.awayι 𝒜 (MvPolynomial.X i')
    hi_mem Nat.one_pos ≫ Proj.toSpecZero 𝒜)
  rw [Proj.awayι_toSpecZero, LocallyOfFinitePresentation.SpecMap_iff]
  have heq : (HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (MvPolynomial.X i' : Poly2))) =
      (awayXEquivPoly i').symm.toRingHom.comp (algebraMap R₀ (Polynomial R₀)) := by
    apply RingHom.ext; intro r
    apply (awayXEquivPoly i').injective
    simp [awayXEquivPoly_fromZero]
  change (HomogeneousLocalization.fromZeroRingHom 𝒜 _).FinitePresentation
  rw [heq]
  exact (RingHom.FinitePresentation.of_bijective (awayXEquivPoly i').symm.bijective).comp
    (poly_finitePresentation R₀)

private def tensorPolyEquiv (K : Type 0) [Field K] [Algebra R₀ K] :
    TensorProduct R₀ (Polynomial R₀) K ≃+* Polynomial K := by
  let toPoly : TensorProduct R₀ (Polynomial R₀) K →+* Polynomial K :=
    (Algebra.TensorProduct.lift
      (Polynomial.mapAlgHom (Algebra.ofId R₀ K))
      ((Algebra.ofId K (Polynomial K)).restrictScalars R₀)
      (fun _ _ => Commute.all _ _)).toRingHom
  let fromPoly : Polynomial K →+* TensorProduct R₀ (Polynomial R₀) K :=
    Polynomial.eval₂RingHom'
      (Algebra.TensorProduct.includeRight (R := R₀) (A := Polynomial R₀) (B := K)).toRingHom
      ((Polynomial.X : Polynomial R₀) ⊗ₜ[R₀] (1 : K))
      (fun k => by
        show ((1 : Polynomial R₀) ⊗ₜ[R₀] k) * ((Polynomial.X : Polynomial R₀) ⊗ₜ[R₀] (1 : K)) =
          ((Polynomial.X : Polynomial R₀) ⊗ₜ[R₀] (1 : K)) * ((1 : Polynomial R₀) ⊗ₜ[R₀] k)
        simp [Algebra.TensorProduct.tmul_mul_tmul])
  have hright : ∀ p : Polynomial K, toPoly (fromPoly p) = p := by
    have hcomp : toPoly.comp fromPoly = RingHom.id (Polynomial K) := by
      apply Polynomial.ringHom_ext
      · intro k
        change toPoly (Polynomial.eval₂ _ _ (Polynomial.C k)) = Polynomial.C k
        rw [Polynomial.eval₂_C]
        show toPoly ((1 : Polynomial R₀) ⊗ₜ[R₀] k) = Polynomial.C k
        simp [toPoly]
      · change toPoly (Polynomial.eval₂ _ _ Polynomial.X) = Polynomial.X
        rw [Polynomial.eval₂_X]
        show toPoly ((Polynomial.X : Polynomial R₀) ⊗ₜ[R₀] (1 : K)) = Polynomial.X
        simp [toPoly]
    intro p
    exact DFunLike.congr_fun hcomp p
  have hleft : ∀ x : TensorProduct R₀ (Polynomial R₀) K, fromPoly (toPoly x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul p k =>
      change fromPoly (Polynomial.map (algebraMap R₀ K) p * Polynomial.C k) = p ⊗ₜ[R₀] k
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [Polynomial.map_add, add_mul, map_add, TensorProduct.add_tmul, hp, hq]
      | monomial n r =>
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, map_mul, map_mul, map_pow]
        have hC : ∀ c : K, fromPoly (Polynomial.C c) = (1 : Polynomial R₀) ⊗ₜ[R₀] c := fun c =>
          Polynomial.eval₂_C _ _
        have hX : fromPoly Polynomial.X = (Polynomial.X : Polynomial R₀) ⊗ₜ[R₀] (1 : K) :=
          Polynomial.eval₂_X _ _
        rw [hC, hC, hX]
        have h1 : (1 : Polynomial R₀) ⊗ₜ[R₀] (algebraMap R₀ K r) =
            (Polynomial.C r) ⊗ₜ[R₀] (1 : K) := by
          have hCr : Polynomial.C r = r • (1 : Polynomial R₀) := by
            rw [Algebra.smul_def, mul_one]; rfl
          have hKr : algebraMap R₀ K r = r • (1 : K) := by
            rw [Algebra.smul_def, mul_one]
          rw [hCr, hKr]
          exact (TensorProduct.smul_tmul r (1 : Polynomial R₀) (1 : K)).symm
        have hpow : ((Polynomial.X : Polynomial R₀) ⊗ₜ[R₀] (1 : K)) ^ n =
            ((Polynomial.X : Polynomial R₀) ^ n) ⊗ₜ[R₀] (1 : K) := by
          rw [Algebra.TensorProduct.tmul_pow, one_pow]
        rw [h1, hpow, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, mul_one]
  exact
    { toFun := toPoly
      invFun := fromPoly
      left_inv := hleft
      right_inv := hright
      map_mul' := toPoly.map_mul
      map_add' := toPoly.map_add }

private lemma connectedSpace_of_iso {A B : Scheme.{0}} (e : A ≅ B) [ConnectedSpace B] :
    ConnectedSpace A := by
  rw [connectedSpace_iff_univ]
  have h := isConnected_range (f := (Scheme.homeoOfIso e).symm) (Scheme.homeoOfIso e).symm.continuous
  rwa [Set.range_eq_univ.mpr (Scheme.homeoOfIso e).symm.surjective] at h

private abbrev SSch : Scheme.{0} := Spec (.of R₀)
private abbrev PSch : Scheme.{0} := Proj 𝒜
private abbrev πMap : PSch ⟶ SSch := Proj.toSpecZero 𝒜

private instance : Flat πMap := flat_proj_toSpecZero
private instance : LocallyOfFinitePresentation πMap := lfp_proj_toSpecZero
private instance : IsProper πMap := inferInstance

private abbrev UOpen : SSch.Opens := PrimeSpectrum.basicOpen t₀
private abbrev V₀Open : PSch.Opens := Proj.basicOpen 𝒜 X₀
private abbrev V₁Open : PSch.Opens := Proj.basicOpen 𝒜 X₁
private abbrev V₁'Open : PSch.Opens := Proj.basicOpen 𝒜 (MvPolynomial.C tElem * X₁)
private abbrev WOpen : PSch.Opens := V₀Open ⊔ V₁'Open
private abbrev XSch : Scheme.{0} := WOpen.toScheme
private abbrev fMap : XSch ⟶ SSch := WOpen.ι ≫ πMap

private lemma hU_dense : Dense (UOpen : Set SSch) := by
  have hkerPrime : (RingHom.ker projPoly).IsPrime := RingHom.ker_isPrime projPoly
  let p₀ : PrimeSpectrum R₀ :=
    ⟨Ideal.comap baseRingEquivR₀.symm.toRingHom (RingHom.ker projPoly),
      Ideal.comap_isPrime baseRingEquivR₀.symm.toRingHom (RingHom.ker projPoly)⟩
  have hp₀_mem : p₀ ∈ (UOpen : Set SSch) := by
    show t₀ ∉ p₀.asIdeal
    simp only [p₀, Ideal.mem_comap, RingHom.mem_ker, t₀]
    change projPoly (baseRingEquivR₀.symm (baseRingEquivR₀ tElem)) ≠ 0
    rw [baseRingEquivR₀.symm_apply_apply]
    exact Polynomial.X_ne_zero
  have hp₀_le : ∀ q : PrimeSpectrum R₀, p₀.asIdeal ≤ q.asIdeal := by
    intro q r hr
    simp only [p₀, Ideal.mem_comap, RingHom.mem_ker] at hr
    have hsq : r ^ 2 = 0 := by
      apply baseRingEquivR₀.symm.injective
      rw [map_pow, map_zero]
      exact sq_eq_zero_of_poly_eq_zero hr
    have : r ^ 2 ∈ q.asIdeal := by rw [hsq]; exact q.asIdeal.zero_mem
    exact q.isPrime.mem_of_pow_mem 2 this
  rw [dense_iff_closure_eq]
  ext q
  simp only [Set.mem_univ, iff_true]
  rw [mem_closure_iff]
  intro V hV hqV
  refine ⟨p₀, ?_, hp₀_mem⟩
  have hspec : p₀ ⤳ q := (PrimeSpectrum.le_iff_specializes p₀ q).mp (hp₀_le q)
  exact hspec.mem_open hV hqV

private lemma hV₁'_eq : V₁'Open = V₁Open ⊓ πMap ⁻¹ᵁ UOpen := by
  have hle : V₁'Open ≤ V₁Open := by
    have hmul : V₁'Open = Proj.basicOpen 𝒜 (MvPolynomial.C tElem) ⊓ V₁Open :=
      Proj.basicOpen_mul 𝒜 (MvPolynomial.C tElem) X₁
    rw [hmul]; exact inf_le_right
  have helem : HomogeneousLocalization.Away.isLocalizationElem (𝒜 := 𝒜) X₁_mem tX₁_mem =
      HomogeneousLocalization.fromZeroRingHom 𝒜 _ t₀ := by
    apply HomogeneousLocalization.val_injective
    rw [val_fromZero, ← Localization.mk_one_eq_algebraMap]
    change Localization.mk ((MvPolynomial.C tElem * X₁) ^ 1) ⟨X₁ ^ 1, _⟩ =
      Localization.mk (MvPolynomial.C tElem) 1
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp [mul_comm]
  ext x
  by_cases hx : x ∈ V₁Open
  · have hx' : x ∈ (Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos).opensRange := by
      rw [Proj.opensRange_awayι]; exact hx
    rcases hx' with ⟨a, rfl⟩
    have h1 : Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos a ∈ V₁'Open ↔
        a ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers X₁) t₀) := by
      have hpre := Proj.awayι_preimage_basicOpen 𝒜 X₁_mem Nat.one_pos tX₁_mem Nat.one_pos
      rw [helem] at hpre
      exact SetLike.ext_iff.mp hpre a
    have h2 : Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos a ∈ πMap ⁻¹ᵁ UOpen ↔
        a ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers X₁) t₀) := by
      have heq := Proj.awayι_toSpecZero 𝒜 X₁ X₁_mem Nat.one_pos
      change (Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos ≫ Proj.toSpecZero 𝒜) a ∈
          PrimeSpectrum.basicOpen t₀ ↔ _
      rw [heq]
      rfl
    change Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos a ∈ V₁'Open ↔
      Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos a ∈ V₁Open ∧
      Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos a ∈ πMap ⁻¹ᵁ UOpen
    rw [h1, h2]
    tauto
  · change x ∈ V₁'Open ↔ x ∈ V₁Open ∧ x ∈ πMap ⁻¹ᵁ UOpen
    exact ⟨fun h => absurd (hle h) hx, fun h => absurd h.1 hx⟩

private lemma hV_top : V₀Open ⊔ V₁Open = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top 𝒜 (fun i : Fin 2 => (MvPolynomial.X i : Poly2))
    irrelevant_le_span_X
  ext x
  change (x ∈ Proj.basicOpen 𝒜 X₀ ∨ x ∈ Proj.basicOpen 𝒜 X₁) ↔ True
  simp only [iff_true]
  have hx : x ∈ ⨆ i : Fin 2, Proj.basicOpen 𝒜 (MvPolynomial.X i) := by rw [h]; trivial
  rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

private instance instLfpF : LocallyOfFinitePresentation fMap := inferInstance
private instance instFlatF : Flat fMap := inferInstance
private instance instSepF : IsSeparated fMap := inferInstance

private instance : CompactSpace XSch := by
  have h1 : IsCompact (V₀Open : Set PSch) := (Proj.isAffineOpen_basicOpen 𝒜 X₀ X₀_mem Nat.one_pos).isCompact
  have h2 : IsCompact (V₁'Open : Set PSch) := (Proj.isAffineOpen_basicOpen 𝒜 _ tX₁_mem Nat.one_pos).isCompact
  have hcomp : IsCompact (WOpen : Set PSch) := h1.union h2
  refine ⟨?_⟩
  rw [WOpen.ι.isOpenEmbedding.isCompact_iff, Set.image_univ, Scheme.Opens.range_ι]
  exact hcomp

private instance instQcF : QuasiCompact fMap := by
  have hterm : QuasiCompact (terminal.from XSch) :=
    (compactSpace_iff_quasiCompact XSch).mp inferInstance
  have hcomp : fMap ≫ terminal.from SSch = terminal.from XSch := Subsingleton.elim _ _
  rw [← hcomp] at hterm
  exact QuasiCompact.of_comp fMap (terminal.from SSch)

private def ι₀Map : Spec (.of (HomogeneousLocalization.Away 𝒜 X₀)) ⟶ XSch :=
  IsOpenImmersion.lift WOpen.ι (Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos) (by
    rw [Scheme.Opens.range_ι, Set.range_subset_iff]
    intro x
    have hx : Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos x ∈ Proj.basicOpen 𝒜 X₀ := by
      rw [← Proj.opensRange_awayι 𝒜 X₀ X₀_mem Nat.one_pos]
      exact ⟨x, rfl⟩
    exact Or.inl hx)

private def ι₁Map : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.C tElem * X₁))) ⟶ XSch :=
  IsOpenImmersion.lift WOpen.ι (Proj.awayι 𝒜 (MvPolynomial.C tElem * X₁) tX₁_mem Nat.one_pos) (by
    rw [Scheme.Opens.range_ι, Set.range_subset_iff]
    intro x
    have hx : Proj.awayι 𝒜 (MvPolynomial.C tElem * X₁) tX₁_mem Nat.one_pos x ∈
        Proj.basicOpen 𝒜 (MvPolynomial.C tElem * X₁) := by
      rw [← Proj.opensRange_awayι 𝒜 _ tX₁_mem Nat.one_pos]
      exact ⟨x, rfl⟩
    exact Or.inr hx)

private lemma hι₀_fac : ι₀Map ≫ WOpen.ι = Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos :=
  IsOpenImmersion.lift_fac _ _ _

private lemma hι₁_fac : ι₁Map ≫ WOpen.ι = Proj.awayι 𝒜 (MvPolynomial.C tElem * X₁) tX₁_mem Nat.one_pos :=
  IsOpenImmersion.lift_fac _ _ _

private instance : IsOpenImmersion ι₀Map := by
  dsimp only [ι₀Map]; infer_instance

private instance : IsOpenImmersion ι₁Map := by
  dsimp only [ι₁Map]; infer_instance

private lemma hι₀_f : ι₀Map ≫ fMap =
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 _)) := by
  rw [← Category.assoc, hι₀_fac, Proj.awayι_toSpecZero]

private lemma hι₁_f : ι₁Map ≫ fMap =
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 _)) := by
  rw [← Category.assoc, hι₁_fac, Proj.awayι_toSpecZero]

private lemma specMap_comp_ofHom {A B C : Type 0} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]
  rfl

private lemma specMap_ofHom_eq {A B : Type 0} [CommRing A] [CommRing B]
    {f g : A →+* B} (h : f = g) :
    Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g) := by
  subst h; rfl

private lemma ringHom_eq_of_specMap_eq {A B : Type 0} [CommRing A] [CommRing B]
    {f g : A →+* B} (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) :
    f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private instance instSurjF : Surjective fMap := by
  refine ⟨fun s => ?_⟩
  let ev0 : Polynomial R₀ →+* R₀ := Polynomial.evalRingHom 0
  let sec : SSch ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜 X₀)) :=
    Spec.map (CommRingCat.ofHom (ev0.comp (awayXEquivPoly 0).toRingHom))
  have hsec : sec ≫ (ι₀Map ≫ fMap) = 𝟙 SSch := by
    rw [hι₀_f, specMap_comp_ofHom, ← Spec.map_id]
    have hcomp : (ev0.comp (awayXEquivPoly 0).toRingHom).comp
        (HomogeneousLocalization.fromZeroRingHom 𝒜 _) = RingHom.id R₀ := by
      apply RingHom.ext; intro r
      change ev0 (awayXEquivPoly 0 (HomogeneousLocalization.fromZeroRingHom 𝒜 _ r)) = r
      rw [awayXEquivPoly_fromZero]
      simp [ev0]
    exact specMap_ofHom_eq hcomp
  refine ⟨ι₀Map (sec s), ?_⟩
  have := congrArg (fun m : SSch ⟶ SSch => m s) hsec
  simpa [Scheme.Hom.comp_apply] using this

private lemma hpre_le : πMap ⁻¹ᵁ UOpen ≤ WOpen := by
  intro x hx
  have hmem : x ∈ V₀Open ⊔ V₁Open := by rw [hV_top]; trivial
  rcases hmem with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (hV₁'_eq.symm ▸ ⟨h1, hx⟩)

private lemma hfU_proper : IsProper (fMap ∣_ UOpen) := by
  let eU : (fMap ⁻¹ᵁ UOpen).toScheme ≅ (πMap ⁻¹ᵁ UOpen).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((fMap ⁻¹ᵁ UOpen).ι ≫ WOpen.ι) (πMap ⁻¹ᵁ UOpen).ι (by
      ext x
      simp only [Set.mem_range, Scheme.Opens.range_ι]
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        refine ⟨⟨⟨x, hpre_le hx⟩, hx⟩, rfl⟩)
  have hcomm : eU.hom ≫ (πMap ∣_ UOpen) = fMap ∣_ UOpen := by
    rw [← cancel_mono UOpen.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι]
    change (eU.hom ≫ (πMap ⁻¹ᵁ UOpen).ι) ≫ πMap = (fMap ⁻¹ᵁ UOpen).ι ≫ WOpen.ι ≫ πMap
    rw [IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc]
  rw [← hcomm]
  have : IsProper (πMap ∣_ UOpen) := inferInstance
  exact inferInstance

private lemma hchart_iso (i : Fin 2) ⦃K : Type 0⦄ [Field K] (y : Spec (.of K) ⟶ SSch) :
    Nonempty (pullback (Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X BaseRing i)
      Nat.one_pos ≫ πMap) y ≅ Spec (.of (Polynomial K))) := by
  let ψ : R₀ →+* K := (Spec.preimage y).hom
  have hy_eq : y = Spec.map (CommRingCat.ofHom ψ) := (Spec.map_preimage y).symm
  let : Algebra R₀ K := ψ.toAlgebra
  have hpi : Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X BaseRing i)
      Nat.one_pos ≫ πMap =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 _)) :=
    Proj.awayι_toSpecZero 𝒜 _ _ _
  have hiso1 : pullback (Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X BaseRing i)
      Nat.one_pos ≫ πMap) y ≅
      Spec (.of (TensorProduct R₀ (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) K)) := by
    rw [hpi, hy_eq]
    exact pullbackSpecIso R₀ (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) K
  let e1 : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) ≃ₐ[R₀] Polynomial R₀ :=
    AlgEquiv.ofRingEquiv (f := awayXEquivPoly i) (fun r => awayXEquivPoly_fromZero i r)
  have : IsScalarTower R₀ R₀ (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) :=
    IsScalarTower.mk fun a b c => by simp [Algebra.smul_def, mul_assoc]
  let e2 : TensorProduct R₀ (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) K ≃+*
      TensorProduct R₀ (Polynomial R₀) K :=
    (Algebra.TensorProduct.congr e1 (AlgEquiv.refl : K ≃ₐ[R₀] K)).toRingEquiv
  let e3 : TensorProduct R₀ (Polynomial R₀) K ≃+* Polynomial K := tensorPolyEquiv K
  exact ⟨hiso1 ≪≫ Scheme.Spec.mapIso ((e2.trans e3).toCommRingCatIso.symm.op)⟩

private lemma hpb_Z₀ ⦃K : Type 0⦄ [Field K] (y : Spec (.of K) ⟶ SSch)
    ⦃Z : Scheme.{0}⦄ (fst : Z ⟶ XSch) (snd : Z ⟶ Spec (.of K))
    (hpb : IsPullback fst snd fMap y) :
    Nonempty ((((fst ≫ WOpen.ι) ⁻¹ᵁ V₀Open) : Z.Opens).toScheme ≅ Spec (.of (Polynomial K))) := by
  let Z₀ : Z.Opens := (fst ≫ WOpen.ι) ⁻¹ᵁ V₀Open
  let m : Z₀.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜 X₀)) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos) (Z₀.ι ≫ fst ≫ WOpen.ι) (by
      rw [Set.range_subset_iff]
      intro z
      have hz : (Z₀.ι ≫ fst ≫ WOpen.ι) z ∈ Proj.basicOpen 𝒜 X₀ := z.2
      rwa [← Proj.opensRange_awayι 𝒜 X₀ X₀_mem Nat.one_pos] at hz)
  have hm : m ≫ Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos = Z₀.ι ≫ fst ≫ WOpen.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have htop : IsPullback m Z₀.ι ι₀Map fst := by
    refine IsOpenImmersion.isPullback m Z₀.ι ι₀Map fst
      (by rw [← cancel_mono WOpen.ι, Category.assoc, Category.assoc, hι₀_fac, hm]) ?_
    ext z
    simp only [Scheme.Opens.opensRange_ι]
    change fst z ∈ Set.range ι₀Map ↔ (fst ≫ WOpen.ι) z ∈ Proj.basicOpen 𝒜 X₀
    rw [← Proj.opensRange_awayι 𝒜 X₀ X₀_mem Nat.one_pos]
    change fst z ∈ Set.range ι₀Map ↔ (fst ≫ WOpen.ι) z ∈ Set.range (Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos)
    rw [← hι₀_fac]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by change WOpen.ι (ι₀Map a) = WOpen.ι (fst z); rw [ha]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, WOpen.ι.isOpenEmbedding.injective ha⟩
  have hpb_m : IsPullback m (Z₀.ι ≫ snd) (Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos ≫ πMap) y := by
    have hpaste := htop.paste_vert hpb
    simpa [← Category.assoc, hι₀_fac] using hpaste
  obtain ⟨e⟩ := hchart_iso 0 y
  exact ⟨hpb_m.isoPullback ≪≫ e⟩

private lemma hpb_Z₁ ⦃K : Type 0⦄ [Field K] (y : Spec (.of K) ⟶ SSch)
    ⦃Z : Scheme.{0}⦄ (fst : Z ⟶ XSch) (snd : Z ⟶ Spec (.of K))
    (hpb : IsPullback fst snd fMap y) (ht : (Spec.preimage y).hom t₀ ≠ 0) :
    Nonempty ((((fst ≫ WOpen.ι) ⁻¹ᵁ V₁'Open) : Z.Opens).toScheme ≅ Spec (.of (Polynomial K))) := by
  let ψ : R₀ →+* K := (Spec.preimage y).hom
  have hy_eq : y = Spec.map (CommRingCat.ofHom ψ) := (Spec.map_preimage y).symm
  have hmemU : ∀ z : Spec (.of K), y z ∈ UOpen := by
    intro z
    rw [hy_eq]
    change t₀ ∉ (Spec.map (CommRingCat.ofHom ψ) z).asIdeal
    have hbot : z.asIdeal = ⊥ := @Ideal.eq_bot_of_prime K _ z.asIdeal z.isPrime
    change ψ t₀ ∉ z.asIdeal
    rw [hbot, Ideal.mem_bot]
    exact ht
  let Z₁ : Z.Opens := (fst ≫ WOpen.ι) ⁻¹ᵁ V₁'Open
  have hZ₁_eq : Z₁ = (fst ≫ WOpen.ι) ⁻¹ᵁ V₁Open := by
    ext z
    change (fst ≫ WOpen.ι) z ∈ V₁'Open ↔ (fst ≫ WOpen.ι) z ∈ V₁Open
    rw [hV₁'_eq]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    change πMap ((fst ≫ WOpen.ι) z) ∈ UOpen
    have heq : πMap ((fst ≫ WOpen.ι) z) = y (snd z) := by
      have := congrArg (fun m : Z ⟶ SSch => m z) hpb.w
      simpa [Scheme.Hom.comp_apply] using this
    rw [heq]
    exact hmemU (snd z)
  have hpb_P : IsPullback (fst ≫ WOpen.ι) snd πMap y := by
    refine IsPullback.of_isLimit
      (c := PullbackCone.mk (fst ≫ WOpen.ι) snd (by rw [Category.assoc]; exact hpb.w))
      (PullbackCone.isLimitAux' _ fun s => ?_)
    have hs_range : Set.range s.fst ⊆ Set.range WOpen.ι := by
      rw [Scheme.Opens.range_ι, Set.range_subset_iff]
      intro t
      apply hpre_le
      change πMap (s.fst t) ∈ UOpen
      have heq : πMap (s.fst t) = y (s.snd t) := by
        have := congrArg (fun m : s.pt ⟶ SSch => m t) s.condition
        simpa [Scheme.Hom.comp_apply] using this
      rw [heq]
      exact hmemU (s.snd t)
    let p' : s.pt ⟶ XSch := IsOpenImmersion.lift WOpen.ι s.fst hs_range
    have hp'_fac : p' ≫ WOpen.ι = s.fst := IsOpenImmersion.lift_fac _ _ _
    have hp'_cond : p' ≫ fMap = s.snd ≫ y := by
      rw [← Category.assoc, hp'_fac, s.condition]
    refine ⟨hpb.lift p' s.snd hp'_cond, ?_, ?_, ?_⟩
    · change hpb.lift p' s.snd hp'_cond ≫ (fst ≫ WOpen.ι) = s.fst
      rw [← Category.assoc, hpb.lift_fst, hp'_fac]
    · exact hpb.lift_snd _ _ _
    · intro u hu1 hu2
      let u' : s.pt ⟶ Z := u
      change u' ≫ (fst ≫ WOpen.ι) = s.fst at hu1
      change u' ≫ snd = s.snd at hu2
      change u' = hpb.lift p' s.snd hp'_cond
      apply hpb.hom_ext
      · rw [hpb.lift_fst, ← cancel_mono WOpen.ι, Category.assoc, hu1, hp'_fac]
      · rw [hpb.lift_snd, hu2]
  let m : Z₁.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜 X₁)) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos) (Z₁.ι ≫ fst ≫ WOpen.ι) (by
      rw [Set.range_subset_iff]
      intro z
      have hz : (Z₁.ι ≫ fst ≫ WOpen.ι) z ∈ Proj.basicOpen 𝒜 X₁ := by
        have hz1 : Z₁.ι z ∈ (fst ≫ WOpen.ι) ⁻¹ᵁ V₁Open := hZ₁_eq ▸ z.2
        exact hz1
      rwa [← Proj.opensRange_awayι 𝒜 X₁ X₁_mem Nat.one_pos] at hz)
  have hm : m ≫ Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos = Z₁.ι ≫ fst ≫ WOpen.ι :=
    IsOpenImmersion.lift_fac _ _ _
  have htop : IsPullback m Z₁.ι (Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos) (fst ≫ WOpen.ι) := by
    refine IsOpenImmersion.isPullback m Z₁.ι (Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos) (fst ≫ WOpen.ι)
      hm.symm ?_
    ext z
    simp only [Scheme.Opens.opensRange_ι, Proj.opensRange_awayι, hZ₁_eq]
  have hpb_m : IsPullback m (Z₁.ι ≫ snd) (Proj.awayι 𝒜 X₁ X₁_mem Nat.one_pos ≫ πMap) y :=
    htop.paste_vert hpb_P
  obtain ⟨e⟩ := hchart_iso 1 y
  exact ⟨hpb_m.isoPullback ≪≫ e⟩

private lemma hgeom_inter ⦃K : Type 0⦄ [Field K] (y : Spec (.of K) ⟶ SSch)
    ⦃Z : Scheme.{0}⦄ (fst : Z ⟶ XSch) (snd : Z ⟶ Spec (.of K))
    (hpb : IsPullback fst snd fMap y) (ht : (Spec.preimage y).hom t₀ ≠ 0) :
    (((((fst ≫ WOpen.ι) ⁻¹ᵁ V₀Open) : Z.Opens) : Set Z) ∩
      ((((fst ≫ WOpen.ι) ⁻¹ᵁ V₁'Open) : Z.Opens) : Set Z)).Nonempty := by
  let ψ : R₀ →+* K := (Spec.preimage y).hom
  have hy_eq : y = Spec.map (CommRingCat.ofHom ψ) := (Spec.map_preimage y).symm
  let ev1 : Polynomial R₀ →+* K := Polynomial.eval₂RingHom ψ 1
  let hom0 : HomogeneousLocalization.Away 𝒜 X₀ →+* K := ev1.comp (awayXEquivPoly 0).toRingHom
  let p0 : Spec (.of K) ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜 X₀)) :=
    Spec.map (CommRingCat.ofHom hom0)
  let xPt : Spec (.of K) ⟶ XSch := p0 ≫ ι₀Map
  have hxPt_ring : hom0.comp (HomogeneousLocalization.fromZeroRingHom 𝒜 _) = ψ := by
    apply RingHom.ext; intro r
    change ev1 (awayXEquivPoly 0 (HomogeneousLocalization.fromZeroRingHom 𝒜 _ r)) = ψ r
    rw [awayXEquivPoly_fromZero]
    exact Polynomial.eval₂_C _ _
  have hxPt_f : xPt ≫ fMap = y := by
    rw [show xPt = p0 ≫ ι₀Map from rfl, Category.assoc, hι₀_f, hy_eq,
      show p0 = Spec.map (CommRingCat.ofHom hom0) from rfl, specMap_comp_ofHom]
    exact specMap_ofHom_eq hxPt_ring
  let zPt : Spec (.of K) ⟶ Z :=
    hpb.lift xPt (𝟙 (Spec (.of K))) (by rw [Category.id_comp]; exact hxPt_f)
  let kPt : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hz_proj : (fst ≫ WOpen.ι) (zPt kPt) = Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos (p0 kPt) := by
    have hz_eq : zPt ≫ fst ≫ WOpen.ι = p0 ≫ Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos := by
      rw [← Category.assoc, hpb.lift_fst, show xPt = p0 ≫ ι₀Map from rfl, Category.assoc, hι₀_fac]
    have := congrArg (fun m : Spec (.of K) ⟶ PSch => m kPt) hz_eq
    simpa [Scheme.Hom.comp_apply] using this
  refine ⟨zPt kPt, ?_, ?_⟩
  · change (fst ≫ WOpen.ι) (zPt kPt) ∈ Proj.basicOpen 𝒜 X₀
    rw [hz_proj, ← Proj.opensRange_awayι 𝒜 X₀ X₀_mem Nat.one_pos]
    exact ⟨p0 kPt, rfl⟩
  · change (fst ≫ WOpen.ι) (zPt kPt) ∈ V₁'Open
    rw [hV₁'_eq]
    refine ⟨?_, ?_⟩
    · change (fst ≫ WOpen.ι) (zPt kPt) ∈ Proj.basicOpen 𝒜 X₁
      rw [hz_proj]
      have hpre := Proj.awayι_preimage_basicOpen 𝒜 X₀_mem Nat.one_pos X₁_mem Nat.one_pos
      have helem : HomogeneousLocalization.Away.isLocalizationElem (𝒜 := 𝒜) X₀_mem X₁_mem =
          awayZFrac 0 := by
        apply HomogeneousLocalization.val_injective
        change Localization.mk (X₁ ^ 1) ⟨X₀ ^ 1, _⟩ = Localization.mk X₁ ⟨X₀, _⟩
        simp
      rw [helem] at hpre
      change p0 kPt ∈ Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 X₁
      rw [SetLike.ext_iff.mp hpre (p0 kPt)]
      change awayZFrac 0 ∉ (Spec.map (CommRingCat.ofHom hom0) kPt).asIdeal
      change hom0 (awayZFrac 0) ∉ (⊥ : Ideal K)
      rw [Ideal.mem_bot]
      have hval : hom0 (awayZFrac 0) = 1 := by
        change ev1 (awayXEquivPoly 0 (awayZFrac 0)) = 1
        rw [awayXEquivPoly_zFrac]
        exact Polynomial.eval₂_X _ _
      rw [hval]
      exact one_ne_zero
    · change πMap ((fst ≫ WOpen.ι) (zPt kPt)) ∈ UOpen
      have hsnd : snd (zPt kPt) = kPt := by
        have h : zPt ≫ snd = 𝟙 (Spec (.of K)) := hpb.lift_snd _ _ _
        exact congrArg (fun m : Spec (.of K) ⟶ Spec (.of K) => m kPt) h
      have heq : πMap ((fst ≫ WOpen.ι) (zPt kPt)) = y kPt := by
        have hw := congrArg (fun m : Z ⟶ SSch => m (zPt kPt)) hpb.w
        have hw' : πMap ((fst ≫ WOpen.ι) (zPt kPt)) = y (snd (zPt kPt)) := by
          simpa [Scheme.Hom.comp_apply] using hw
        rw [hw', hsnd]
      rw [heq, hy_eq]
      change t₀ ∉ (Spec.map (CommRingCat.ofHom ψ) kPt).asIdeal
      change ψ t₀ ∉ (⊥ : Ideal K)
      rw [Ideal.mem_bot]
      exact ht

private lemma hgeom ⦃K : Type 0⦄ [Field K] (y : Spec (.of K) ⟶ SSch)
    ⦃Z : Scheme.{0}⦄ (fst : Z ⟶ XSch) (snd : Z ⟶ Spec (.of K))
    (hpb : IsPullback fst snd fMap y) : ConnectedSpace Z ∧ IsReduced Z := by
  let ψ : R₀ →+* K := (Spec.preimage y).hom
  have hy_eq : y = Spec.map (CommRingCat.ofHom ψ) := (Spec.map_preimage y).symm
  let Z₀ : Z.Opens := (fst ≫ WOpen.ι) ⁻¹ᵁ V₀Open
  let Z₁ : Z.Opens := (fst ≫ WOpen.ι) ⁻¹ᵁ V₁'Open
  have hZ_top : Z₀ ⊔ Z₁ = ⊤ := by
    ext z
    change ((fst ≫ WOpen.ι) z ∈ V₀Open ∨ (fst ≫ WOpen.ι) z ∈ V₁'Open) ↔ True
    exact ⟨fun _ => trivial, fun _ => (fst z).2⟩
  obtain ⟨e₀⟩ := hpb_Z₀ y fst snd hpb
  by_cases ht : ψ t₀ = 0
  · have hZ₁_bot : Z₁ = ⊥ := by
      ext z
      change (fst ≫ WOpen.ι) z ∈ V₁'Open ↔ False
      simp only [iff_false]
      intro hz
      have hmemU : πMap ((fst ≫ WOpen.ι) z) ∈ UOpen := (hV₁'_eq ▸ hz).2
      have heq : πMap ((fst ≫ WOpen.ι) z) = y (snd z) := by
        have := congrArg (fun m : Z ⟶ SSch => m z) hpb.w
        simpa [Scheme.Hom.comp_apply] using this
      rw [heq, hy_eq] at hmemU
      change t₀ ∉ (Spec.map (CommRingCat.ofHom ψ) (snd z)).asIdeal at hmemU
      have hbot : (snd z).asIdeal = ⊥ := @Ideal.eq_bot_of_prime K _ (snd z).asIdeal (snd z).isPrime
      change ψ t₀ ∉ (snd z).asIdeal at hmemU
      rw [hbot, Ideal.mem_bot] at hmemU
      exact hmemU ht
    have hZ₀_top : Z₀ = ⊤ := by rw [← hZ_top, hZ₁_bot, sup_bot_eq]
    have hZ_iso : Z ≅ Spec (.of (Polynomial K)) :=
      (IsOpenImmersion.isoOfRangeEq Z₀.ι (𝟙 Z) (by simp [hZ₀_top])).symm ≪≫ e₀
    have hred : IsReduced (Spec (.of (Polynomial K))) := inferInstance
    exact ⟨connectedSpace_of_iso hZ_iso,
      ObjectProperty.prop_of_iso (IsReduced ·) hZ_iso.symm hred⟩
  · obtain ⟨e₁⟩ := hpb_Z₁ y fst snd hpb ht
    have hZ₀_conn : ConnectedSpace Z₀.toScheme := connectedSpace_of_iso e₀
    have hZ₁_conn : ConnectedSpace Z₁.toScheme := connectedSpace_of_iso e₁
    have hZ₀_red : IsReduced Z₀.toScheme :=
      ObjectProperty.prop_of_iso (IsReduced ·) e₀.symm
        (inferInstance : IsReduced (Spec (.of (Polynomial K))))
    have hZ₁_red : IsReduced Z₁.toScheme :=
      ObjectProperty.prop_of_iso (IsReduced ·) e₁.symm
        (inferInstance : IsReduced (Spec (.of (Polynomial K))))
    have hZ_red : IsReduced Z := by
      let 𝒰Z : Z.OpenCover :=
        { I₀ := Bool
          X := fun b => match b with | false => Z₀.toScheme | true => Z₁.toScheme
          f := fun b => match b with | false => Z₀.ι | true => Z₁.ι
          mem₀ := by
            rw [Scheme.presieve₀_mem_precoverage_iff]
            refine ⟨?_, ?_⟩
            · intro z
              have hz : z ∈ Z₀ ⊔ Z₁ := by rw [hZ_top]; trivial
              rcases hz with h0 | h1
              · exact ⟨false, ⟨z, h0⟩, rfl⟩
              · exact ⟨true, ⟨z, h1⟩, rfl⟩
            · intro b; cases b <;> infer_instance }
      have : ∀ b : Bool, IsReduced (𝒰Z.X b) := fun b => by cases b; exact hZ₀_red; exact hZ₁_red
      exact IsReduced.of_openCover (X := Z) 𝒰Z
    have hZ_conn : ConnectedSpace Z := by
      rw [connectedSpace_iff_univ]
      have h0 : _root_.IsConnected (Z₀ : Set Z) := by
        have := isConnected_range (f := Z₀.ι) Z₀.ι.continuous
        simpa [Scheme.Opens.range_ι] using this
      have h1 : _root_.IsConnected (Z₁ : Set Z) := by
        have := isConnected_range (f := Z₁.ι) Z₁.ι.continuous
        simpa [Scheme.Opens.range_ι] using this
      have hunion : (Z₀ : Set Z) ∪ (Z₁ : Set Z) = Set.univ := by
        have := congrArg SetLike.coe hZ_top
        simpa using this
      rw [← hunion]
      exact _root_.IsConnected.union (hgeom_inter y fst snd hpb ht) h0 h1
    exact ⟨hZ_conn, hZ_red⟩

private instance instGcF : GeometricallyConnected fMap :=
  ⟨fun _ _ y _ fst snd hpb => (hgeom y fst snd hpb).1⟩

private instance instGrF : GeometricallyReduced fMap :=
  ⟨fun _ _ y _ fst snd hpb => (hgeom y fst snd hpb).2⟩

private abbrev YSch : Scheme.{0} := Spec (.of (Polynomial R₀))
private abbrev hMap : YSch ⟶ SSch := Spec.map (CommRingCat.ofHom (algebraMap R₀ (Polynomial R₀)))

private def φ₀Hom : Polynomial R₀ →+* HomogeneousLocalization.Away 𝒜 X₀ :=
  Polynomial.eval₂RingHom (HomogeneousLocalization.fromZeroRingHom 𝒜 _)
    (HomogeneousLocalization.fromZeroRingHom 𝒜 _ ε₀ * awayZFrac 0)

private def φ₁Hom : Polynomial R₀ →+* HomogeneousLocalization.Away 𝒜 (MvPolynomial.C tElem * X₁) :=
  Polynomial.eval₂RingHom (HomogeneousLocalization.fromZeroRingHom 𝒜 _) 0

private abbrev g₀Map : Spec (.of (HomogeneousLocalization.Away 𝒜 X₀)) ⟶ YSch :=
  Spec.map (CommRingCat.ofHom φ₀Hom)

private abbrev g₁Map : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.C tElem * X₁))) ⟶ YSch :=
  Spec.map (CommRingCat.ofHom φ₁Hom)

private lemma hcross_ring :
    (HomogeneousLocalization.awayMap 𝒜 tX₁_mem rfl).comp φ₀Hom =
      (HomogeneousLocalization.awayMap 𝒜 X₀_mem (mul_comm _ _)).comp φ₁Hom := by
  apply Polynomial.ringHom_ext
  · intro r
    change HomogeneousLocalization.awayMap 𝒜 tX₁_mem rfl
        (Polynomial.eval₂ _ _ (Polynomial.C r)) =
      HomogeneousLocalization.awayMap 𝒜 X₀_mem (mul_comm _ _)
        (Polynomial.eval₂ _ _ (Polynomial.C r))
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C,
      HomogeneousLocalization.awayMap_fromZeroRingHom,
      HomogeneousLocalization.awayMap_fromZeroRingHom]
  · change HomogeneousLocalization.awayMap 𝒜 tX₁_mem rfl
        (Polynomial.eval₂ _ _ Polynomial.X) =
      HomogeneousLocalization.awayMap 𝒜 X₀_mem (mul_comm _ _)
        (Polynomial.eval₂ _ _ Polynomial.X)
    rw [Polynomial.eval₂_X, Polynomial.eval₂_X, map_zero, map_mul,
      HomogeneousLocalization.awayMap_fromZeroRingHom]
    have heps0 : HomogeneousLocalization.fromZeroRingHom 𝒜
        (Submonoid.powers (X₀ * (MvPolynomial.C tElem * X₁))) ε₀ = 0 := by
      apply HomogeneousLocalization.val_injective
      rw [val_fromZero, HomogeneousLocalization.val_zero,
        ← Localization.mk_one_eq_algebraMap, ← Localization.mk_zero 1,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨X₀ * (MvPolynomial.C tElem * X₁), ⟨1, by simp⟩⟩, ?_⟩
      have hmul : (X₀ * (MvPolynomial.C tElem * X₁)) * ε₀.1 = 0 := by
        change (X₀ * (MvPolynomial.C tElem * X₁)) * MvPolynomial.C epsElem = 0
        calc (X₀ * (MvPolynomial.C tElem * X₁)) * MvPolynomial.C epsElem
            = X₀ * X₁ * (MvPolynomial.C tElem * MvPolynomial.C epsElem) := by ring
          _ = X₀ * X₁ * MvPolynomial.C (tElem * epsElem) := by rw [map_mul]
          _ = 0 := by rw [tElem_mul_epsElem, map_zero, mul_zero]
      simpa using hmul
    rw [heps0, zero_mul]

private lemma hcross_map :
    pullback.fst ι₀Map ι₁Map ≫ g₀Map = pullback.snd ι₀Map ι₁Map ≫ g₁Map := by
  let eP : pullback ι₀Map ι₁Map ≅ pullback (Proj.awayι 𝒜 X₀ X₀_mem Nat.one_pos)
      (Proj.awayι 𝒜 (MvPolynomial.C tElem * X₁) tX₁_mem Nat.one_pos) :=
    { hom := pullback.lift (pullback.fst ι₀Map ι₁Map) (pullback.snd ι₀Map ι₁Map) (by
        rw [← hι₀_fac, ← hι₁_fac, ← Category.assoc, ← Category.assoc, pullback.condition])
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← cancel_mono WOpen.ι, Category.assoc, Category.assoc, hι₀_fac, hι₁_fac,
          pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext <;>
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp] }
  let eIso := Proj.pullbackAwayιIso 𝒜 X₀_mem Nat.one_pos tX₁_mem Nat.one_pos
    (x := X₀ * (MvPolynomial.C tElem * X₁)) rfl
  rw [← Iso.cancel_iso_hom_left (eIso.symm ≪≫ eP.symm)]
  have hfst : (eIso.symm ≪≫ eP.symm).hom ≫ pullback.fst ι₀Map ι₁Map =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 tX₁_mem rfl)) := by
    change (eIso.inv ≫ eP.inv) ≫ pullback.fst ι₀Map ι₁Map = _
    rw [Category.assoc, show eP.inv ≫ pullback.fst ι₀Map ι₁Map = pullback.fst _ _ by
      exact pullback.lift_fst _ _ _]
    exact Proj.pullbackAwayιIso_inv_fst 𝒜 X₀_mem Nat.one_pos tX₁_mem Nat.one_pos rfl
  have hsnd : (eIso.symm ≪≫ eP.symm).hom ≫ pullback.snd ι₀Map ι₁Map =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 X₀_mem (mul_comm _ _))) := by
    change (eIso.inv ≫ eP.inv) ≫ pullback.snd ι₀Map ι₁Map = _
    rw [Category.assoc, show eP.inv ≫ pullback.snd ι₀Map ι₁Map = pullback.snd _ _ by
      exact pullback.lift_snd _ _ _]
    exact Proj.pullbackAwayιIso_inv_snd 𝒜 X₀_mem Nat.one_pos tX₁_mem Nat.one_pos rfl
  rw [← Category.assoc, ← Category.assoc, hfst, hsnd]
  rw [specMap_comp_ofHom, specMap_comp_ofHom]
  exact specMap_ofHom_eq hcross_ring

private def 𝒰X : XSch.OpenCover where
  I₀ := Bool
  X := fun b => match b with
    | false => Spec (.of (HomogeneousLocalization.Away 𝒜 X₀))
    | true => Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.C tElem * X₁)))
  f := fun b => match b with
    | false => ι₀Map
    | true => ι₁Map
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      rcases x.2 with h0 | h1
      · change WOpen.ι x ∈ Proj.basicOpen 𝒜 X₀ at h0
        rw [← Proj.opensRange_awayι 𝒜 X₀ X₀_mem Nat.one_pos] at h0
        rcases h0 with ⟨a, ha⟩
        exact ⟨false, a, WOpen.ι.isOpenEmbedding.injective (by simpa [← hι₀_fac] using ha)⟩
      · change WOpen.ι x ∈ Proj.basicOpen 𝒜 (MvPolynomial.C tElem * X₁) at h1
        rw [← Proj.opensRange_awayι 𝒜 (MvPolynomial.C tElem * X₁) tX₁_mem Nat.one_pos] at h1
        rcases h1 with ⟨a, ha⟩
        exact ⟨true, a, WOpen.ι.isOpenEmbedding.injective (by simpa [← hι₁_fac] using ha)⟩
    · intro b; cases b <;> infer_instance

private def gFam : ∀ b : Bool, 𝒰X.X b ⟶ YSch
  | false => g₀Map
  | true => g₁Map

private lemma hgluing : ∀ i j : Bool,
    pullback.fst (𝒰X.f i) (𝒰X.f j) ≫ gFam i =
      pullback.snd (𝒰X.f i) (𝒰X.f j) ≫ gFam j := by
  intro i j
  cases i <;> cases j
  · change pullback.fst ι₀Map ι₀Map ≫ g₀Map = pullback.snd ι₀Map ι₀Map ≫ g₀Map
    have : pullback.fst ι₀Map ι₀Map = pullback.snd ι₀Map ι₀Map :=
      (cancel_mono ι₀Map).mp pullback.condition
    rw [this]
  · exact hcross_map
  · change pullback.fst ι₁Map ι₀Map ≫ g₁Map = pullback.snd ι₁Map ι₀Map ≫ g₀Map
    have := congrArg ((pullbackSymmetry ι₁Map ι₀Map).hom ≫ ·) hcross_map
    simpa using this.symm
  · change pullback.fst ι₁Map ι₁Map ≫ g₁Map = pullback.snd ι₁Map ι₁Map ≫ g₁Map
    have : pullback.fst ι₁Map ι₁Map = pullback.snd ι₁Map ι₁Map :=
      (cancel_mono ι₁Map).mp pullback.condition
    rw [this]

private abbrev gMap : XSch ⟶ YSch := 𝒰X.glueMorphisms gFam hgluing

private lemma hg_h : gMap ≫ hMap = fMap := by
  apply 𝒰X.hom_ext
  intro b
  rw [← Category.assoc]
  have hglue : 𝒰X.f b ≫ gMap = gFam b := 𝒰X.ι_glueMorphisms gFam hgluing b
  rw [hglue]
  cases b
  · change g₀Map ≫ hMap = ι₀Map ≫ fMap
    rw [hι₀_f, specMap_comp_ofHom]
    apply specMap_ofHom_eq
    apply RingHom.ext; intro r
    change Polynomial.eval₂ _ _ (Polynomial.C r) = _
    exact Polynomial.eval₂_C _ _
  · change g₁Map ≫ hMap = ι₁Map ≫ fMap
    rw [hι₁_f, specMap_comp_ofHom]
    apply specMap_ofHom_eq
    apply RingHom.ext; intro r
    change Polynomial.eval₂ _ _ (Polynomial.C r) = _
    exact Polynomial.eval₂_C _ _

private lemma no_section (s : SSch ⟶ YSch) (hs_fac : fMap ≫ s = gMap) : False := by
  have h0 : ι₀Map ≫ fMap ≫ s = g₀Map := by
    rw [hs_fac]
    exact 𝒰X.ι_glueMorphisms gFam hgluing false
  let ψs : Polynomial R₀ →+* R₀ := (Spec.preimage s).hom
  have hs_eq : s = Spec.map (CommRingCat.ofHom ψs) := (Spec.map_preimage s).symm
  rw [← Category.assoc, hι₀_f, hs_eq, specMap_comp_ofHom] at h0
  have hring : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers X₀)).comp ψs = φ₀Hom :=
    ringHom_eq_of_specMap_eq h0
  have hX0 : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers X₀) (ψs Polynomial.X) =
      φ₀Hom Polynomial.X := DFunLike.congr_fun hring Polynomial.X
  have hX : awayXEquivPoly 0 (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers X₀) (ψs Polynomial.X)) =
      awayXEquivPoly 0 (φ₀Hom Polynomial.X) := congrArg (awayXEquivPoly 0) hX0
  have hL : awayXEquivPoly 0 (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers X₀) (ψs Polynomial.X)) =
      Polynomial.C (ψs Polynomial.X) := awayXEquivPoly_fromZero 0 (ψs Polynomial.X)
  have hR : awayXEquivPoly 0 (φ₀Hom Polynomial.X) = Polynomial.C ε₀ * Polynomial.X := by
    change awayXEquivPoly 0 (Polynomial.eval₂ _ _ Polynomial.X) = _
    rw [Polynomial.eval₂_X, map_mul, awayXEquivPoly_fromZero, awayXEquivPoly_zFrac]
  rw [hL, hR] at hX
  have hcoeff := congrArg (fun p : Polynomial R₀ => p.coeff 1) hX
  simp only [Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), Polynomial.coeff_C_mul_X] at hcoeff
  exact ε₀_ne_zero hcoeff.symm

private instance instAffH : IsAffineHom hMap := inferInstance

private instance instLfpH : LocallyOfFinitePresentation hMap := by
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact poly_finitePresentation R₀

private lemma main_false :
    (∀ (S X Y : Scheme.{0}) (f : X ⟶ S) (h : Y ⟶ S)
        [LocallyOfFinitePresentation f] [QuasiCompact f] [Flat f] [Surjective f]
        [IsSeparated f] [GeometricallyConnected f] [GeometricallyReduced f]
        [LocallyOfFinitePresentation h] [IsAffineHom h]
        (U : S.Opens),
        Dense (U : Set S) →
        IsProper (f ∣_ U) →
        ∀ (g : X ⟶ Y), g ≫ h = f →
          ∃ s : S ⟶ Y, s ≫ h = 𝟙 S ∧ f ≫ s = g) → False := by
  intro H
  obtain ⟨s, _hs_sec, hs_fac⟩ :=
    @H SSch XSch YSch fMap hMap instLfpF instQcF instFlatF instSurjF instSepF instGcF instGrF
      instLfpH instAffH UOpen hU_dense hfU_proper gMap hg_h
  exact no_section s hs_fac

end

end OMA.S_mo_34829.Proof

theorem OMA.solution : type_of% @OMA.S_mo_34829.main :=
  OMA.S_mo_34829.Proof.main_false
