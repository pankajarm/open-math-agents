import OMAStatements.S_mo_333406_c2
import Mathlib

namespace P333406
open OMA.S_mo_333406_c2 Polynomial

/-- Coprime polynomial solutions of `v² = u³ + b w⁶` are constant. -/
lemma poly_const {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (b : k) (hb : b ≠ 0)
    (u v w : k[X]) (hw : w ≠ 0) (huw : IsCoprime u w) (h : v ^ 2 = u ^ 3 + C b * w ^ 6) :
    u.natDegree = 0 ∧ v.natDegree = 0 ∧ w.natDegree = 0 := by
  by_cases hu : u = 0
  · subst hu
    have hwu : IsUnit w := isCoprime_zero_left.1 huw
    have hw0 := natDegree_eq_zero_of_isUnit hwu
    refine ⟨natDegree_zero, ?_, hw0⟩
    have := congrArg natDegree h
    rw [natDegree_pow, zero_pow three_ne_zero, zero_add, natDegree_C_mul hb, natDegree_pow, hw0] at this
    omega
  by_cases hv : v = 0
  · subst hv
    have h1 : w ∣ u ^ 3 := ⟨-(C b * w ^ 5), by linear_combination (-1 : k[X]) * h⟩
    have hwu : IsUnit w := (huw.pow_left (m := 3)).symm.isUnit_of_dvd' dvd_rfl h1
    have hw0 := natDegree_eq_zero_of_isUnit hwu
    refine ⟨?_, natDegree_zero, hw0⟩
    have h4 : u ^ 3 = C (-b) * w ^ 6 := by rw [C_neg]; linear_combination (-1 : k[X]) * h
    have := congrArg natDegree h4
    rw [natDegree_pow, natDegree_C_mul (neg_ne_zero.2 hb), natDegree_pow, hw0] at this
    omega
  have h6 : ((6 : ℕ) : k) ≠ 0 := by
    have : ((6 : ℕ) : k) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have := Polynomial.flt_catalan (p := 3) (q := 6) (r := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast h3) h6 (by exact_mod_cast h2) hu hw hv huw (u := 1) (v := b) (w := -1) one_ne_zero hb
    (neg_ne_zero.2 one_ne_zero) (by rw [C_1, C_neg, C_1]; linear_combination (-1 : k[X]) * h)
  exact ⟨this.1, this.2.2, this.2.1⟩

/-- Points of `y² = x³ + b` over `k(t)` are constant. -/
lemma rat_const {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (b : k) (hb : b ≠ 0)
    (x y : RatFunc k) (h : y ^ 2 = x ^ 3 + algebraMap k (RatFunc k) b) :
    ∃ x₀ y₀ : k, x = algebraMap k (RatFunc k) x₀ ∧ y = algebraMap k (RatFunc k) y₀ := by
  let ι := algebraMap k[X] (RatFunc k)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hC (c : k) : algebraMap k (RatFunc k) c = ι (C c) := rfl
  set p := x.num; set q := x.denom; set r := y.num; set s := y.denom
  have hx : x = ι p / ι q := (RatFunc.num_div_denom x).symm
  have hy : y = ι r / ι s := (RatFunc.num_div_denom y).symm
  have hq : q ≠ 0 := x.denom_ne_zero
  have hs : s ≠ 0 := y.denom_ne_zero
  have hιq : ι q ≠ 0 := (map_ne_zero_iff ι hι).2 hq
  have hιs : ι s ≠ 0 := (map_ne_zero_iff ι hι).2 hs
  have e1 : r ^ 2 * q ^ 3 = s ^ 2 * (p ^ 3 + C b * q ^ 3) := by
    apply hι
    rw [hx, hy, hC] at h
    field_simp at h
    simp only [map_mul, map_pow, map_add]
    linear_combination h
  have hpq : IsCoprime p q := x.isCoprime_num_denom
  have hrs : IsCoprime r s := y.isCoprime_num_denom
  have hc1 : IsCoprime (q ^ 3) (p ^ 3 + C b * q ^ 3) := by
    have : IsCoprime (q ^ 3) (p ^ 3) := hpq.symm.pow
    exact IsCoprime.add_mul_right_right this (C b)
  have d1 : q ^ 3 ∣ s ^ 2 := hc1.dvd_of_dvd_mul_right ⟨r ^ 2, by rw [← e1]; ring⟩
  have d2 : s ^ 2 ∣ q ^ 3 := (hrs.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left ⟨_, e1⟩
  have e2 : q ^ 3 = s ^ 2 := eq_of_monic_of_associated (x.monic_denom.pow 3) (y.monic_denom.pow 2)
    (associated_of_dvd_dvd d1 d2)
  have d3 : q ∣ s := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨q, by rw [← e2]; ring⟩
  obtain ⟨w, hw⟩ := d3
  have e3 : q = w ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hq) (by rw [hw] at e2; linear_combination e2)
  have e4 : s = w ^ 3 := by rw [hw, e3]; ring
  have hw0 : w ≠ 0 := by rintro rfl; exact hs (by rw [e4]; simp)
  have e5 : r ^ 2 = p ^ 3 + C b * w ^ 6 := by
    refine mul_right_cancel₀ (pow_ne_zero 6 hw0) ?_
    rw [e3, e4] at e1; linear_combination e1
  have hpw : IsCoprime p w := by
    rw [e3] at hpq; exact (IsCoprime.pow_right_iff two_pos).1 hpq
  obtain ⟨hp0, hr0, hw1⟩ := poly_const h2 h3 b hb p r w hw0 hpw e5
  obtain ⟨p0, hp1⟩ := natDegree_eq_zero.1 hp0
  obtain ⟨r0, hr1⟩ := natDegree_eq_zero.1 hr0
  obtain ⟨w0, hw2⟩ := natDegree_eq_zero.1 hw1
  refine ⟨p0 / w0 ^ 2, r0 / w0 ^ 3, ?_, ?_⟩
  · rw [hx, e3, ← hp1, ← hw2, map_div₀, map_pow, map_pow]; rfl
  · rw [hy, e4, ← hr1, ← hw2, map_div₀, map_pow, map_pow]; rfl

lemma const_all (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (b : F) (hb : b ≠ 0) :
    ∀ (n : ℕ) (x y : RatField F n), y ^ 2 = x ^ 3 + algebraMap F (RatField F n) b →
        ∃ x₀ y₀ : F, x = algebraMap F (RatField F n) x₀ ∧ y = algebraMap F (RatField F n) y₀ := by
  intro n
  induction n with
  | zero =>
    have hs : Function.Surjective (algebraMap F (RatField F 0)) := fun z => by
      obtain ⟨a, c, -, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 0) F) z
      obtain ⟨a0, rfl⟩ := MvPolynomial.C_surjective (Fin 0) a
      obtain ⟨c0, rfl⟩ := MvPolynomial.C_surjective (Fin 0) c
      refine ⟨a0 / c0, ?_⟩
      rw [map_div₀, ← h]; rfl
    intro x y _
    obtain ⟨x0, rfl⟩ := hs x
    obtain ⟨y0, rfl⟩ := hs y
    exact ⟨x0, y0, rfl, rfl⟩
  | succ n ih =>
    intro x y h
    let K := RatField F n
    let g : MvPolynomial (Fin (n + 1)) F →+* RatFunc K :=
      ((algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap (MvPolynomial (Fin n) F) K))).comp
        (MvPolynomial.finSuccEquiv F n : MvPolynomial (Fin (n + 1)) F →+* (MvPolynomial (Fin n) F)[X])
    have hg : Function.Injective g :=
      ((IsFractionRing.injective K[X] (RatFunc K)).comp
        (map_injective _ (IsFractionRing.injective (MvPolynomial (Fin n) F) K))).comp
        (MvPolynomial.finSuccEquiv F n).injective
    let G : RatField F (n + 1) →+* RatFunc K := IsFractionRing.lift hg
    have hG (c : F) : G (algebraMap F _ c) = algebraMap K (RatFunc K) (algebraMap F K c) := by
      have h1 : G (algebraMap (MvPolynomial (Fin (n + 1)) F) _ (MvPolynomial.C c)) = g (MvPolynomial.C c) :=
        IsFractionRing.lift_algebraMap hg _
      refine h1.trans ?_
      change algebraMap K[X] (RatFunc K) (mapRingHom (algebraMap (MvPolynomial (Fin n) F) K)
        (MvPolynomial.finSuccEquiv F n (MvPolynomial.C c))) = _
      have h4 : MvPolynomial.finSuccEquiv F n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
        have := (MvPolynomial.finSuccEquiv F n).commutes c
        exact this
      rw [h4, coe_mapRingHom, map_C]; rfl
    have h2' : (2 : K) ≠ 0 := by
      have := (_root_.map_ne_zero (algebraMap F K)).2 h2; rwa [map_ofNat] at this
    have h3' : (3 : K) ≠ 0 := by
      have := (_root_.map_ne_zero (algebraMap F K)).2 h3; rwa [map_ofNat] at this
    have hb' : algebraMap F K b ≠ 0 := (_root_.map_ne_zero _).2 hb
    have e : G y ^ 2 = G x ^ 3 + algebraMap K (RatFunc K) (algebraMap F K b) := by
      rw [← hG, ← map_pow, h, map_add, map_pow]
    obtain ⟨x1, y1, hx1, hy1⟩ := rat_const h2' h3' _ hb' _ _ e
    have e' : y1 ^ 2 = x1 ^ 3 + algebraMap F K b := by
      apply (algebraMap K (RatFunc K)).injective
      rw [hx1, hy1] at e
      rw [map_pow, e, map_add, map_pow]
    obtain ⟨x0, y0, rfl, rfl⟩ := ih x1 y1 e'
    exact ⟨x0, y0, G.injective (hx1.trans (hG x0).symm), G.injective (hy1.trans (hG y0).symm)⟩

end P333406

open P333406 OMA.S_mo_333406_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_333406_c2.main := by
  intro F _ _ h2 h3 n b hb
  have hall := const_all F h2 h3 b hb n
  refine ⟨?_, ?_, hall⟩
  · refine ⟨?_⟩
    have hne : algebraMap F (RatField F n) (-(2 ^ 4 * 3 ^ 3 * b ^ 2)) ≠ 0 :=
      (_root_.map_ne_zero _).2 (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
        (pow_ne_zero _ hb)))
    have : (curve F n b).Δ = algebraMap F (RatField F n) (-(2 ^ 4 * 3 ^ 3 * b ^ 2)) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, curve, map_neg, map_mul, map_pow, map_ofNat]
      ring
    rw [this]; exact hne.isUnit
  · let f : WeierstrassCurve.Affine.Point (curve F n b) → Option (RatField F n × RatField F n) := fun P =>
      match P with
      | .zero => none
      | .some x y _ => some (x, y)
    have hf : Function.Injective f := by
      intro P Q h
      cases P <;> cases Q <;> simp_all [f]
    have hfin : (Set.range fun q : Option (F × F) =>
        q.map fun q => (algebraMap F (RatField F n) q.1, algebraMap F (RatField F n) q.2)).Finite :=
      Set.finite_range _
    have hsub : Set.range f ⊆ Set.range fun q : Option (F × F) =>
        q.map fun q => (algebraMap F (RatField F n) q.1, algebraMap F (RatField F n) q.2) := by
      rintro _ ⟨P, rfl⟩
      cases P with
      | zero => exact ⟨none, rfl⟩
      | some x y hP =>
        have h1 := (WeierstrassCurve.Affine.equation_iff _ _).1 hP.1
        obtain ⟨x0, y0, rfl, rfl⟩ := hall x y (by simpa [curve] using h1)
        exact ⟨some (x0, y0), rfl⟩
    exact Set.finite_range_iff hf |>.1 (hfin.subset hsub)
