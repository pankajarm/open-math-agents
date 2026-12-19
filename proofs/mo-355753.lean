import OMAStatements.S_mo_355753
import Mathlib
-- Credit: @pankajarm
-- Disproof: L = O + O + O(-6P) inside O^6 (rows e1, e2, x^3 e3 + f3) is Lagrangian with
-- quotient V = O + O + O(6P), det V = O(6P). V has a nonzero map to O_E (the f1 coordinate),
-- while O(2A) + O(2B) + O(2C) has none (a regular function vanishing at A is zero).

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

namespace X285w3

variable {k : Type} [Field k] (W : WeierstrassCurve k)

instance finCR : Module.Finite k[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis _)

noncomputable def vinf (a : W.toAffine.CoordinateRing) : ℕ :=
  (Algebra.norm k[X] a).natDegree

lemma norm_ne_zero' {a : W.toAffine.CoordinateRing} (ha : a ≠ 0) :
    Algebra.norm k[X] a ≠ 0 :=
  (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W.toAffine)).2 ha

lemma vinf_mul {a b : W.toAffine.CoordinateRing} (ha : a ≠ 0) (hb : b ≠ 0) :
    vinf W (a * b) = vinf W a + vinf W b := by
  unfold vinf
  rw [map_mul, natDegree_mul (norm_ne_zero' W ha) (norm_ne_zero' W hb)]

lemma vinf_zero : vinf W 0 = 0 := by
  unfold vinf; rw [Algebra.norm_zero]; simp

lemma vinf_algebraMap (p : k[X]) :
    vinf W (algebraMap k[X] W.toAffine.CoordinateRing p) = 2 * p.natDegree := by
  unfold vinf
  have h := CoordinateRing.norm_smul_basis (W' := W.toAffine) p 0
  rw [Algebra.algebraMap_eq_smul_one, show p • (1 : W.toAffine.CoordinateRing) =
    p • (1 : W.toAffine.CoordinateRing) + (0 : k[X]) • CoordinateRing.mk W.toAffine Y by simp]
  rw [h]
  simp [natDegree_pow]

lemma vinf_Y : vinf W (CoordinateRing.mk W.toAffine Y) = 3 := by
  unfold vinf
  have h := CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) 0 1
  rw [show (0 : k[X]) • (1 : W.toAffine.CoordinateRing) + (1 : k[X]) • CoordinateRing.mk W.toAffine Y
    = CoordinateRing.mk W.toAffine Y by simp] at h
  simp at h
  exact natDegree_eq_of_degree_eq_some h

lemma vinf_eq_zero {r : W.toAffine.CoordinateRing} (hr : r ≠ 0) (h0 : vinf W r = 0) :
    ∃ c : k, r = algebraMap k W.toAffine.CoordinateRing c := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  have hd := CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) p q
  have hn := norm_ne_zero' W hr
  unfold vinf at h0
  have hdeg : (Algebra.norm k[X] (p • (1 : W.toAffine.CoordinateRing) +
      q • CoordinateRing.mk W.toAffine Y)).degree = 0 := by
    rw [degree_eq_natDegree hn, h0]; rfl
  rw [hdeg] at hd
  have hq : q = 0 := by
    by_contra hq
    have : (2 • q.degree + 3 : WithBot ℕ) ≤ 0 := hd ▸ le_max_right _ _
    rw [degree_eq_natDegree hq] at this
    have h3 : ((2 • q.natDegree + 3 : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := by
      simpa using this
    have h4 : 2 • q.natDegree + 3 ≤ 0 := by exact_mod_cast h3
    omega
  subst hq
  have hp : p.degree ≤ 0 := by
    have : (2 • p.degree : WithBot ℕ) ≤ 0 := hd ▸ le_max_left _ _
    by_cases hp : p = 0
    · simp [hp]
    rw [degree_eq_natDegree hp] at this ⊢
    have h3 : ((2 • p.natDegree : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := by
      simpa using this
    have h4 : 2 • p.natDegree ≤ 0 := by exact_mod_cast h3
    rw [smul_eq_mul] at h4
    exact_mod_cast (show p.natDegree ≤ 0 by omega)
  rw [eq_C_of_degree_le_zero hp]
  refine ⟨p.coeff 0, ?_⟩
  simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] W.toAffine.CoordinateRing]


lemma xy_max {x0 y0 : k} (h : W.toAffine.Equation x0 y0) :
    (CoordinateRing.XYIdeal W.toAffine x0 (C y0)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField k) (CoordinateRing.quotientXYIdealEquiv h).toMulEquiv)

noncomputable def ev {x0 y0 : k} (h : W.toAffine.Equation x0 y0) :
    W.toAffine.CoordinateRing →+* k :=
  AdjoinRoot.evalEval (p := W.toAffine.polynomial) (x := x0) (y := y0) h

lemma ev_mk {x0 y0 : k} (h : W.toAffine.Equation x0 y0) (p : k[X][Y]) :
    ev W h (CoordinateRing.mk W.toAffine p) = p.evalEval x0 y0 :=
  AdjoinRoot.evalEval_mk _ _

lemma xy_eq_ker {x0 y0 : k} (h : W.toAffine.Equation x0 y0) :
    CoordinateRing.XYIdeal W.toAffine x0 (C y0) = RingHom.ker (ev W h) := by
  apply (xy_max W h).eq_of_le (RingHom.ker_ne_top _)
  rw [CoordinateRing.XYIdeal, Ideal.span_le]
  intro r hr
  rcases hr with rfl | rfl
  · rw [SetLike.mem_coe, RingHom.mem_ker, CoordinateRing.XClass, ev_mk]
    simp [Polynomial.evalEval]
  · rw [SetLike.mem_coe, RingHom.mem_ker, CoordinateRing.YClass, ev_mk]
    simp [Polynomial.evalEval]

lemma mem_xy_iff {x0 y0 : k} (h : W.toAffine.Equation x0 y0) (r : W.toAffine.CoordinateRing) :
    r ∈ CoordinateRing.XYIdeal W.toAffine x0 (C y0) ↔ ev W h r = 0 := by
  rw [xy_eq_ker W h, RingHom.mem_ker]

lemma exists_point [IsAlgClosed k] (m : Ideal W.toAffine.CoordinateRing) [hm : m.IsMaximal] :
    ∃ x0 y0 : k, ∃ h : W.toAffine.Equation x0 y0,
      m = CoordinateRing.XYIdeal W.toAffine x0 (C y0) := by
  let _ : Field (W.toAffine.CoordinateRing ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k[X] W.toAffine.CoordinateRing := inferInstance
  have : Algebra.FiniteType k W.toAffine.CoordinateRing :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : Algebra.FiniteType k (W.toAffine.CoordinateRing ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m)
      (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (W.toAffine.CoordinateRing ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k _
  have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := W.toAffine.CoordinateRing ⧸ m)
  obtain ⟨x0, hx0⟩ := bij.2 (Ideal.Quotient.mk m (CoordinateRing.mk W.toAffine (C X)))
  obtain ⟨y0, hy0⟩ := bij.2 (Ideal.Quotient.mk m (CoordinateRing.mk W.toAffine Y))
  have hπ : ∀ p : k[X][Y], Ideal.Quotient.mk m (CoordinateRing.mk W.toAffine p) =
      algebraMap k _ (p.evalEval x0 y0) := by
    intro p
    have : (Ideal.Quotient.mk m).comp (CoordinateRing.mk W.toAffine) =
        (algebraMap k (W.toAffine.CoordinateRing ⧸ m)).comp
          ((Polynomial.evalRingHom x0).comp (Polynomial.evalRingHom (C y0))) := by
      apply Polynomial.ringHom_ext
      · intro q
        induction q using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
        | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial]
          simp only [RingHom.coe_comp, Function.comp_apply, map_mul, map_pow, coe_evalRingHom,
            eval_C, eval_mul, eval_pow, eval_X]
          rw [← hx0]
          congr 1
      · simp [hy0]
    exact congrArg (fun φ => φ p) this
  have heq : W.toAffine.Equation x0 y0 := by
    have h1 := hπ W.toAffine.polynomial
    rw [AdjoinRoot.mk_self, map_zero] at h1
    exact (FaithfulSMul.algebraMap_injective k _ (h1.symm.trans (map_zero _).symm))
  refine ⟨x0, y0, heq, ?_⟩
  symm
  apply (xy_max W heq).eq_of_le hm.ne_top
  rw [CoordinateRing.XYIdeal, Ideal.span_le]
  intro r hr
  rcases hr with rfl | rfl
  · rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, CoordinateRing.XClass, hπ]
    simp [Polynomial.evalEval]
  · rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, CoordinateRing.YClass, hπ]
    simp [Polynomial.evalEval]


open OMA.S_mo_355753

lemma ev_one_ne {x0 y0 : k} (h : W.toAffine.Equation x0 y0) :
    (1 : W.toAffine.CoordinateRing) ∉ CoordinateRing.XYIdeal W.toAffine x0 (C y0) := by
  rw [mem_xy_iff W h, map_one]; exact one_ne_zero

lemma ev_algebraMap {x0 y0 : k} (h : W.toAffine.Equation x0 y0) (c : k) :
    ev W h (algebraMap k W.toAffine.CoordinateRing c) = c := by
  rw [show algebraMap k W.toAffine.CoordinateRing c = CoordinateRing.mk W.toAffine (C (C c)) from rfl,
    ev_mk]
  simp [Polynomial.evalEval]

lemma ev_XClass {x0 y0 : k} (h : W.toAffine.Equation x0 y0) :
    ev W h (CoordinateRing.XClass W.toAffine x0) = 0 := by
  rw [CoordinateRing.XClass, ev_mk]; simp [Polynomial.evalEval]

lemma aM_inj : Function.Injective
    (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
  IsFractionRing.injective _ _

lemma one_mem_loc (Q : W.toAffine.Point) : (1 : W.toAffine.FunctionField) ∈ localRing W Q := by
  cases Q with
  | zero => exact ⟨1, 1, one_ne_zero, by simp, le_rfl⟩
  | some x y h => exact ⟨1, 1, ev_one_ne W h.1, by simp⟩

lemma zero_mem_loc (Q : W.toAffine.Point) : (0 : W.toAffine.FunctionField) ∈ localRing W Q := by
  cases Q with
  | zero => exact ⟨0, 1, one_ne_zero, by simp, by simp [vinf_zero]⟩
  | some x y h => exact ⟨0, 1, ev_one_ne W h.1, by simp⟩

lemma twist_ne {n : ℕ} {A Q : W.toAffine.Point} (hQA : Q ≠ A) :
    twist W n A Q = localRing W Q := by
  rw [twist, if_neg hQA]

lemma twist_eq {n : ℕ} {A : W.toAffine.Point} :
    twist W n A A = {g | ∀ h ∈ maxIdeal W A, g * h ^ n ∈ localRing W A} := by
  rw [twist, if_pos rfl]

/-- elements of the maximal ideal at infinity -/
lemma maxIdeal_zero {h : W.toAffine.FunctionField} (hh : h ∈ maxIdeal W .zero) :
    ∃ a b : W.toAffine.CoordinateRing, b ≠ 0 ∧
      h * algebraMap _ W.toAffine.FunctionField b = algebraMap _ _ a ∧
      (a = 0 ∨ vinf W a < vinf W b) := by
  obtain ⟨⟨a, b, hb, hab, hv⟩, hinv⟩ := hh
  refine ⟨a, b, hb, hab, ?_⟩
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  by_contra hlt
  apply hinv
  have hb' : algebraMap _ W.toAffine.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (aM_inj W)).2 hb
  have ha' : algebraMap _ W.toAffine.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (aM_inj W)).2 ha
  have hh0 : h ≠ 0 := by rintro rfl; simp at hab; exact ha' hab.symm
  refine ⟨b, a, ha, ?_, by unfold vinf at *; omega⟩
  rw [← hab]; field_simp

lemma maxIdeal_some {x0 y0 : k} {hA : W.toAffine.Nonsingular x0 y0}
    {h : W.toAffine.FunctionField} (hh : h ∈ maxIdeal W (.some x0 y0 hA)) :
    ∃ a b : W.toAffine.CoordinateRing, b ∉ CoordinateRing.XYIdeal W.toAffine x0 (C y0) ∧
      h * algebraMap _ W.toAffine.FunctionField b = algebraMap _ _ a ∧
      a ∈ CoordinateRing.XYIdeal W.toAffine x0 (C y0) := by
  obtain ⟨⟨a, b, hb, hab⟩, hinv⟩ := hh
  refine ⟨a, b, hb, hab, ?_⟩
  by_contra ha
  apply hinv
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (Ideal.zero_mem _)
  have ha' : algebraMap _ W.toAffine.FunctionField a ≠ 0 :=
    (map_ne_zero_iff _ (aM_inj W)).2 ha0
  have hh0 : h ≠ 0 := by rintro rfl; simp at hab; exact ha' hab.symm
  refine ⟨b, a, ha, ?_⟩
  rw [← hab]; field_simp

lemma sq_in_X {x0 y0 : k} (hA : W.toAffine.Nonsingular x0 y0) {a : W.toAffine.CoordinateRing}
    (ha : a ∈ CoordinateRing.XYIdeal W.toAffine x0 (C y0)) :
    ∃ d e : W.toAffine.CoordinateRing, d ∉ CoordinateRing.XYIdeal W.toAffine x0 (C y0) ∧
      a ^ 2 * d = CoordinateRing.XClass W.toAffine x0 * e := by
  have hm := CoordinateRing.XYIdeal_neg_mul hA
  by_cases hy : W.toAffine.negY x0 y0 = y0
  · rw [hy] at hm
    have : a * a ∈ CoordinateRing.XIdeal W.toAffine x0 := hm ▸ Ideal.mul_mem_mul ha ha
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨1, e, ev_one_ne W hA.1, by rw [mul_one, sq, ← he, mul_comm]⟩
  · have hd : CoordinateRing.YClass W.toAffine (C (W.toAffine.negY x0 y0)) ∈
        CoordinateRing.XYIdeal W.toAffine x0 (C (W.toAffine.negY x0 y0)) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have : CoordinateRing.YClass W.toAffine (C (W.toAffine.negY x0 y0)) * a ∈
        CoordinateRing.XIdeal W.toAffine x0 := hm ▸ Ideal.mul_mem_mul hd ha
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 this
    refine ⟨CoordinateRing.YClass W.toAffine (C (W.toAffine.negY x0 y0)), e * a, ?_, ?_⟩
    · rw [mem_xy_iff W hA.1, CoordinateRing.YClass, ev_mk]
      simp only [Polynomial.evalEval, eval_sub, eval_X, eval_C]
      exact sub_ne_zero.2 (Ne.symm hy)
    · calc a ^ 2 * CoordinateRing.YClass W.toAffine (C (W.toAffine.negY x0 y0))
          = a * (CoordinateRing.YClass W.toAffine (C (W.toAffine.negY x0 y0)) * a) := by ring
        _ = _ := by rw [← he]; ring


lemma liouville_aff [IsAlgClosed k] [W.IsElliptic] (f : W.toAffine.FunctionField)
    (hf : ∀ (x0 y0 : k) (h : W.toAffine.Nonsingular x0 y0), f ∈ localRing W (.some x0 y0 h)) :
    ∃ r, f = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r := by
  let I : Submodule W.toAffine.CoordinateRing W.toAffine.CoordinateRing :=
    { carrier := {b | ∃ a : W.toAffine.CoordinateRing, f * algebraMap _ W.toAffine.FunctionField b = algebraMap _ _ a}
      add_mem' := by
        rintro b1 b2 ⟨a1, h1⟩ ⟨a2, h2⟩
        exact ⟨a1 + a2, by rw [map_add, map_add, mul_add, h1, h2]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨a, h⟩
        exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, ← h]; ring⟩ }
  by_cases hI : I = ⊤
  · have : (1 : W.toAffine.CoordinateRing) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by simpa using ha⟩
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨x0, y0, heq, rfl⟩ := exists_point W m
  have hns : W.toAffine.Nonsingular x0 y0 := (W.toAffine.equation_iff_nonsingular).1 heq
  obtain ⟨a, b, hb, hab⟩ := hf x0 y0 hns
  exact absurd (hIm ⟨a, hab⟩) hb

lemma vinf_X : vinf W (CoordinateRing.mk W.toAffine (C X)) = 2 := by
  have := vinf_algebraMap W X
  rw [natDegree_X] at this
  exact this

lemma nosec [IsAlgClosed k] [W.IsElliptic] (A : W.toAffine.Point) (c : W.toAffine.FunctionField)
    (hc0 : c ≠ 0) (hc : ∀ Q, ∀ g ∈ twist W 2 A Q, g * c ∈ localRing W Q) : False := by
  have hne : ∀ Q, Q ≠ A → c ∈ localRing W Q := by
    intro Q hQ
    have := hc Q 1 (by rw [twist_ne W hQ]; exact one_mem_loc W Q)
    simpa using this
  cases A with
  | zero =>
    obtain ⟨r, rfl⟩ := liouville_aff W c (fun x0 y0 h => hne _ (by simp))
    have hr : r ≠ 0 := by rintro rfl; simp at hc0
    have hx : algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine (C X)) ∈
        twist W 2 .zero .zero := by
      rw [twist_eq]
      intro h hh
      obtain ⟨a, b, hb, hab, hv⟩ := maxIdeal_zero W hh
      refine ⟨CoordinateRing.mk W.toAffine (C X) * a ^ 2, b ^ 2, pow_ne_zero _ hb, ?_, ?_⟩
      · rw [map_mul, map_pow, map_pow, ← hab]; ring
      · change vinf W _ ≤ vinf W _
        by_cases ha : a = 0
        · subst ha; simp [vinf_zero]
        rcases hv with hv | hv
        · exact absurd hv ha
        have hX : CoordinateRing.mk W.toAffine (C X) ≠ 0 := by
          intro h0; have := vinf_X W; rw [h0, vinf_zero] at this; omega
        rw [vinf_mul W hX (pow_ne_zero 2 ha), sq, sq, vinf_mul W ha ha, vinf_mul W hb hb, vinf_X]
        omega
    obtain ⟨a, b, hb, hab, hv⟩ := hc .zero _ hx
    have hX : CoordinateRing.mk W.toAffine (C X) ≠ 0 := by
      intro h0; have := vinf_X W; rw [h0, vinf_zero] at this; omega
    have hab' : CoordinateRing.mk W.toAffine (C X) * r * b = a := by
      apply aM_inj W; rw [map_mul, map_mul, ← hab]
    have e1 := vinf_mul W (mul_ne_zero hX hr) hb
    have e2 := vinf_mul W hX hr
    rw [hab', e2, vinf_X] at e1
    change vinf W a ≤ vinf W b at hv
    omega
  | some x0 y0 hA =>
    have hinf := hne .zero (by simp)
    have hcA : c ∈ localRing W (.some x0 y0 hA) := by
      have := hc (.some x0 y0 hA) 1 (by
        rw [twist_eq]
        intro h hh
        obtain ⟨a, b, hb, hab, -⟩ := maxIdeal_some W hh
        refine ⟨a ^ 2, b ^ 2, ?_, ?_⟩
        · rw [mem_xy_iff W hA.1, map_pow]; rw [mem_xy_iff W hA.1] at hb; exact pow_ne_zero _ hb
        · rw [map_pow, map_pow, ← hab]; ring)
      simpa using this
    obtain ⟨r, rfl⟩ := liouville_aff W c (fun x1 y1 h => by
      by_cases hh : (WeierstrassCurve.Affine.Point.some x1 y1 h) = .some x0 y0 hA
      · rw [hh]; exact hcA
      · exact hne _ hh)
    have hr : r ≠ 0 := by rintro rfl; simp at hc0
    obtain ⟨a, b, hb, hab, hv⟩ := hinf
    have hab' : r * b = a := by apply aM_inj W; rw [map_mul, hab]
    have ha : a ≠ 0 := by rw [← hab']; exact mul_ne_zero hr hb
    have e1 := vinf_mul W hr hb
    rw [hab'] at e1
    change vinf W a ≤ vinf W b at hv
    obtain ⟨c0, rfl⟩ := vinf_eq_zero W hr (by omega)
    have hc00 : c0 ≠ 0 := by rintro rfl; simp at hr
    have hXne : algebraMap _ W.toAffine.FunctionField (CoordinateRing.XClass W.toAffine x0) ≠ 0 :=
      (map_ne_zero_iff _ (aM_inj W)).2 (CoordinateRing.XClass_ne_zero x0)
    have hg : (algebraMap _ W.toAffine.FunctionField (CoordinateRing.XClass W.toAffine x0))⁻¹ ∈
        twist W 2 (.some x0 y0 hA) (.some x0 y0 hA) := by
      rw [twist_eq]
      intro h hh
      obtain ⟨a, b, hb, hab, ha⟩ := maxIdeal_some W hh
      obtain ⟨d, e, hd, hde⟩ := sq_in_X W hA ha
      refine ⟨e, b ^ 2 * d, ?_, ?_⟩
      · rw [mem_xy_iff W hA.1, map_mul, map_pow]; rw [mem_xy_iff W hA.1] at hb hd
        exact mul_ne_zero (pow_ne_zero _ hb) hd
      · have : algebraMap _ W.toAffine.FunctionField (CoordinateRing.XClass W.toAffine x0) *
            algebraMap _ W.toAffine.FunctionField e =
            (h * algebraMap _ W.toAffine.FunctionField b) ^ 2 * algebraMap _ _ d := by
          rw [hab, ← map_mul, ← map_pow, ← map_mul, hde]
        field_simp
        rw [this, map_mul, map_pow]; ring
    obtain ⟨a2, b2, hb2, hab2⟩ := hc _ _ hg
    have key : algebraMap k W.toAffine.CoordinateRing c0 * b2 =
        CoordinateRing.XClass W.toAffine x0 * a2 := by
      apply aM_inj W
      rw [map_mul, map_mul, ← hab2]
      field_simp
    have := congrArg (ev W hA.1) key
    rw [map_mul, map_mul, ev_algebraMap, ev_XClass, zero_mul] at this
    rw [mem_xy_iff W hA.1] at hb2
    exact mul_ne_zero hc00 hb2 this


/-- the polynomial matrix of the counterexample: rows e0, e1, X^3 e2 + f2 -/
noncomputable def Mp : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) k[X] :=
  Matrix.of fun i c => Sum.elim (![![1, 0, 0], ![0, 1, 0], ![0, 0, X ^ 3]] i)
    (![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]] i) c

noncomputable def phiK : k[X] →+* W.toAffine.FunctionField :=
  (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
    (algebraMap k[X] W.toAffine.CoordinateRing)

noncomputable def M0 : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) W.toAffine.FunctionField :=
  (Mp (k := k)).map (phiK W)

lemma plucker_eq (σ : Fin 3 → Fin 3 ⊕ Fin 3) :
    plucker (M0 W) σ = phiK W ((Mp (k := k)).submatrix id σ).det := by
  rw [plucker, M0, RingHom.map_det]
  rfl

lemma det_deg (σ : Fin 3 → Fin 3 ⊕ Fin 3) :
    (((Mp (k := k)).submatrix id σ).det).natDegree ≤ 3 := by
  have h0 : ∀ c, ((Mp (k := k)) 0 c).natDegree ≤ 0 := by
    rintro (c | c) <;> fin_cases c <;> simp [Mp]
  have h1 : ∀ c, ((Mp (k := k)) 1 c).natDegree ≤ 0 := by
    rintro (c | c) <;> fin_cases c <;> simp [Mp]
  have h2 : ∀ c, ((Mp (k := k)) 2 c).natDegree ≤ 3 := by
    rintro (c | c) <;> fin_cases c <;> simp [Mp]
  have ht : ∀ a b c, ((Mp (k := k)) 0 a * Mp 1 b * Mp 2 c).natDegree ≤ 3 := by
    intro a b c
    have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (h0 a) (h1 b)) (h2 c)
    simpa using this
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id]
  have hsub : ∀ p q : k[X], p.natDegree ≤ 3 → q.natDegree ≤ 3 → (p - q).natDegree ≤ 3 :=
    fun p q hp hq => (natDegree_sub_le p q).trans (max_le hp hq)
  have hadd : ∀ p q : k[X], p.natDegree ≤ 3 → q.natDegree ≤ 3 → (p + q).natDegree ≤ 3 :=
    fun p q hp hq => (natDegree_add_le p q).trans (max_le hp hq)
  exact hsub _ _ (hadd _ _ (hadd _ _ (hsub _ _ (hsub _ _ (ht _ _ _) (ht _ _ _)) (ht _ _ _))
    (ht _ _ _)) (ht _ _ _)) (ht _ _ _)

lemma mkX_ne : CoordinateRing.mk W.toAffine (C X) ≠ 0 := by
  intro h0; have := vinf_X W; rw [h0, vinf_zero] at this; omega

lemma mkY_ne : CoordinateRing.mk W.toAffine Y ≠ 0 := by
  intro h0; have := vinf_Y W; rw [h0, vinf_zero] at this; omega

lemma twist_inf_of_poly (P : k[X]) (hP : P.natDegree ≤ 3) :
    phiK W P ∈ twist W 6 .zero .zero := by
  rw [twist_eq]
  intro h hh
  obtain ⟨a, b, hb, hab, hv⟩ := maxIdeal_zero W hh
  refine ⟨algebraMap k[X] W.toAffine.CoordinateRing P * a ^ 6, b ^ 6, pow_ne_zero _ hb, ?_, ?_⟩
  · rw [phiK, RingHom.comp_apply, map_mul, map_pow, map_pow, ← hab]; ring
  · change vinf W _ ≤ vinf W _
    by_cases ha : a = 0
    · subst ha; simp [vinf_zero]
    by_cases hP0 : P = 0
    · subst hP0; simp [vinf_zero]
    rcases hv with hv | hv
    · exact absurd hv ha
    have hPne : algebraMap k[X] W.toAffine.CoordinateRing P ≠ 0 := by
      intro h0; apply hP0
      exact (FaithfulSMul.algebraMap_injective k[X] W.toAffine.CoordinateRing) (h0.trans (map_zero _).symm)
    have pw : ∀ (z : W.toAffine.CoordinateRing), z ≠ 0 → vinf W (z ^ 6) = 6 * vinf W z := by
      intro z hz
      have e : ∀ n : ℕ, vinf W (z ^ n) = n * vinf W z := by
        intro n; induction n with
        | zero => simp [vinf]
        | succ n ih => rw [pow_succ, vinf_mul W (pow_ne_zero _ hz) hz, ih]; ring
      exact e 6
    rw [vinf_mul W hPne (pow_ne_zero 6 ha), pw a ha, pw b hb, vinf_algebraMap]
    omega


lemma vinf_pow {z : W.toAffine.CoordinateRing} (hz : z ≠ 0) (n : ℕ) :
    vinf W (z ^ n) = n * vinf W z := by
  induction n with
  | zero => simp [vinf]
  | succ n ih => rw [pow_succ, vinf_mul W (pow_ne_zero _ hz) hz, ih]; ring

lemma mem_aff_alg {x y : k} (h : W.toAffine.Nonsingular x y) (r : W.toAffine.CoordinateRing) :
    algebraMap _ W.toAffine.FunctionField r ∈ localRing W (.some x y h) :=
  ⟨r, 1, ev_one_ne W h.1, by simp⟩

lemma plucker_ok : PluckerSectionsOfSixP W (M0 W) := by
  intro Q
  have hxK : algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine (C X)) ≠ 0 :=
    (map_ne_zero_iff _ (aM_inj W)).2 (mkX_ne W)
  have hyK : algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine Y) ≠ 0 :=
    (map_ne_zero_iff _ (aM_inj W)).2 (mkY_ne W)
  constructor
  · intro σ
    rw [plucker_eq]
    cases Q with
    | zero => exact twist_inf_of_poly W _ (det_deg σ)
    | some x y h =>
      rw [twist_ne W (Point.some_ne_zero h)]
      exact mem_aff_alg W h _
  · cases Q with
    | some x y h =>
      refine ⟨![Sum.inl 0, Sum.inl 1, Sum.inr 2], fun g hg => ⟨g, ?_, ?_⟩⟩
      · rwa [twist_ne W (Point.some_ne_zero h)] at hg
      · rw [plucker_eq]
        simp [Mp, Matrix.det_fin_three]
    | zero =>
      refine ⟨![Sum.inl 0, Sum.inl 1, Sum.inl 2], fun g hg => ?_⟩
      have hmax : algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine (C X)) /
          algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine Y) ∈
          maxIdeal W .zero := by
        refine ⟨⟨CoordinateRing.mk W.toAffine (C X), CoordinateRing.mk W.toAffine Y, mkY_ne W,
          by field_simp, ?_⟩, ?_⟩
        · change vinf W _ ≤ vinf W _
          rw [vinf_X, vinf_Y]; omega
        · rintro ⟨a, b, hb, hab, hv⟩
          change vinf W a ≤ vinf W b at hv
          have e : CoordinateRing.mk W.toAffine Y * b = CoordinateRing.mk W.toAffine (C X) * a := by
            apply aM_inj W
            rw [map_mul, map_mul, ← hab]
            field_simp
          have ha : a ≠ 0 := by
            rintro rfl; rw [mul_zero] at e; exact mul_ne_zero (mkY_ne W) hb e
          have := congrArg (vinf W) e
          rw [vinf_mul W (mkY_ne W) hb, vinf_mul W (mkX_ne W) ha, vinf_X, vinf_Y] at this
          omega
      have hg' := (twist_eq W ▸ hg) _ hmax
      obtain ⟨a, b, hb, hab, hv⟩ := hg'
      change vinf W a ≤ vinf W b at hv
      refine ⟨g / algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine (C X)) ^ 3,
        ⟨a * CoordinateRing.mk W.toAffine Y ^ 6, b * CoordinateRing.mk W.toAffine (C X) ^ 9,
          mul_ne_zero hb (pow_ne_zero _ (mkX_ne W)), ?_, ?_⟩, ?_⟩
      · rw [map_mul, map_mul, map_pow, map_pow, ← hab]
        field_simp
      · change vinf W _ ≤ vinf W _
        by_cases ha : a = 0
        · subst ha; simp [vinf_zero]
        rw [vinf_mul W ha (pow_ne_zero _ (mkY_ne W)), vinf_mul W hb (pow_ne_zero _ (mkX_ne W)),
          vinf_pow W (mkY_ne W), vinf_pow W (mkX_ne W), vinf_X, vinf_Y]
        omega
      · rw [plucker_eq]
        have : ((Mp (k := k)).submatrix id ![Sum.inl 0, Sum.inl 1, Sum.inl 2]).det = X ^ 3 := by
          simp [Mp, Matrix.det_fin_three]
        rw [this, map_pow]
        have hX : phiK W X = algebraMap _ W.toAffine.FunctionField (CoordinateRing.mk W.toAffine (C X)) :=
          rfl
        rw [hX]
        field_simp

lemma M0_li : LinearIndependent W.toAffine.FunctionField (M0 W) := by
  refine Fintype.linearIndependent_iff.mpr (fun g hg i => ?_)
  have e0 := congrFun hg (Sum.inl 0)
  have e1 := congrFun hg (Sum.inl 1)
  have e2 := congrFun hg (Sum.inr 2)
  simp [M0, Mp, Fin.sum_univ_three] at e0 e1 e2
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

lemma M0_lag : M0 W * Matrix.J (Fin 3) W.toAffine.FunctionField * (M0 W).transpose = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.J,
    Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, M0, Mp, Matrix.map_apply, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp


lemma zero_mem_twist (n : ℕ) (A Q : W.toAffine.Point) :
    (0 : W.toAffine.FunctionField) ∈ twist W n A Q := by
  by_cases hQ : Q = A
  · subst hQ; rw [twist_eq]; intro h _; rw [zero_mul]; exact zero_mem_loc W Q
  · rw [twist_ne W hQ]; exact zero_mem_loc W Q

lemma core [IsAlgClosed k] [W.IsElliptic] (A B C' : W.toAffine.Point)
    (ψ : (Fin 3 ⊕ Fin 3 → W.toAffine.FunctionField) →ₗ[W.toAffine.FunctionField]
      (Fin 3 → W.toAffine.FunctionField))
    (hsurj : Function.Surjective ψ)
    (hker : LinearMap.ker ψ = Submodule.span W.toAffine.FunctionField (Set.range (M0 W)))
    (hst : ∀ Q : W.toAffine.Point, ψ '' stalkSix W Q = stalkSum W A B C' Q) : False := by
  let f : (Fin 3 ⊕ Fin 3 → W.toAffine.FunctionField) →ₗ[W.toAffine.FunctionField]
      W.toAffine.FunctionField := LinearMap.proj (Sum.inr 0)
  have hle : LinearMap.ker ψ ≤ LinearMap.ker f := by
    rw [hker, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.proj_apply]
    fin_cases i <;> simp [M0, Mp]
  let φ := ((LinearMap.ker ψ).liftQ f hle).comp
    (ψ.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hφ : ∀ u, φ (ψ u) = u (Sum.inr 0) := by
    intro u
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rfl
  have hloc : ∀ Q, ∀ w ∈ stalkSum W A B C' Q, φ w ∈ localRing W Q := by
    intro Q w hw
    rw [← hst Q] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hφ]; exact hu _
  let c : Fin 3 → W.toAffine.FunctionField := fun j => φ (fun j' => if j = j' then 1 else 0)
  have hsum : ∀ w, φ w = ∑ j, w j * c j := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ φ w]
    rfl
  have hlin : ∀ j g, φ (Pi.single j g) = g * c j := by
    intro j g
    rw [hsum, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hφ (Pi.single (Sum.inr 0) 1)
    rw [hsum] at h1
    simp [hall] at h1
  refine nosec W (![A, B, C'] j) (c j) hj (fun Q g hg => ?_)
  rw [← hlin]
  apply hloc
  intro j'
  by_cases hjj : j' = j
  · subst hjj; simpa using hg
  · simp only [Pi.single_apply, hjj, if_false]
    exact zero_mem_twist W 2 _ Q

end X285w3

noncomputable def W0 : WeierstrassCurve ℂ := ⟨0, 0, 0, 0, 1⟩

instance W0_ell : W0.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  simp [W0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355753.main) := by
  intro hM
  obtain ⟨A, B, C', -, ψ, hsurj, hker, hst⟩ :=
    hM ℂ W0 (X285w3.M0 W0) (X285w3.M0_li W0) (X285w3.M0_lag W0) (X285w3.plucker_ok W0)
  exact X285w3.core W0 A B C' ψ hsurj hker hst
