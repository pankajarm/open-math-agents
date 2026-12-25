import OMAStatements.S_mo_290227
import Mathlib

namespace OMA_H_S
open Polynomial Ring WithZero

section gen
variable {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  [Field K] [Algebra A K] [IsFractionRing A K]

noncomputable def v (x : K) : ℤ := log (ordFrac A x)

lemma ne (x : K) (hx : x ≠ 0) : ordFrac A x ≠ 0 := (_root_.map_ne_zero (ordFrac A : K →*₀ ℤᵐ⁰)).2 hx

lemma eq_exp (x : K) (hx : x ≠ 0) : ordFrac A x = exp (v (A := A) x) := (exp_log (ne x hx)).symm

lemma v_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) : v (A := A) (x * y) = v (A := A) x + v (A := A) y := by
  unfold v; rw [map_mul, log_mul (ne x hx) (ne y hy)]

lemma v_pow (x : K) (n : ℕ) : v (A := A) (x ^ n) = n * v (A := A) x := by
  unfold v; rw [map_pow, log_pow]; simp

lemma v_inv (x : K) : v (A := A) x⁻¹ = - v (A := A) x := by
  unfold v; rw [map_inv₀, log_inv]

lemma v_alg (a : A) (ha : a ≠ 0) (n : ℕ) (hn : ord A a = n) : v (A := A) (algebraMap A K a) = n := by
  unfold v
  rw [ordFrac_eq_ord A ha, ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_of_ne_zero ha) hn]
  rfl

lemma v_nonneg (a : A) (ha : a ≠ 0) : 0 ≤ v (A := A) (algebraMap A K a) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ord_ne_top (R := A) (mem_nonZeroDivisors_of_ne_zero ha))
  rw [v_alg a ha n hn.symm]; omega

lemma v_unit (a : A) (ha : IsUnit a) : v (A := A) (algebraMap A K a) = 0 := by
  have := v_alg (K := K) a ha.ne_zero 0 (by simpa using ord_of_isUnit ha)
  simpa using this

lemma int_nonneg (y : K) (hy : y ≠ 0) (h : IsIntegral A y) : 0 ≤ v (A := A) y := by
  classical
  obtain ⟨⟨d, hd⟩, hd'⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (S := K) (Finset.image (fun i => y ^ i) (Finset.range (minpoly A y).natDegree))
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : algebraMap A K d ≠ 0 := by simpa using hd0
  have key : ∀ n : ℕ, IsLocalization.IsInteger A (algebraMap A K d * y ^ n) := by
    intro n
    have hm := minpoly.monic h
    have e : y ^ n = aeval y (X ^ n %ₘ minpoly A y) := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval A y)]; simp
    have hdeg : ∀ i ∈ (X ^ n %ₘ minpoly A y).support, i < (minpoly A y).natDegree := by
      intro i hi
      have h1 := le_degree_of_mem_supp i hi
      have h2 := degree_modByMonic_lt (X ^ n) hm
      have h3 := lt_of_le_of_lt h1 h2
      rw [degree_eq_natDegree hm.ne_zero] at h3
      exact_mod_cast h3
    rw [e, aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_induction _ (IsLocalization.IsInteger A) (fun _ _ => IsLocalization.isInteger_add)
      IsLocalization.isInteger_zero (fun i hi => ?_)
    rw [mul_left_comm]
    have := hd' (y ^ i) (Finset.mem_image_of_mem _ (Finset.mem_range.2 (hdeg i hi)))
    rw [Algebra.smul_def] at this
    exact IsLocalization.isInteger_mul ⟨_, rfl⟩ this
  by_contra hc
  obtain ⟨a, ha⟩ := key ((v (A := A) (algebraMap A K d)).toNat + 1)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact mul_ne_zero hdK (pow_ne_zero _ hy) ha.symm
  have h1 := v_nonneg (K := K) a ha0
  rw [ha, v_mul _ _ hdK (pow_ne_zero _ hy), v_pow] at h1
  have h2 := v_nonneg (K := K) d hd0
  have h3 : v (A := A) y ≤ -1 := by omega
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℤ) ≤ ((v (A := A) (algebraMap A K d)).toNat + 1 : ℕ) by positivity)
  omega

lemma int_unit (y : K) (hy : y ≠ 0) (h : IsIntegral A y) (h' : IsIntegral A y⁻¹) : v (A := A) y = 0 := by
  have h1 := int_nonneg y hy h
  have h2 := int_nonneg (A := A) y⁻¹ (inv_ne_zero hy) h'
  rw [v_inv] at h2
  omega

end gen

def R0 : Subalgebra ℝ ℂ[X] where
  carrier := {p | (p.eval 0).im = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [eval_mul, Complex.mul_im, ha, hb]; ring
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [eval_add, Complex.add_im, ha, hb]; ring
  algebraMap_mem' r := by
    simp [Polynomial.algebraMap_apply]

lemma memR (p : ℂ[X]) : p ∈ R0 ↔ (p.eval 0).im = 0 := Iff.rfl

noncomputable def ev : R0 →+* ℝ where
  toFun p := (p.1.eval 0).re
  map_one' := by simp
  map_zero' := by simp
  map_mul' a b := by
    have ha : (a.1.eval 0).im = 0 := a.2
    simp [Complex.mul_re, ha]
  map_add' a b := by simp

noncomputable def M : Ideal R0 := RingHom.ker ev

instance : M.IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨algebraMap ℝ R0 r, by simp [ev, Polynomial.algebraMap_apply]⟩

lemma memM (p : R0) : p ∈ M ↔ p.1.eval 0 = 0 := by
  have h : (p.1.eval 0).im = 0 := p.2
  unfold M
  rw [RingHom.mem_ker]
  constructor
  · intro h'; exact Complex.ext h' h
  · intro h'; show (p.1.eval 0).re = 0; rw [h']; rfl

noncomputable def zX (z : ℂ) : R0 := ⟨C z * X, by simp [memR]⟩
noncomputable abbrev x0 : R0 := zX 1
noncomputable abbrev u0 : R0 := zX Complex.I

lemma decomp (z : ℂ) : zX z = algebraMap ℝ R0 z.re * x0 + algebraMap ℝ R0 z.im * u0 := by
  apply Subtype.ext
  show C z * X = C (z.re : ℂ) * (C 1 * X) + C (z.im : ℂ) * (C Complex.I * X)
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add, map_mul, map_one]; ring

lemma mulX (q : ℂ[X]) : q * X ∈ Algebra.adjoin ℝ ({x0.1, u0.1} : Set ℂ[X]) := by
  have hx : x0.1 ∈ Algebra.adjoin ℝ ({x0.1, u0.1} : Set ℂ[X]) := Algebra.subset_adjoin (Or.inl rfl)
  have hC : ∀ z : ℂ, C z * X ∈ Algebra.adjoin ℝ ({x0.1, u0.1} : Set ℂ[X]) := by
    intro z
    have := congrArg Subtype.val (decomp z)
    change C z * X = algebraMap ℝ ℂ[X] z.re * x0.1 + algebraMap ℝ ℂ[X] z.im * u0.1 at this
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (Or.inr rfl)))
  induction q using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [add_mul]; exact add_mem hp hq
  | monomial n a ih =>
    have : C a * X ^ (n+1) * X = (C a * X ^ n * X) * x0.1 := by
      show _ = _ * (C 1 * X)
      rw [map_one]; ring
    rw [this]; exact mul_mem ih hx

lemma adj : Algebra.adjoin ℝ ({x0.1, u0.1} : Set ℂ[X]) = R0 := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro p (rfl | rfl)
    · exact x0.2
    · exact u0.2
  · intro p hp
    have h : p = p.divX * X + C (p.coeff 0) := (divX_mul_X_add p).symm
    rw [h]
    refine add_mem (mulX _) ?_
    have h0 : (p.coeff 0).im = 0 := by rw [coeff_zero_eq_eval_zero]; exact hp
    have : C (p.coeff 0) = algebraMap ℝ ℂ[X] (p.coeff 0).re := by
      rw [Polynomial.algebraMap_apply]
      congr 1
      exact Complex.ext rfl h0
    rw [this]; exact Subalgebra.algebraMap_mem _ _

instance : Algebra.FiniteType ℝ R0 := by
  refine ⟨(Subalgebra.fg_top R0).2 ?_⟩
  exact ⟨{x0.1, u0.1}, by simpa using adj⟩

instance : IsNoetherianRing R0 := Algebra.FiniteType.isNoetherianRing ℝ R0

instance : Algebra.IsIntegral R0 ℂ[X] := by
  constructor
  intro p
  have hI : IsIntegral R0 (C Complex.I : ℂ[X]) := by
    refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
    simp [← map_pow]
  have hX : IsIntegral R0 (X : ℂ[X]) := by
    have : (X : ℂ[X]) = algebraMap R0 ℂ[X] x0 := by
      show (X : ℂ[X]) = C 1 * X
      simp
    rw [this]; exact isIntegral_algebraMap
  induction p using Polynomial.induction_on with
  | C a =>
    have h : ∀ r : ℝ, IsIntegral R0 (C (r : ℂ) : ℂ[X]) := by
      intro r
      have : (C (r:ℂ) : ℂ[X]) = algebraMap R0 ℂ[X] (algebraMap ℝ R0 r) := rfl
      rw [this]; exact isIntegral_algebraMap
    have : (C a : ℂ[X]) = C (a.re : ℂ) + C (a.im : ℂ) * C Complex.I := by
      conv_lhs => rw [← Complex.re_add_im a]
      rw [map_add, map_mul]
    rw [this]; exact (h _).add ((h _).mul hI)
  | add p q hp hq => exact hp.add hq
  | monomial n a ih => rw [pow_succ, ← mul_assoc]; exact ih.mul hX

instance : Ring.KrullDimLE 1 R0 := by
  have : FaithfulSMul R0 ℂ[X] := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine Ring.KrullDimLE.mk₁' (fun P hP hPp => ?_)
  obtain ⟨Q, _, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := ℂ[X]) P (⊥ : Ideal ℂ[X])
    (by
      rw [Ideal.comap_bot_of_injective (algebraMap R0 ℂ[X]) Subtype.val_injective]
      exact bot_le)
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply hP
    rw [← hQ, Ideal.comap_bot_of_injective (algebraMap R0 ℂ[X]) Subtype.val_injective]
  have : Q.IsMaximal := hQp.isMaximal hQ0
  rw [← hQ]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

abbrev A0 := Localization.AtPrime M

set_option synthInstance.maxHeartbeats 1000000 in
instance : IsNoetherianRing A0 := IsLocalization.isNoetherianRing M.primeCompl A0 inferInstance

set_option synthInstance.maxHeartbeats 1000000 in
instance : Ring.KrullDimLE 1 A0 := by
  rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height M A0, Nat.cast_one]
  have h1 : ringKrullDim R0 ≤ 1 := by
    simpa using (Ring.krullDimLE_iff (R := R0) (n := 1)).1 inferInstance
  exact le_trans (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top inferInstance)) h1

section loc
variable {A : Type} [CommRing A] [Algebra R0 A] [IsLocalization.AtPrime A M] [IsDomain A]
  [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsLocalRing A]


lemma f_inj : Function.Injective (algebraMap R0 A) :=
  IsLocalization.injective A (M := M.primeCompl) M.primeCompl_le_nonZeroDivisors

lemma unit_of (t : R0) (ht : t.1.eval 0 ≠ 0) : IsUnit (algebraMap R0 A t) :=
  IsLocalization.map_units A (⟨t, fun h => ht ((memM t).1 h)⟩ : M.primeCompl)

lemma maxA : IsLocalRing.maximalIdeal A = Ideal.span {algebraMap R0 A x0, algebraMap R0 A u0} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M A]
  have : M = Ideal.span {x0, u0} := by
    apply le_antisymm
    · intro p hp
      rw [memM] at hp
      have h1 : p.1.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hp
      have h2 : p.1 = p.1.divX * X := by
        conv_lhs => rw [← divX_mul_X_add p.1, h1]
        simp
      set q := p.1.divX with hq
      have hm : q.divX * X ∈ R0 := by simp [memR]
      have e : p = zX (q.coeff 0) + (⟨q.divX * X, hm⟩ : R0) * x0 := by
        apply Subtype.ext
        show p.1 = C (q.coeff 0) * X + q.divX * X * (C 1 * X)
        rw [h2, map_one]
        conv_lhs => rw [← divX_mul_X_add q]
        ring
      rw [e, decomp]
      have hx : x0 ∈ Ideal.span {x0, u0} := Ideal.subset_span (Or.inl rfl)
      have hu : u0 ∈ Ideal.span {x0, u0} := Ideal.subset_span (Or.inr rfl)
      exact add_mem (add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hu))
        (Ideal.mul_mem_left _ _ hx)
    · rw [Ideal.span_le]
      rintro p (rfl | rfl) <;> (rw [SetLike.mem_coe, memM]; simp [zX])
  refine (congrArg (Ideal.map (algebraMap R0 A)) this).trans ?_
  rw [Ideal.map_span, Set.image_pair]

lemma x_ne : algebraMap R0 A x0 ≠ 0 := by
  rw [Ne, map_eq_zero_iff (algebraMap R0 A) (f_inj (A := A))]
  intro h
  have := congrArg Subtype.val h
  change C (1:ℂ) * X = 0 at this
  simp at this

lemma u_notin : algebraMap R0 A u0 ∉ Ideal.span {algebraMap R0 A x0} := by
  intro h
  rw [Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M.primeCompl a
  have h1 : algebraMap R0 A (r * x0) = algebraMap R0 A (u0 * s.1) := by
    rw [map_mul, map_mul, ← ha]
    change a * algebraMap R0 A s.1 = algebraMap R0 A r at hrs
    rw [← hrs]; ring
  have h2 := congrArg Subtype.val (f_inj (A := A) h1)
  change r.1 * (C 1 * X) = (C Complex.I * X) * s.1.1 at h2
  have h3 : r.1 = C Complex.I * s.1.1 := by
    apply mul_right_cancel₀ (X_ne_zero (R := ℂ))
    rw [map_one, one_mul] at h2
    rw [h2]; ring
  have h4 := congrArg (fun p : ℂ[X] => (p.eval 0).im) h3
  have hr : (r.1.eval 0).im = 0 := r.2
  have hs : (s.1.1.eval 0).im = 0 := s.1.2
  simp [hr, Complex.mul_im] at h4
  apply s.2
  show s.1 ∈ M
  rw [memM]
  exact Complex.ext h4.symm hs

lemma ord_x : Ring.ord A (algebraMap R0 A x0) = (2 : ℕ) := by
  let I : Ideal A := Ideal.span {algebraMap R0 A x0}
  let m := IsLocalRing.maximalIdeal A
  have hI : I ≤ m := by
    rw [show m = _ from maxA]
    exact Ideal.span_mono (by simp)
  let g : A →ₗ[A] A ⧸ I := LinearMap.toSpanSingleton A (A ⧸ I) (Ideal.Quotient.mk I (algebraMap R0 A u0))
  let h : (A ⧸ I) →ₗ[A] A ⧸ m := Submodule.factor hI
  have hg : ∀ a, g a = Ideal.Quotient.mk I (a * algebraMap R0 A u0) := fun a => rfl
  have hker : LinearMap.ker g = m := by
    have h1 : m ≤ LinearMap.ker g := by
      rw [show m = _ from maxA, Ideal.span_le]
      rintro p (rfl | rfl)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, hg, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, hg, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        have : u0 * u0 = x0 * (-x0) := by
          apply Subtype.ext
          show (C Complex.I * X) * (C Complex.I * X) = (C 1 * X) * -(C 1 * X)
          have : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
            rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
          rw [map_one]; linear_combination (X^2 : ℂ[X]) * this
        rw [← map_mul, this, map_mul]
        exact dvd_mul_right _ _
    refine ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le ?_ h1).symm
    intro htop
    have : (1:A) ∈ LinearMap.ker g := by rw [htop]; trivial
    rw [LinearMap.mem_ker, hg, one_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact u_notin this
  let g' : (A ⧸ m) →ₗ[A] A ⧸ I := Submodule.liftQ m g hker.ge
  have inj : Function.Injective g' := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  have surj : Function.Surjective h := Submodule.factor_surjective hI
  have ex : Function.Exact g' h := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hh : h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk m a := rfl
    rw [hh, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      rw [show m = _ from maxA, Ideal.mem_span_pair] at ha
      obtain ⟨b, c, rfl⟩ := ha
      refine ⟨Ideal.Quotient.mk m c, ?_⟩
      change g c = _
      rw [hg]
      apply Ideal.Quotient.eq.2
      have : c * algebraMap R0 A u0 - (b * algebraMap R0 A x0 + c * algebraMap R0 A u0) = -b * algebraMap R0 A x0 := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
      change g c = _ at hz
      rw [hg] at hz
      have h1 := hI (Ideal.Quotient.eq.1 hz)
      have h2 : c * algebraMap R0 A u0 ∈ m := by
        rw [show m = _ from maxA]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have := sub_mem h2 h1
      simpa using this
  have hs : IsSimpleModule A (A ⧸ m) :=
    isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal A).out
  have l1 : Module.length A (A ⧸ m) = 1 := Module.length_eq_one_iff.2 hs
  show Module.length A (A ⧸ I) = _
  rw [Module.length_eq_add_of_exact g' h inj surj ex, l1]
  rfl

variable {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]


lemma j_ne (a : A) (ha : a ≠ 0) : algebraMap A K a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 ha

lemma v_x : v (A := A) (algebraMap A K (algebraMap R0 A x0)) = 2 := v_alg _ (x_ne (A := A)) 2 (ord_x (A := A))

lemma v_zX (z : ℂ) (hz : z ≠ 0) : algebraMap A K (algebraMap R0 A (zX z)) ≠ 0 ∧ v (A := A) (algebraMap A K (algebraMap R0 A (zX z))) = 2 := by
  have hz0 : algebraMap R0 A (zX z) ≠ 0 := by
    rw [Ne, map_eq_zero_iff (algebraMap R0 A) (f_inj (A := A))]
    intro h
    have := congrArg Subtype.val h
    change C z * X = 0 at this
    simp [hz] at this
  have h0 := j_ne (K := K) _ hz0
  have hx := j_ne (K := K) _ (x_ne (A := A))
  refine ⟨h0, ?_⟩
  set y : K := algebraMap A K (algebraMap R0 A (zX z)) / algebraMap A K (algebraMap R0 A x0) with hy
  have hy0 : y ≠ 0 := div_ne_zero h0 hx
  let a : A := algebraMap R0 A (algebraMap ℝ R0 (2 * z.re))
  let b : A := algebraMap R0 A (algebraMap ℝ R0 (Complex.normSq z))
  have rel : zX z * zX z - algebraMap ℝ R0 (2 * z.re) * zX z * x0
      + algebraMap ℝ R0 (Complex.normSq z) * x0 * x0 = 0 := by
    apply Subtype.ext
    show (C z * X) * (C z * X) - C ((2 * z.re : ℝ) : ℂ) * (C z * X) * (C 1 * X)
      + C ((Complex.normSq z : ℝ) : ℂ) * (C 1 * X) * (C 1 * X) = 0
    have e1 : ((2 * z.re : ℝ) : ℂ) = z + (starRingEnd ℂ) z := by
      rw [Complex.add_conj]
    have e2 : ((Complex.normSq z : ℝ) : ℂ) = z * (starRingEnd ℂ) z := (Complex.mul_conj z).symm
    rw [e1, e2, map_one, map_add, map_mul]; ring
  have rel' := congrArg (fun t => algebraMap A K (algebraMap R0 A t)) rel
  simp only [map_add, map_sub, map_mul, map_zero] at rel'
  have quad : y ^ 2 - algebraMap A K a * y + algebraMap A K b = 0 := by
    rw [hy]; field_simp
    simp only [a, b, map_mul]
    linear_combination rel'
  have i1 : IsIntegral A y := by
    refine ⟨X ^ 2 - C a * X + C b, by monicity!, ?_⟩
    simpa using quad
  have hb : IsUnit b := by
    apply unit_of
    simp [Polynomial.algebraMap_apply, hz]
  have i2 : IsIntegral A y⁻¹ := by
    obtain ⟨c, hc⟩ := hb.exists_left_inv
    have hc' : algebraMap A K c * algebraMap A K b = 1 := by rw [← map_mul, hc, map_one]
    refine ⟨X ^ 2 - C (c * a) * X + C c, by monicity!, ?_⟩
    have : (y⁻¹) ^ 2 - algebraMap A K c * algebraMap A K a * y⁻¹ + algebraMap A K c = 0 := by
      field_simp
      linear_combination (algebraMap A K c) * quad - (1 : K) * hc'
    simpa using this
  have := int_unit (A := A) y hy0 i1 i2
  rw [hy, div_eq_mul_inv, v_mul _ _ h0 (inv_ne_zero hx), v_inv, v_x] at this
  omega

lemma v_A (a : A) (ha : a ≠ 0) : ∃ n : ℤ, v (A := A) (algebraMap A K a) = 2 * n := by
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M.primeCompl a
  change a * algebraMap R0 A s.1 = algebraMap R0 A r at hrs
  have hsu : IsUnit (algebraMap R0 A s.1) := IsLocalization.map_units A s
  have hr : algebraMap R0 A r ≠ 0 := by rw [← hrs]; exact mul_ne_zero ha hsu.ne_zero
  have e : v (A := A) (algebraMap A K a) = v (A := A) (algebraMap A K (algebraMap R0 A r)) := by
    rw [← hrs, map_mul, v_mul _ _ (j_ne (K := K) _ ha) (j_ne (K := K) _ hsu.ne_zero), v_unit _ hsu, add_zero]
  rw [e]
  have hr1 : r.1 ≠ 0 := by
    intro h
    apply hr
    have : r = 0 := Subtype.ext h
    rw [this, map_zero]
  obtain ⟨w, hw, hwd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r.1 hr1 0
  rw [map_zero, sub_zero] at hw hwd
  have hw0 : w.eval 0 ≠ 0 := by
    intro h
    apply hwd
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, h]
  generalize rootMultiplicity 0 r.1 = n at hw
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [v_unit _ (unit_of r (by rw [hw]; simpa using hw0))]; rfl
  | succ n =>
    set z := w.eval 0 with hz
    have ht : C z⁻¹ * w ∈ R0 := by
      rw [memR, eval_mul, eval_C, ← hz, inv_mul_cancel₀ hw0]; rfl
    let t : R0 := ⟨C z⁻¹ * w, ht⟩
    have htu : IsUnit (algebraMap R0 A t) := by
      apply unit_of
      show (C z⁻¹ * w).eval 0 ≠ 0
      rw [eval_mul, eval_C, ← hz, inv_mul_cancel₀ hw0]; exact one_ne_zero
    have er : r = x0 ^ n * zX z * t := by
      apply Subtype.ext
      show r.1 = (C 1 * X) ^ n * (C z * X) * (C z⁻¹ * w)
      have : (C z : ℂ[X]) * C z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
      rw [hw, map_one, one_mul, pow_succ]
      linear_combination (-(X ^ n * X * w) : ℂ[X]) * this
    have h1 := v_zX (A := A) (K := K) z hw0
    have hx := j_ne (K := K) _ (x_ne (A := A))
    refine ⟨n + 1, ?_⟩
    simp only [er, map_mul, map_pow]
    rw [v_mul _ _ (mul_ne_zero (pow_ne_zero _ hx) h1.1) (j_ne (K := K) _ htu.ne_zero),
      v_mul _ _ (pow_ne_zero _ hx) h1.1, v_pow, v_x, h1.2, v_unit _ htu]
    ring

end loc

section fin
variable (A K : Type) [CommRing A] [Algebra R0 A] [IsLocalization.AtPrime A M] [IsDomain A]
  [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsLocalRing A] [Algebra ℝ A] [IsScalarTower ℝ R0 A]
  [Field K] [Algebra A K] [IsFractionRing A K]

lemma third : ¬ IsField A ∧ Algebra.EssFiniteType ℝ A ∧ ∀ n : ℤ, OMA.S_mo_290227.InImage A K n ↔ Even n := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm := (IsLocalRing.isField_iff_maximalIdeal_eq).1 h
    apply x_ne (A := A)
    have : (algebraMap R0 A x0 : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [maxA]; exact Ideal.subset_span (by simp)
    rw [hm] at this
    simpa using this
  · have h1 : Algebra.EssFiniteType R0 A :=
      Algebra.EssFiniteType.of_isLocalization A M.primeCompl
    exact Algebra.EssFiniteType.comp ℝ R0 A
  · intro n
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at hx
      obtain ⟨p, hp⟩ := v_A (K := K) a ha0
      obtain ⟨q, hq⟩ := v_A (K := K) b hb0
      have hv : v (A := A) ((algebraMap A K a : K) / algebraMap A K b) = n := by
        unfold v; rw [h, log_exp]
      rw [div_eq_mul_inv, v_mul _ _ (j_ne (K := K) _ ha0) (inv_ne_zero (j_ne (K := K) _ hb0)), v_inv, hp, hq] at hv
      exact ⟨p - q, by omega⟩
    · rintro ⟨k, rfl⟩
      have hx := j_ne (K := K) _ (x_ne (A := A))
      refine ⟨algebraMap A K (algebraMap R0 A x0) ^ k, zpow_ne_zero _ hx, ?_⟩
      rw [map_zpow₀, eq_exp _ hx, (v_x (A := A) (K := K)), ← exp_zsmul]
      congr 1
      simp; ring

end fin

lemma fourth (B : Type) [CommRing B] [Algebra R0 B] [IsLocalization.AtPrime B M] [IsDomain B]
  [IsNoetherianRing B] [Ring.KrullDimLE 1 B] [IsLocalRing B] [Algebra ℝ B] [IsScalarTower ℝ R0 B] : (∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A) (_ : Ring.KrullDimLE 1 A)
        (_ : IsLocalRing A) (_ : Algebra ℝ A) (K : Type) (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K),
      ¬ IsField A ∧ Algebra.EssFiniteType ℝ A ∧ ∀ n : ℤ, OMA.S_mo_290227.InImage A K n ↔ Even n) :=
  ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    FractionRing B, inferInstance, inferInstance, inferInstance, third B (FractionRing B)⟩

end OMA_H_S

open OMA_H_S Polynomial Ring WithZero in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_290227.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ _ _ _ K _ _ _ hA
    constructor
    · intro hD
      obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible A
      have hp0 : p ≠ 0 := hp.ne_zero
      have hpK : algebraMap A K p ≠ 0 := by simpa using hp0
      have vp : v (A := A) (algebraMap A K p) = 1 := v_alg p hp0 1 (by simpa using ord_of_irreducible hp)
      constructor
      · intro x hx h
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
        have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have ha0 : a ≠ 0 := by
          rintro rfl; simp at hx
        obtain ⟨m, s, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hp
        obtain ⟨n, t, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hp
        have key : ∀ (s : Aˣ) (m : ℕ), v (A := A) (algebraMap A K (s * p ^ m)) = m := by
          intro s m
          rw [map_mul, v_mul _ _ (by simp) (by rw [map_pow]; exact pow_ne_zero _ hpK),
            v_unit _ s.isUnit, map_pow, v_pow, vp]
          ring
        have hv : v (A := A) (algebraMap A K (s * p ^ m) / algebraMap A K (t * p ^ n)) = 0 := by
          unfold v; rw [h, log_exp]
        have ha' : algebraMap A K (s * p ^ m) ≠ 0 := by simpa using ha0
        have hb' : algebraMap A K (t * p ^ n) ≠ 0 := by simpa using hb0
        rw [div_eq_mul_inv, v_mul _ _ ha' (inv_ne_zero hb'), v_inv, key, key] at hv
        have : m = n := by omega
        subst this
        refine ⟨s * t⁻¹, ?_⟩
        rw [eq_div_iff hb', ← map_mul]
        congr 1
        rw [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
      · intro n
        refine ⟨algebraMap A K p ^ n, zpow_ne_zero _ hpK, ?_⟩
        rw [map_zpow₀, eq_exp _ hpK, vp, ← exp_zsmul]
        simp
    · intro hinf hex
      classical
      have unit0 : ∀ x : K, x ≠ 0 → v (A := A) x = 0 → ∃ w : Aˣ, algebraMap A K w = x := by
        intro x hx h
        exact hex x hx (by rw [eq_exp _ hx, h])
      have closed : ∀ x : K, IsIntegral A x → ∃ a : A, algebraMap A K a = x := by
        intro x hx
        obtain ⟨F, hF, hFx⟩ := hx
        have hF' : (F.map (IsLocalRing.residue A)) ≠ 0 := (hF.map _).ne_zero
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
          (F.map (IsLocalRing.residue A)).roots.toFinset
        obtain ⟨m, rfl⟩ := IsLocalRing.residue_surjective c
        have hFm : IsUnit (F.eval m) := by
          rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
          intro h
          apply hc
          rw [Multiset.mem_toFinset, mem_roots hF', IsRoot, eval_map, eval₂_hom, h]
        by_cases hy : x - algebraMap A K m = 0
        · exact ⟨m, (sub_eq_zero.1 hy).symm⟩
        have i1 : IsIntegral A (x - algebraMap A K m) :=
          IsIntegral.sub ⟨F, hF, hFx⟩ isIntegral_algebraMap
        have i2 : IsIntegral A (x - algebraMap A K m)⁻¹ := by
          obtain ⟨G, hG⟩ := X_sub_C_dvd_sub_C_eval (a := m) (p := F)
          have h1 := congrArg (aeval x) hG
          simp only [map_sub, map_mul, aeval_X, aeval_C] at h1
          rw [show aeval x F = 0 from hFx, zero_sub] at h1
          obtain ⟨e, he⟩ := hFm.exists_left_inv
          have he' : algebraMap A K e * algebraMap A K (F.eval m) = 1 := by
            rw [← map_mul, he, map_one]
          have : (x - algebraMap A K m)⁻¹ = - (algebraMap A K e * aeval x G) := by
            apply inv_eq_of_mul_eq_one_right
            linear_combination (algebraMap A K e) * h1 + he'
          rw [this]
          refine (isIntegral_algebraMap.mul ?_).neg
          have hxi : IsIntegral A x := ⟨F, hF, hFx⟩
          exact IsIntegral.of_mem_of_fg _ hxi.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton A x)
        obtain ⟨w, hw⟩ := unit0 _ hy (int_unit _ hy i1 i2)
        exact ⟨w + m, by rw [map_add, hw, sub_add_cancel]⟩
      have val : ∀ a b : A, a ≠ 0 → b ≠ 0 →
          v (A := A) (algebraMap A K a) ≤ v (A := A) (algebraMap A K b) → a ∣ b := by
        intro a b ha hb h
        have ha' : algebraMap A K a ≠ 0 := by simpa using ha
        have hb' : algebraMap A K b ≠ 0 := by simpa using hb
        set z := algebraMap A K b / algebraMap A K a with hz
        have hz0 : z ≠ 0 := div_ne_zero hb' ha'
        have vz : 0 ≤ v (A := A) z := by
          rw [hz, div_eq_mul_inv, v_mul _ _ hb' (inv_ne_zero ha'), v_inv]; omega
        have zi : IsIntegral A z := by
          rcases (v_nonneg (K := K) a ha).lt_or_eq with hp | hp
          · obtain ⟨p, hp'⟩ := Int.eq_ofNat_of_zero_le hp.le
            obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le vz
            have hy : z ^ p / algebraMap A K a ^ r ≠ 0 :=
              div_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ ha')
            obtain ⟨w, hw⟩ := unit0 _ hy (by
              rw [div_eq_mul_inv, v_mul _ _ (pow_ne_zero _ hz0) (inv_ne_zero (pow_ne_zero _ ha')),
                v_inv, v_pow, v_pow, hp', hr]
              ring)
            refine IsIntegral.of_pow (n := p) (by omega) ?_
            have : z ^ p = algebraMap A K (w * a ^ r) := by
              rw [map_mul, map_pow, hw, div_mul_cancel₀ _ (pow_ne_zero _ ha')]
            rw [this]; exact isIntegral_algebraMap
          · obtain ⟨w, hw⟩ := unit0 _ ha' hp.symm
            have : z = algebraMap A K (b * (w⁻¹ : Aˣ)) := by
              rw [hz, ← hw, div_eq_iff (by rw [hw]; exact ha'), ← map_mul,
                Units.inv_mul_cancel_right]
            rw [this]; exact isIntegral_algebraMap
        obtain ⟨c, hc⟩ := closed z zi
        refine ⟨c, IsFractionRing.injective A K ?_⟩
        rw [map_mul, hc, hz, mul_div_cancel₀ _ ha']
      have : ValuationRing A := by
        rw [ValuationRing.iff_dvd_total]
        refine ⟨fun a b => ?_⟩
        by_cases ha : a = 0
        · right; rw [ha]; exact dvd_zero _
        by_cases hb : b = 0
        · left; rw [hb]; exact dvd_zero _
        rcases le_total (v (A := A) (algebraMap A K a)) (v (A := A) (algebraMap A K b)) with h | h
        · exact Or.inl (val a b ha hb h)
        · exact Or.inr (val b a hb ha h)
      exact ((IsDiscreteValuationRing.TFAE A hA).out 1 0).1 this
  · exact OMA_H_S.fourth OMA_H_S.A0
