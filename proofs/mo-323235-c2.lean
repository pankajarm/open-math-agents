import OMAStatements.S_mo_323235_c2
import Mathlib

namespace Y1_323235
open Polynomial

/-- `k[X][ω]` with `ω² = 1 - X²`. -/
abbrev Q (k : Type) [Field k] := QuadraticAlgebra k[X] (1 - X ^ 2) 0

lemma normQ {k : Type} [Field k] (z : Q k) :
    QuadraticAlgebra.norm z = z.re ^ 2 + (X ^ 2 - 1) * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma top {k : Type} [Field k] (p q : k[X]) (e : ℕ) (hp : p.natDegree ≤ e + 1) (hq : q.natDegree ≤ e) :
    (p ^ 2 + (X ^ 2 - 1) * q ^ 2).coeff (2 * (e + 1)) = p.coeff (e + 1) ^ 2 + q.coeff e ^ 2 := by
  have h1 : (p ^ 2).coeff (2 * (e + 1)) = p.coeff (e + 1) ^ 2 := by
    rw [Polynomial.coeff_pow_of_natDegree_le hp]
  have h2 : (q ^ 2).coeff (2 * e) = q.coeff e ^ 2 := by
    rw [Polynomial.coeff_pow_of_natDegree_le hq]
  have h3 : (q ^ 2).coeff (2 * (e + 1)) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := Polynomial.natDegree_pow_le (p := q) (n := 2)
    omega
  have h4 : (X ^ 2 * q ^ 2).coeff (2 * (e + 1)) = (q ^ 2).coeff (2 * e) := by
    rw [show 2 * (e + 1) = 2 * e + 2 by ring, Polynomial.coeff_X_pow_mul]
  rw [sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, h1, h4, h2, h3, sub_zero]

lemma bound {k : Type} [Field k] (p q : k[X]) (e : ℕ) (hp : p.natDegree ≤ e + 1) (hq : q.natDegree ≤ e) :
    (p ^ 2 + (X ^ 2 - 1) * q ^ 2).natDegree ≤ 2 * (e + 1) := by
  have h1 : (X ^ 2 - 1 : k[X]).natDegree ≤ 2 := by compute_degree
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · exact Polynomial.natDegree_pow_le.trans (by omega)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have := Polynomial.natDegree_pow_le (p := q) (n := 2)
    omega

/-- Anisotropy: the norm has even degree, and degree zero only for constants. -/
lemma deg {k : Type} [Field k] (hk : ¬ IsSquare (-1 : k)) (z : Q k) :
    (∃ c : k, z.re = C c ∧ z.im = 0) ∨
      ∃ e : ℕ, (QuadraticAlgebra.norm z).natDegree = 2 * (e + 1) := by
  by_cases h : z.im = 0 ∧ z.re.natDegree = 0
  · exact Or.inl ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h.2, h.1⟩
  right
  have key : ∃ e, z.re.natDegree ≤ e + 1 ∧ z.im.natDegree ≤ e ∧ (z.re.coeff (e + 1) ≠ 0 ∨ z.im.coeff e ≠ 0) := by
    by_cases h0 : z.im = 0
    · have h1 : z.re.natDegree ≠ 0 := fun h1 => h ⟨h0, h1⟩
      refine ⟨z.re.natDegree - 1, by omega, by simp [h0], Or.inl ?_⟩
      rw [show z.re.natDegree - 1 + 1 = z.re.natDegree by omega]
      intro h2
      have := Polynomial.leadingCoeff_eq_zero.mp h2
      simp [this] at h1
    · by_cases h1 : z.re.natDegree ≤ z.im.natDegree + 1
      · exact ⟨z.im.natDegree, h1, le_rfl, Or.inr fun h2 => h0 (Polynomial.leadingCoeff_eq_zero.mp h2)⟩
      · refine ⟨z.re.natDegree - 1, by omega, by omega, Or.inl ?_⟩
        rw [show z.re.natDegree - 1 + 1 = z.re.natDegree by omega]
        intro h2
        have := Polynomial.leadingCoeff_eq_zero.mp h2
        simp [this] at h1
  obtain ⟨e, h1, h2, h3⟩ := key
  refine ⟨e, ?_⟩
  rw [normQ]
  refine le_antisymm (bound _ _ e h1 h2) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [top _ _ e h1 h2]
  intro h4
  apply hk
  rcases eq_or_ne (z.im.coeff e) 0 with h5 | h5
  · rw [h5] at h4 h3
    have : z.re.coeff (e + 1) = 0 := by
      have : z.re.coeff (e + 1) ^ 2 = 0 := by linear_combination h4
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [this] at h3
  · refine ⟨z.re.coeff (e + 1) / z.im.coeff e, ?_⟩
    field_simp
    linear_combination -h4

lemma nonprin {k : Type} [Field k] (hk : ¬ IsSquare (-1 : k)) (f : Q k)
    (hf : Ideal.span {(⟨X, 0⟩ : Q k), ⟨-1, 1⟩} = Ideal.span {f}) : False := by
  have hx : f ∣ (⟨X, 0⟩ : Q k) := by
    rw [← Ideal.mem_span_singleton, ← hf]; exact Ideal.subset_span (by simp)
  have hy : f ∣ (⟨-1, 1⟩ : Q k) := by
    rw [← Ideal.mem_span_singleton, ← hf]; exact Ideal.subset_span (by simp)
  have hm : f ∈ Ideal.span {(⟨X, 0⟩ : Q k), ⟨-1, 1⟩} := by rw [hf]; exact Ideal.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hm
  obtain ⟨g, hg⟩ := hx
  obtain ⟨h, hh⟩ := hy
  have ng := congrArg QuadraticAlgebra.norm hg
  have nh := congrArg QuadraticAlgebra.norm hh
  rw [map_mul] at ng nh
  have e1 : QuadraticAlgebra.norm (⟨X, 0⟩ : Q k) = X ^ 2 := by rw [normQ]; simp
  have e2 : QuadraticAlgebra.norm (⟨-1, 1⟩ : Q k) = X ^ 2 := by rw [normQ]; simp
  rw [e1] at ng; rw [e2] at nh
  have hne : (X ^ 2 : k[X]) ≠ 0 := by simp
  have nf0 : QuadraticAlgebra.norm f ≠ 0 := by rintro h0; rw [h0, zero_mul] at ng; exact hne ng
  have ng0 : QuadraticAlgebra.norm g ≠ 0 := by rintro h0; rw [h0, mul_zero] at ng; exact hne ng
  have nh0 : QuadraticAlgebra.norm h ≠ 0 := by rintro h0; rw [h0, mul_zero] at nh; exact hne nh
  have dg := congrArg natDegree ng
  have dh := congrArg natDegree nh
  rw [natDegree_mul nf0 ng0, natDegree_X_pow] at dg
  rw [natDegree_mul nf0 nh0, natDegree_X_pow] at dh
  rcases deg hk f with ⟨c, hc1, hc2⟩ | ⟨e, he⟩
  · have r := congrArg QuadraticAlgebra.re hab
    have i := congrArg QuadraticAlgebra.im hab
    simp at r i
    have r0 := congrArg (eval 0) (r.trans hc1)
    have i0 := congrArg (eval 0) (i.trans hc2)
    simp at r0 i0
    have c0 : c = 0 := by linear_combination -r0 - i0
    apply nf0
    rw [normQ, hc1, hc2, c0]; simp
  · rcases deg hk g with ⟨c, hc1, hc2⟩ | ⟨e', he'⟩
    swap; · omega
    rcases deg hk h with ⟨d, hd1, hd2⟩ | ⟨e', he'⟩
    swap; · omega
    have i1 := congrArg QuadraticAlgebra.im hg
    have i2 := congrArg QuadraticAlgebra.im hh
    simp [hc1, hc2, hd1, hd2] at i1 i2
    have c0 : c ≠ 0 := by
      rintro rfl; apply ng0; rw [normQ, hc1, hc2]; simp
    rcases i1 with i1 | i1
    · simp [i1] at i2
    · exact c0 i1

open OMA.S_mo_323235_c2

lemma rel (k : Type) [Field k] : coord k 0 ^ 2 + coord k 1 ^ 2 = 1 := by
  have : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) k)}))
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_add, map_pow, map_pow, map_one] at this
  exact sub_eq_zero.mp this

/-- Maps out of the circle ring. -/
noncomputable def out {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] (a b : A) (h : a ^ 2 + b ^ 2 - 1 = 0) :
    CircleRing k →+* A :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval ![a, b] : MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom (by
    intro p hp
    have : Ideal.span {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) k)} ≤
        RingHom.ker (MvPolynomial.aeval ![a, b] : MvPolynomial (Fin 2) k →ₐ[k] A).toRingHom := by
      rw [Ideal.span_le]
      rintro _ rfl
      simp [RingHom.mem_ker, h]
    exact this hp)

lemma out_coord {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] (a b : A) (h : a ^ 2 + b ^ 2 - 1 = 0) :
    out (k := k) a b h (coord k 0) = a ∧ out (k := k) a b h (coord k 1) = b := by
  constructor <;> simp [out, coord]

lemma netop (k : Type) [Field k] : pointIdeal k ≠ ⊤ := by
  intro h
  have hh := out_coord (k := k) (A := k) 0 1 (by simp)
  have : pointIdeal k ≤ RingHom.ker (out (k := k) (A := k) 0 1 (by simp)) := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hh.1
    · show out _ _ _ _ = 0
      rw [map_sub, hh.2, map_one, sub_self]
  rw [h] at this
  have h1 := this (Submodule.mem_top (x := (1 : CircleRing k)))
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

lemma two_inv {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : algebraMap k (CircleRing k) (2⁻¹) * 2 = 1 := by
  have : (2 : CircleRing k) = algebraMap k _ 2 := (map_ofNat (algebraMap k (CircleRing k)) 2).symm
  rw [this, ← map_mul, inv_mul_cancel₀ h2, map_one]

lemma sq (k : Type) [Field k] (h2 : (2 : k) ≠ 0) : pointIdeal k ^ 2 = Ideal.span {coord k 1 - 1} := by
  have r := rel k
  have t := two_inv h2
  rw [pow_two (pointIdeal k), Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨-(coord k 1 + 1), by linear_combination r⟩
    · exact Ideal.mem_span_singleton.mpr ⟨coord k 0, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨coord k 0, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨coord k 1 - 1, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have e : coord k 1 - 1 = -algebraMap k (CircleRing k) (2⁻¹) *
        (coord k 0 * coord k 0 + (coord k 1 - 1) * (coord k 1 - 1)) := by
      linear_combination (-(coord k 1 - 1)) * t + algebraMap k (CircleRing k) (2⁻¹) * r
    refine (congrArg (· ∈ _) e).mpr ?_
    exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

lemma prin (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (i : k) (hi : -1 = i * i) : (pointIdeal k).IsPrincipal := by
  have r := rel k
  have t := two_inv h2
  have hI : algebraMap k (CircleRing k) i * algebraMap k (CircleRing k) i = -1 := by
    rw [← map_mul, ← hi]; simp
  set I := algebraMap k (CircleRing k) i
  set T := algebraMap k (CircleRing k) (2⁻¹)
  set x := coord k 0
  set y := coord k 1
  refine ⟨y + I * x - 1, ?_⟩
  show Ideal.span {x, y - 1} = Ideal.span {y + I * x - 1}
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · refine Ideal.mem_span_singleton.mpr ⟨-I * T * (1 + (y - I * x)), ?_⟩
      linear_combination (-x) * t + (2 * T * x - T * I * x ^ 2) * hI + I * T * r
    · refine Ideal.mem_span_singleton.mpr ⟨T * (1 - (y - I * x)), ?_⟩
      linear_combination (-(y - 1)) * t - T * x ^ 2 * hI + T * r
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_pair.mpr ⟨I, 1, by ring⟩

lemma conv (k : Type) [Field k] (h : (pointIdeal k).IsPrincipal) : IsSquare (-1 : k) := by
  by_contra hk
  obtain ⟨f, hf⟩ := h
  have hr : (⟨X, 0⟩ : Q k) ^ 2 + (⟨0, 1⟩ : Q k) ^ 2 - 1 = 0 := by
    have h1 : (1 : Q k) = ⟨1, 0⟩ := rfl
    rw [h1]
    ext <;> simp [pow_two]
  have hh := out_coord (k := k) (A := Q k) ⟨X, 0⟩ ⟨0, 1⟩ hr
  have hm := congrArg (Ideal.map (out (k := k) (A := Q k) ⟨X, 0⟩ ⟨0, 1⟩ hr)) hf
  change Ideal.map _ (Ideal.span _) = Ideal.map _ (Ideal.span _) at hm
  rw [Ideal.map_span, Ideal.map_span, Set.image_pair, Set.image_singleton, map_sub, hh.1, hh.2, map_one] at hm
  refine nonprin hk _ (Eq.trans ?_ hm)
  have h1 : (⟨-1, 1⟩ : Q k) = ⟨0, 1⟩ - 1 := by
    have h1 : (1 : Q k) = ⟨1, 0⟩ := rfl
    rw [h1]; ext <;> simp
  rw [h1]

end Y1_323235

theorem OMA.solution : type_of% @OMA.S_mo_323235_c2.main := by
  intro k _ h2
  exact ⟨Y1_323235.netop k, Y1_323235.sq k h2, Y1_323235.conv k, fun ⟨i, hi⟩ => Y1_323235.prin k h2 i hi⟩
