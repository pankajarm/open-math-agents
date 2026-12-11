import OMAStatements.S_mo_441340
import Mathlib

namespace OMA.W223b

open Polynomial OMA.S_mo_441340

variable {p : ℕ} [Fact p.Prime]

lemma q_natDeg (t u : ZMod p) : (quadratic t u).natDegree = 2 := by
  unfold quadratic; compute_degree!

lemma q_monic (t u : ZMod p) : (quadratic t u).Monic := by
  unfold quadratic; monicity!

lemma q_eval (t u x : ZMod p) : (quadratic t u).eval x = x ^ 2 - t * x + u := by
  simp [quadratic]

lemma q_factor (t u x : ZMod p) (hx : x ^ 2 - t * x + u = 0) :
    quadratic t u = (X - C x) * (X - C (t - x)) := by
  have hu : u = x * (t - x) := by linear_combination hx
  unfold quadratic
  rw [hu, C_mul, C_sub]
  ring

lemma mk_ne (t u x : ZMod p) (hx : x ^ 2 - t * x + u = 0) (a : ZMod p) :
    AdjoinRoot.mk (quadratic t u) (X - C a) ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero, q_factor t u x hx]
  intro h
  have := Polynomial.natDegree_le_of_dvd h (X_sub_C_ne_zero a)
  rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
    natDegree_X_sub_C, natDegree_X_sub_C] at this
  omega

lemma mk_mul_zero (t u x : ZMod p) (hx : x ^ 2 - t * x + u = 0) :
    AdjoinRoot.mk (quadratic t u) (X - C x) * AdjoinRoot.mk (quadratic t u) (X - C (t - x))
      = 0 := by
  rw [← map_mul, ← q_factor t u x hx]
  exact AdjoinRoot.mk_self

lemma domain_iff (t u : ZMod p) :
    IsDomain (AdjoinRoot (quadratic t u)) ↔ ¬ ∃ x : ZMod p, x ^ 2 - t * x + u = 0 := by
  constructor
  · intro hd ⟨x, hx⟩
    rcases mul_eq_zero.mp (mk_mul_zero t u x hx) with h | h
    · exact mk_ne t u x hx x h
    · exact mk_ne t u x hx (t - x) h
  · intro hno
    have hirr : Irreducible (quadratic t u) := by
      rw [(q_monic t u).irreducible_iff_roots_eq_zero_of_degree_le_three
        (by rw [q_natDeg]) (by rw [q_natDeg]; norm_num)]
      refine Multiset.eq_zero_of_forall_notMem (fun x hx => ?_)
      rw [mem_roots (q_monic t u).ne_zero, IsRoot, q_eval] at hx
      exact hno ⟨x, hx⟩
    have := Fact.mk hirr
    infer_instance

lemma other_root (t u x y : ZMod p) (hx : x ^ 2 - t * x + u = 0) (hy : y ^ 2 - t * y + u = 0)
    (hxy : x ≠ y) : t - x = y := by
  have h : (y - x) * (y + x - t) = 0 := by linear_combination hy - hx
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h).symm hxy
  · linear_combination -h

lemma split_of (t u x y : ZMod p) (hx : x ^ 2 - t * x + u = 0)
    (hy : y ^ 2 - t * y + u = 0) (hxy : x ≠ y) :
    Nonempty (AdjoinRoot (quadratic t u) ≃+* (ZMod p × ZMod p)) := by
  have hz := other_root t u x y hx hy hxy
  have hcop : IsCoprime (Ideal.span ({X - C x} : Set (ZMod p)[X]))
      (Ideal.span ({X - C y} : Set (ZMod p)[X])) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    refine ⟨C (y - x)⁻¹, -C (y - x)⁻¹, ?_⟩
    have : C (y - x)⁻¹ * C (y - x) = (1 : (ZMod p)[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hne, C_1]
    rw [C_sub] at this
    linear_combination this
  have heq : Ideal.span ({quadratic t u} : Set (ZMod p)[X]) =
      Ideal.span ({X - C x} : Set (ZMod p)[X]) * Ideal.span ({X - C y} : Set (ZMod p)[X]) := by
    rw [Ideal.span_singleton_mul_span_singleton, q_factor t u x hx, hz]
  exact ⟨(Ideal.quotEquivOfEq heq).trans ((Ideal.quotientMulEquivQuotientProd _ _ hcop).trans
    (RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv x).toRingEquiv
      (quotientSpanXSubCAlgEquiv y).toRingEquiv))⟩

lemma split_iff (t u : ZMod p) :
    Nonempty (AdjoinRoot (quadratic t u) ≃+* (ZMod p × ZMod p)) ↔
      ∃ x y : ZMod p, x ≠ y ∧ x ^ 2 - t * x + u = 0 ∧ y ^ 2 - t * y + u = 0 := by
  constructor
  · rintro ⟨e⟩
    have hroot : ∃ x : ZMod p, x ^ 2 - t * x + u = 0 := by
      by_contra hno
      have := (domain_iff t u).mpr hno
      have h1 : e.symm (1, 0) * e.symm (0, 1) = 0 := by
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, map_zero]
        simp
      rcases mul_eq_zero.mp h1 with h | h
      · have := congrArg e h
        rw [e.apply_symm_apply, map_zero] at this
        simp at this
      · have := congrArg e h
        rw [e.apply_symm_apply, map_zero] at this
        simp at this
    obtain ⟨x, hx⟩ := hroot
    by_cases hxy : t - x = x
    · exfalso
      have ha := mk_ne t u x hx x
      have h2 := mk_mul_zero t u x hx
      rw [hxy] at h2
      have hnil : IsNilpotent (e (AdjoinRoot.mk (quadratic t u) (X - C x))) :=
        ⟨2, by rw [← map_pow, pow_two, h2, map_zero]⟩
      have := hnil.eq_zero
      rw [map_eq_zero_iff e e.injective] at this
      exact ha this
    · refine ⟨x, t - x, fun h => hxy h.symm, hx, ?_⟩
      linear_combination hx
  · rintro ⟨x, y, hxy, hx, hy⟩
    exact split_of t u x y hx hy hxy

lemma nonreduced_iff (t u : ZMod p) :
    ¬ IsReduced (AdjoinRoot (quadratic t u)) ↔
      ∃ x : ZMod p, x ^ 2 - t * x + u = 0 ∧ t - x = x := by
  constructor
  · intro hnr
    by_contra hc
    apply hnr
    by_cases hroot : ∃ x : ZMod p, x ^ 2 - t * x + u = 0
    · obtain ⟨x, hx⟩ := hroot
      have hne : x ≠ t - x := fun h => hc ⟨x, hx, h.symm⟩
      obtain ⟨e⟩ := split_of t u x (t - x) hx (by linear_combination hx) hne
      exact isReduced_of_injective e e.injective
    · have := (domain_iff t u).mpr hroot
      infer_instance
  · rintro ⟨x, hx, hxx⟩ hred
    have h2 := mk_mul_zero t u x hx
    rw [hxx] at h2
    have hnil : IsNilpotent (AdjoinRoot.mk (quadratic t u) (X - C x)) :=
      ⟨2, by rw [pow_two, h2]⟩
    exact mk_ne t u x hx x hnil.eq_zero

lemma two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have hp' := (Fact.out : p.Prime)
  have := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp this
  exact hp this

lemma disc_zero_iff (t u : ZMod p) :
    t ^ 2 - 4 * u = 0 ↔ ∃ x : ZMod p, x ^ 2 - t * x + u = 0 ∧ t - x = x := by
  constructor
  · intro h
    by_cases hp : p = 2
    · subst hp
      revert t u
      decide +revert
    · have h2 := two_ne hp
      refine ⟨t / 2, ?_, ?_⟩
      · field_simp
        linear_combination (-1 : ZMod p) * h
      · field_simp
        ring
  · rintro ⟨x, hx, h2⟩
    linear_combination (-4 : ZMod p) * hx + (t - 2 * x) * h2

lemma root_iff_sq (hp : p ≠ 2) (t u : ZMod p) :
    (∃ x : ZMod p, x ^ 2 - t * x + u = 0) ↔ IsSquare (t ^ 2 - 4 * u) := by
  have h2 := two_ne hp
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨2 * x - t, by linear_combination (-4 : ZMod p) * hx⟩
  · rintro ⟨s, hs⟩
    refine ⟨(t + s) / 2, ?_⟩
    field_simp
    linear_combination (-1 : ZMod p) * hs

lemma two_roots_iff (hp : p ≠ 2) (t u : ZMod p) :
    (∃ x y : ZMod p, x ≠ y ∧ x ^ 2 - t * x + u = 0 ∧ y ^ 2 - t * y + u = 0) ↔
      (IsSquare (t ^ 2 - 4 * u) ∧ t ^ 2 - 4 * u ≠ 0) := by
  have h2 := two_ne hp
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    refine ⟨(root_iff_sq hp t u).mp ⟨x, hx⟩, fun h0 => ?_⟩
    obtain ⟨z, hz, hzz⟩ := (disc_zero_iff t u).mp h0
    have hzx : t - x = y := other_root t u x y hx hy hxy
    -- the double root z equals both roots
    have e1 : (x - z) ^ 2 = 0 := by linear_combination hx - hz + (x - z) * hzz
    have e2 : (y - z) ^ 2 = 0 := by linear_combination hy - hz + (y - z) * hzz
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2
    exact hxy (by linear_combination ‹x - z = 0› - ‹y - z = 0›)
  · rintro ⟨⟨s, hs⟩, h0⟩
    have hs0 : s ≠ 0 := by rintro rfl; apply h0; rw [hs]; ring
    refine ⟨(t + s) / 2, (t - s) / 2, ?_, ?_, ?_⟩
    · intro h
      apply hs0
      field_simp at h
      have : 2 * s = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h2
      · exact h'
    · field_simp
      linear_combination (-1 : ZMod p) * hs
    · field_simp
      linear_combination (-1 : ZMod p) * hs

lemma quot_equiv (t u : ℤ) :
    Nonempty ((AdjoinRoot (quadratic t u) ⧸
        Ideal.span ({(p : AdjoinRoot (quadratic t u))} : Set (AdjoinRoot (quadratic t u)))) ≃+*
      AdjoinRoot (quadratic (t : ZMod p) (u : ZMod p))) := by
  set f := quadratic t u
  let I : Ideal ℤ := Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ)
  have h1 : Ideal.span ({(p : AdjoinRoot f)} : Set (AdjoinRoot f)) = I.map (AdjoinRoot.of f) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let E : ℤ ⧸ I ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  have h3 : Ideal.span ({quadratic (t : ZMod p) (u : ZMod p)} : Set (ZMod p)[X]) =
      (Ideal.span ({f.map (Ideal.Quotient.mk I)} : Set (ℤ ⧸ I)[X])).map
        ((Polynomial.mapEquiv E : (ℤ ⧸ I)[X] ≃+* (ZMod p)[X]) : (ℤ ⧸ I)[X] →+* (ZMod p)[X]) := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    simp only [RingEquiv.coe_toRingHom, Polynomial.mapEquiv_apply, Polynomial.map_map]
    have : (E : ℤ ⧸ I →+* ZMod p).comp (Ideal.Quotient.mk I) = Int.castRingHom (ZMod p) :=
      RingHom.ext_int _ _
    rw [this]
    simp [f, quadratic]
  exact ⟨(Ideal.quotEquivOfEq h1).trans ((AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f).trans
    (Ideal.quotientEquiv _ _ (Polynomial.mapEquiv E) h3))⟩

end OMA.W223b

open Polynomial OMA.S_mo_441340 OMA.W223b in
theorem OMA.solution : type_of% @OMA.S_mo_441340.main := by
  intro p _ t u _ D O A root
  have hD : ((D : ℤ) : ZMod p) = (t : ZMod p) ^ 2 - 4 * (u : ZMod p) := by
    simp only [D]; push_cast; ring
  refine ⟨quot_equiv t u, ?_, domain_iff _ _, split_iff _ _, ?_⟩
  · rw [nonreduced_iff, ← disc_zero_iff, ← hD, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · rw [domain_iff, legendreSym.eq_neg_one_iff, hD, root_iff_sq hp]
    · rw [split_iff, two_roots_iff hp, ← hD]
      by_cases h0 : ((D : ℤ) : ZMod p) = 0
      · have : legendreSym p D = 0 := (legendreSym.eq_zero_iff p D).mpr h0
        rw [this]
        simp [h0]
      · rw [legendreSym.eq_one_iff p h0]
        simp [h0]
    · intro f d hfd hf
      have hf0 : ((f : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hf
      rw [hfd, legendreSym.mul, legendreSym.sq_one' p hf0, one_mul]
