import OMAStatements.S_mo_350273_c2
import Mathlib

namespace P350273
open AlgebraicGeometry CategoryTheory Polynomial

lemma part1 (K : Type) [Field K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (x : X) (hf : LocallyOfFiniteType f)
    (hx : IsClosed {x}) :
    ∃ φ : K →+* X.residueField x, φ.Finite ∧ X.fromSpecResidueField x ≫ f = Spec.map (CommRingCat.ofHom φ) := by
  have : JacobsonSpace (Spec (CommRingCat.of K)) := inferInstance
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have := isClosed_singleton_iff_locallyOfFiniteType.mp hx
  have hfin : IsFinite (X.fromSpecResidueField x ≫ f) :=
    (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace (f := X.fromSpecResidueField x ≫ f)).mpr inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
  refine ⟨φ.hom, ?_, ?_⟩
  · rw [← hφ, IsFinite.SpecMap_iff] at hfin
    exact hfin
  · rw [← hφ]; rfl

lemma irr (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) : Irreducible (X ^ n - C (p : ℚ_[p])) := by
  have hmon : (X ^ n - C (p : ℤ_[p])).Monic := monic_X_pow_sub_C _ hn.ne'
  have hdeg : (X ^ n - C (p : ℤ_[p])).natDegree = n := natDegree_X_pow_sub_C
  have hpr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hP : (Ideal.span {(p : ℤ_[p])}).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).2 hpr
  have hE : (X ^ n - C (p : ℤ_[p])).IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
    refine hmon.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {i} hi => ?_) ?_
    · rw [hdeg] at hi
      rw [coeff_sub, coeff_X_pow, if_neg hi.ne, zero_sub, coeff_C]
      split_ifs
      · exact (Ideal.span {(p : ℤ_[p])}).neg_mem (Ideal.mem_span_singleton_self _)
      · simp
    · rw [coeff_sub, coeff_X_pow, if_neg hn.ne, zero_sub, coeff_C_zero, neg_mem_iff, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      intro h
      have := (pow_dvd_pow_iff (n := 2) (m := 1) hpr.ne_zero hpr.not_isUnit).1 (by simpa using h)
      omega
  have h1 := hE.irreducible hP hmon.isPrimitive (by rw [hdeg]; exact hn)
  have h2 := (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1 h1
  simpa using h2

lemma part2 (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] (φ : ℚ_[p] →+* L) : ¬ φ.Finite := by
  intro h
  let := φ.toAlgebra
  have : Module.Finite ℚ_[p] L := h
  set n := Module.finrank ℚ_[p] L
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] L (p : ℚ_[p])) (Nat.succ_pos n)
  have hmin := minpoly.eq_of_irreducible_of_monic (irr p (n + 1) (Nat.succ_pos n)) (x := a)
    (by simp [ha]) (monic_X_pow_sub_C _ (Nat.succ_ne_zero n))
  have h1 := minpoly.natDegree_le (A := ℚ_[p]) a
  rw [← hmin, natDegree_X_pow_sub_C] at h1
  omega

end P350273

open P350273 AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_350273_c2.main := by
  refine ⟨part1, part2, fun p _ X f x hx hcl => ?_⟩
  have key : ¬ LocallyOfFiniteType f := by
    intro hf
    obtain ⟨φ, hφ, -⟩ := part1 _ X f x hf hx
    exact part2 p _ φ hφ
  exact ⟨key, fun h => key inferInstance⟩
