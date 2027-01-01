import OMAStatements.S_mo_454208_c2
import Mathlib

namespace W14G
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_454208_c2

/-- If `t` becomes a `p`-th power in a smooth algebra over `k[t, t⁻¹]`, `char k = p`, the algebra is zero:
the derivation `t d/dt` lifts to it and kills `p`-th powers. -/
lemma no_root {k B : Type} [Field k] [CommRing B] (p : ℕ) [CharP k p]
    (ψ : LaurentPolynomial k →+* B) (hψ : ψ.Smooth) (g : B)
    (h : g ^ p = ψ (LaurentPolynomial.T 1)) : Subsingleton B := by
  have hpB : (p : B) = 0 := by
    have := map_natCast (ψ.comp LaurentPolynomial.C) p
    rw [CharP.cast_eq_zero, map_zero] at this
    exact this.symm
  let t : B := ψ (LaurentPolynomial.T 1)
  let t' : B := ψ (LaurentPolynomial.T (-1))
  have htt : t * t' = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  let u : (TrivSqZeroExt B B)ˣ :=
    ⟨TrivSqZeroExt.inl t + TrivSqZeroExt.inr t, TrivSqZeroExt.inl t' - TrivSqZeroExt.inr t', by
      ext
      · simp [htt]
      · simp [htt, mul_comm t' t], by
      ext
      · simp [htt, mul_comm t' t]
      · simp [htt, mul_comm t' t]⟩
  let φ : LaurentPolynomial k →+* TrivSqZeroExt B B :=
    LaurentPolynomial.eval₂ ((TrivSqZeroExt.inlHom B B).comp (ψ.comp LaurentPolynomial.C)) u
  have hφT : φ (LaurentPolynomial.T 1) = TrivSqZeroExt.inl t + TrivSqZeroExt.inr t := by
    simp [φ, u]
  have hφ : ((TrivSqZeroExt.fstHom B B B).toRingHom).comp φ = ψ := by
    have hC : ∀ a, φ (LaurentPolynomial.C a) = TrivSqZeroExt.inl (ψ (LaurentPolynomial.C a)) := by
      intro a; simp [φ]
    refine RingHom.ext fun q => ?_
    induction q using LaurentPolynomial.induction_on' with
    | add q r hq hr => rw [map_add, map_add, hq, hr]
    | C_mul_T n a =>
      have hT : ((TrivSqZeroExt.fstHom B B B).toRingHom.comp φ) (LaurentPolynomial.T n) =
          ψ (LaurentPolynomial.T n) := by
        have e : ∀ χ : LaurentPolynomial k →+* B, χ (LaurentPolynomial.T 1) = t →
            ∀ m : ℕ, χ (LaurentPolynomial.T (m : ℤ)) = t ^ m ∧ χ (LaurentPolynomial.T (-(m : ℤ))) = t' ^ m := by
          intro χ hχ m
          have e1 : χ (LaurentPolynomial.T (m : ℤ)) = t ^ m := by
            rw [← hχ, ← map_pow, LaurentPolynomial.T_pow, mul_one]
          refine ⟨e1, ?_⟩
          have e2 : t ^ m * χ (LaurentPolynomial.T (-(m : ℤ))) = 1 := by
            rw [← e1, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
          calc _ = (t ^ m * t' ^ m) * χ (LaurentPolynomial.T (-(m : ℤ))) := by
                rw [← mul_pow, htt, one_pow, one_mul]
            _ = t' ^ m * (t ^ m * χ (LaurentPolynomial.T (-(m : ℤ)))) := by ring
            _ = _ := by rw [e2, mul_one]
        have h1 : ((TrivSqZeroExt.fstHom B B B).toRingHom.comp φ) (LaurentPolynomial.T 1) = t := by
          rw [RingHom.comp_apply, hφT]; simp
        obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
        · rw [(e _ h1 m).1, (e ψ rfl m).1]
        · rw [(e _ h1 m).2, (e ψ rfl m).2]
      rw [map_mul, map_mul, hT, RingHom.comp_apply, hC]; simp
  let _ := ψ.toAlgebra
  let _ := φ.toAlgebra
  have hsm : Algebra.Smooth (LaurentPolynomial k) B := hψ
  let π : TrivSqZeroExt B B →ₐ[LaurentPolynomial k] B :=
    { (TrivSqZeroExt.fstHom B B B).toRingHom with
      commutes' := fun r => RingHom.congr_fun hφ r }
  have hπ : Function.Surjective π := fun b => ⟨TrivSqZeroExt.inl b, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (π : TrivSqZeroExt B B →+* B)) := by
    exact ⟨2, TrivSqZeroExt.kerIdeal_sq B B⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (LaurentPolynomial k) B) π hπ hnil
  have h1 : σ g ^ p = TrivSqZeroExt.inl t + TrivSqZeroExt.inr t := by
    rw [← map_pow, h, ← hφT]
    exact σ.commutes _
  have h2 := congrArg TrivSqZeroExt.snd h1
  rw [TrivSqZeroExt.snd_pow] at h2
  have h3 : t = 0 := by
    simpa [hpB, ← Nat.cast_smul_eq_nsmul B] using h2.symm
  rw [h3, zero_mul] at htt
  exact subsingleton_of_zero_eq_one htt

lemma part_one (p : ℕ) (hp : p.Prime) (K : Type) [Field K] [IsAlgClosed K] (x y : Gm (Spec (.of K))) :
    ∃ g, act p g y = x := by
  let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e (x * y⁻¹ : Gm _)) hp.pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hz
    exact ((x * y⁻¹).isUnit.map e).ne_zero hz.symm
  refine ⟨Units.map e.symm.toMonoidHom (Units.mk0 z hz0), ?_⟩
  have : (Units.map e.symm.toMonoidHom (Units.mk0 z hz0)) ^ p = x * y⁻¹ := by
    ext
    change (e.symm z) ^ p = _
    rw [← map_pow, hz, e.symm_apply_apply]
  rw [act, this, inv_mul_cancel_right]

lemma part_two (p : ℕ) (hp : p.Prime) (T : Scheme.{0}) (x y : Gm T) :
    ∃ (U : Scheme.{0}) (f : U ⟶ T), Flat f ∧ Surjective f ∧ ∃ g, act p g (pull f y) = pull f x := by
  rcases subsingleton_or_nontrivial Γ(T, ⊤) with hs | hs
  · refine ⟨T, 𝟙 T, inferInstance, inferInstance, 1, ?_⟩
    ext
    exact Subsingleton.elim _ _
  · let P : Polynomial Γ(T, ⊤) := Polynomial.X ^ p - Polynomial.C ((x * y⁻¹ : Gm T) : Γ(T, ⊤))
    have hP : P.Monic := Polynomial.monic_X_pow_sub_C _ hp.ne_zero
    have hdeg : P.natDegree = p := Polynomial.natDegree_X_pow_sub_C
    have hfree : Module.Free Γ(T, ⊤) (AdjoinRoot P) := hP.free_adjoinRoot
    have hne : Nonempty (Fin (AdjoinRoot.powerBasis' hP).dim) :=
      ⟨⟨0, by rw [AdjoinRoot.powerBasis'_dim, hdeg]; exact hp.pos⟩⟩
    have hnt : Nontrivial (AdjoinRoot P) := 
      (AdjoinRoot.powerBasis' hP).basis.repr.toEquiv.nontrivial
    have hff : Module.FaithfullyFlat Γ(T, ⊤) (AdjoinRoot P) := inferInstance
    let j : Γ(T, ⊤) ⟶ CommRingCat.of (AdjoinRoot P) := CommRingCat.ofHom (AdjoinRoot.of P)
    have hj := (flat_and_surjective_SpecMap_iff j).2
      (RingHom.faithfullyFlat_algebraMap_iff.2 hff)
    have := hj.1
    have := hj.2
    let f := pullback.fst T.toSpecΓ (Spec.map j)
    let q := pullback.snd T.toSpecΓ (Spec.map j)
    let r : Γ(pullback T.toSpecΓ (Spec.map j), ⊤) :=
      q.appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root P))
    have hr : r ^ p = f.appTop ((x * y⁻¹ : Gm T) : Γ(T, ⊤)) := by
      have h1 : (AdjoinRoot.root P) ^ p = AdjoinRoot.of P ((x * y⁻¹ : Gm T) : Γ(T, ⊤)) := by
        have := AdjoinRoot.eval₂_root P
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at this
        exact sub_eq_zero.1 this
      have h2 : (Scheme.ΓSpecIso Γ(T, ⊤)).inv ≫ (Spec.map j).appTop = j ≫ (Scheme.ΓSpecIso _).inv :=
        (Scheme.ΓSpecIso_inv_naturality j).symm
      have h3 : f.appTop = j ≫ (Scheme.ΓSpecIso _).inv ≫ q.appTop := by
        have h4 := congrArg (fun g => (Scheme.ΓSpecIso Γ(T, ⊤)).inv ≫ Scheme.Hom.appTop g)
          (pullback.condition (f := T.toSpecΓ) (g := Spec.map j))
        simp only [Scheme.Hom.comp_appTop] at h4
        rw [reassoc_of% h2] at h4
        rw [← h4]
        simp [f]
      rw [h3]
      change (q.appTop _) ^ p = q.appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.of P _))
      rw [← h1, ← map_pow, ← map_pow]
    have hu : IsUnit r := by
      rw [← isUnit_pow_iff hp.ne_zero, hr]
      exact (x * y⁻¹).isUnit.map f.appTop.hom
    refine ⟨_, f, inferInstance, inferInstance, hu.unit, ?_⟩
    have h5 : hu.unit ^ p = pull f (x * y⁻¹) := by
      ext; exact hr
    rw [act, h5, ← map_mul, inv_mul_cancel_right]

lemma part_three (p : ℕ) (k : Type) [Field k] [CharP k p] (U : Scheme.{0}) [Nonempty U]
    (f : U ⟶ Spec (.of (LaurentPolynomial k))) (hf : Smooth f) :
    ¬ ∃ g, act p g (pull f 1) = pull f (coord k) := by
  rintro ⟨g, hg⟩
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have h1 := f.smooth_appLE (isAffineOpen_top _) hV (by simp)
  let ψ := (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv ≫ f.appLE ⊤ V (by simp)
  have hψ : ψ.hom.Smooth := by
    have := (RingHom.Smooth.respectsIso).2 _
      (Scheme.ΓSpecIso (.of (LaurentPolynomial k))).symm.commRingCatIsoToRingEquiv h1
    exact this
  have hnt : Nontrivial Γ(U, V) := by
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    infer_instance
  rw [act, map_one, mul_one] at hg
  have h2 : (g : Γ(U, ⊤)) ^ p = f.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial k))).inv
    (LaurentPolynomial.T 1)) := congrArg Units.val hg
  have h3 : (U.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (g : Γ(U, ⊤))) ^ p =
      ψ.hom (LaurentPolynomial.T 1) := by
    rw [← map_pow, h2]
    rfl
  have := no_root p ψ.hom hψ _ h3
  exact not_subsingleton _ this

end W14G

open W14G in
theorem OMA.solution : type_of% @OMA.S_mo_454208_c2.main := by
  intro p hp
  exact ⟨fun K _ _ x y => part_one p hp K x y, part_two p hp,
    fun k _ _ U _ f hf => part_three p k U f hf⟩
