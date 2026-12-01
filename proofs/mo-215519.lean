import OMAStatements.S_mo_215519
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.S_mo_215519

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private noncomputable def relPoly (m : M)
    (p : OtherPolynomials R m × OtherPolynomials R m) :
    Polynomial (OtherPolynomials R m) :=
  Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X

private noncomputable def evalPoly (m : M) :
    Polynomial (OtherPolynomials R m) →ₐ[R] SymmetricAlgebra R M :=
  { Polynomial.eval₂RingHom (evaluate R m).toRingHom (SymmetricAlgebra.ι R M m) with
    commutes' := fun r => by
      change Polynomial.eval₂ (evaluate R m).toRingHom (SymmetricAlgebra.ι R M m)
        (Polynomial.C (MvPolynomial.C r)) = algebraMap R (SymmetricAlgebra R M) r
      simp [evaluate] }

private lemma evalPoly_C (m : M) (b : OtherPolynomials R m) :
    evalPoly R m (Polynomial.C b) = evaluate R m b := by
  change Polynomial.eval₂ (evaluate R m).toRingHom (SymmetricAlgebra.ι R M m) (Polynomial.C b) = _
  simp

private lemma evalPoly_X (m : M) :
    evalPoly R m Polynomial.X = SymmetricAlgebra.ι R M m := by
  change Polynomial.eval₂ (evaluate R m).toRingHom (SymmetricAlgebra.ι R M m) Polynomial.X = _
  simp

private lemma evalPoly_relPoly (m : M) (p : OtherPolynomials R m × OtherPolynomials R m) :
    evalPoly R m (relPoly R m p) = evaluate R m p.1 + evaluate R m p.2 * SymmetricAlgebra.ι R M m := by
  simp [relPoly, evalPoly_C, evalPoly_X]

private lemma evalPoly_generator (m x : M) :
    evalPoly R m (relPoly R m (generator R m x)) = SymmetricAlgebra.ι R M x := by
  rw [evalPoly_relPoly]
  unfold generator
  split_ifs with h
  · subst h
    simp
  · simp [evaluate]

private lemma evalPoly_relation (m : M) (i : RelationIndex R M) :
    evalPoly R m (relPoly R m (relation R m i)) = 0 := by
  cases i with
  | inl xy =>
    rcases xy with ⟨x, y⟩
    have hsub : relPoly R m (relation R m (.inl (x, y))) =
        relPoly R m (generator R m (x + y)) - relPoly R m (generator R m x) -
          relPoly R m (generator R m y) := by
      simp [relation, relPoly]
      ring
    rw [hsub, map_sub, map_sub, evalPoly_generator, evalPoly_generator, evalPoly_generator,
      map_add]
    ring
  | inr rx =>
    rcases rx with ⟨r, x⟩
    have hsub : relPoly R m (relation R m (.inr (r, x))) =
        relPoly R m (generator R m (r • x)) -
          Polynomial.C (MvPolynomial.C r) * relPoly R m (generator R m x) := by
      simp [relation, relPoly]
      ring
    rw [hsub, map_sub, map_mul, evalPoly_generator, evalPoly_generator, evalPoly_C]
    simp [evaluate, Algebra.smul_def]

private lemma evalPoly_surjective (m : M) : Function.Surjective (evalPoly R m) := by
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r =>
    exact ⟨algebraMap R _ r, AlgHom.commutes _ r⟩
  | ι x =>
    exact ⟨relPoly R m (generator R m x), evalPoly_generator R m x⟩
  | mul a b ha hb =>
    rcases ha with ⟨p, rfl⟩
    rcases hb with ⟨q, rfl⟩
    exact ⟨p * q, map_mul _ p q⟩
  | add a b ha hb =>
    rcases ha with ⟨p, rfl⟩
    rcases hb with ⟨q, rfl⟩
    exact ⟨p + q, map_add _ p q⟩

theorem w_main :
    ∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
      (m : M) (a : SymmetricAlgebra R M),
      a * SymmetricAlgebra.ι R M m = 0 ↔
        ∃ (s : Finset (RelationIndex R M)) (b : RelationIndex R M → OtherPolynomials R m),
          (∑ i ∈ s, b i * (relation R m i).1) = 0 ∧
          a = evaluate R m (∑ i ∈ s, b i * (relation R m i).2) := by
  intro R _ M _ _ m a
  constructor
  · intro ha
    let I : Ideal (Polynomial (OtherPolynomials R m)) :=
      Ideal.span (Set.range fun i => relPoly R m (relation R m i))
    let mkQ : Polynomial (OtherPolynomials R m) →ₐ[R]
        Polynomial (OtherPolynomials R m) ⧸ I :=
      Ideal.Quotient.mkₐ R I
    let f : M →ₗ[R] Polynomial (OtherPolynomials R m) ⧸ I :=
      { toFun := fun x => mkQ (relPoly R m (generator R m x))
        map_add' := fun x y => by
          have hmem : relPoly R m (relation R m (.inl (x, y))) ∈ I :=
            Ideal.subset_span ⟨.inl (x, y), rfl⟩
          have h0 : mkQ (relPoly R m (relation R m (.inl (x, y)))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          have hsub : relPoly R m (relation R m (.inl (x, y))) =
              relPoly R m (generator R m (x + y)) - relPoly R m (generator R m x) -
                relPoly R m (generator R m y) := by
            simp [relation, relPoly]
            ring
          rw [hsub, map_sub, map_sub] at h0
          exact sub_eq_zero.mp (by linear_combination h0)
        map_smul' := fun r x => by
          have hmem : relPoly R m (relation R m (.inr (r, x))) ∈ I :=
            Ideal.subset_span ⟨.inr (r, x), rfl⟩
          have h0 : mkQ (relPoly R m (relation R m (.inr (r, x)))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          have hsub : relPoly R m (relation R m (.inr (r, x))) =
              relPoly R m (generator R m (r • x)) -
                algebraMap R (Polynomial (OtherPolynomials R m)) r *
                  relPoly R m (generator R m x) := by
            simp only [relation, relPoly, map_sub, map_mul, Prod.fst_sub, Prod.snd_sub]
            change Polynomial.C (generator R m (r • x)).1 -
                Polynomial.C (MvPolynomial.C r) * Polynomial.C (generator R m x).1 +
                (Polynomial.C (generator R m (r • x)).2 -
                  Polynomial.C (MvPolynomial.C r) * Polynomial.C (generator R m x).2) *
                  Polynomial.X =
                Polynomial.C (generator R m (r • x)).1 +
                  Polynomial.C (generator R m (r • x)).2 * Polynomial.X -
                Polynomial.C (MvPolynomial.C r) *
                  (Polynomial.C (generator R m x).1 +
                    Polynomial.C (generator R m x).2 * Polynomial.X)
            ring
          rw [hsub, map_sub, map_mul, AlgHom.commutes, ← Algebra.smul_def] at h0
          simp only [RingHom.id_apply]
          exact sub_eq_zero.mp h0 }
    let ψ : SymmetricAlgebra R M →ₐ[R] Polynomial (OtherPolynomials R m) ⧸ I :=
      (SymmetricAlgebra.lift (R := R) (M := M) (A := Polynomial (OtherPolynomials R m) ⧸ I)) f
    have hψ_eval : ∀ p : Polynomial (OtherPolynomials R m),
        ψ (evalPoly R m p) = mkQ p := by
      have hring : (ψ.comp (evalPoly R m)).toRingHom = mkQ.toRingHom := by
        apply Polynomial.ringHom_ext
        · intro b
          change ψ (evalPoly R m (Polynomial.C b)) = mkQ (Polynomial.C b)
          rw [evalPoly_C]
          have hmv : (ψ.comp (evaluate R m)) =
              mkQ.comp (Polynomial.CAlgHom (R := R) (A := OtherPolynomials R m)) := by
            apply MvPolynomial.algHom_ext
            rintro ⟨x, hx⟩
            simp only [AlgHom.comp_apply, evaluate, MvPolynomial.aeval_X]
            change ψ (SymmetricAlgebra.ι R M x) = mkQ (Polynomial.C (MvPolynomial.X ⟨x, hx⟩))
            rw [SymmetricAlgebra.lift_ι_apply]
            change mkQ (relPoly R m (generator R m x)) = _
            unfold generator
            rw [dif_neg hx]
            simp [relPoly]
          exact AlgHom.congr_fun hmv b
        · change ψ (evalPoly R m Polynomial.X) = mkQ Polynomial.X
          rw [evalPoly_X, SymmetricAlgebra.lift_ι_apply]
          change mkQ (relPoly R m (generator R m m)) = mkQ Polynomial.X
          unfold generator
          rw [dif_pos rfl]
          simp [relPoly]
      intro p
      exact RingHom.congr_fun hring p
    obtain ⟨p, rfl⟩ := evalPoly_surjective R m a
    have hpX : p * Polynomial.X ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkQ (p * Polynomial.X) = 0
      rw [← hψ_eval, map_mul, evalPoly_X, ha, map_zero]
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hpX
    obtain ⟨c, hc⟩ := hpX
    let s : Finset (RelationIndex R M) := c.support
    let b : RelationIndex R M → OtherPolynomials R m := fun i => (c i).coeff 0
    have hsum : p * Polynomial.X =
        ∑ i ∈ s, c i * relPoly R m (relation R m i) := by
      rw [← hc]
      simp [Finsupp.sum, s, smul_eq_mul]
    have h0 : (∑ i ∈ s, b i * (relation R m i).1) = 0 := by
      have hcoeff := congrArg (fun q : Polynomial (OtherPolynomials R m) => q.coeff 0) hsum
      simp only [Polynomial.coeff_mul_X_zero, Polynomial.finsetSum_coeff, relPoly,
        mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, add_zero] at hcoeff
      exact hcoeff.symm
    refine ⟨s, b, h0, ?_⟩
    have hsplit : ∀ i, c i = Polynomial.C (b i) + (c i).divX * Polynomial.X := by
      intro i
      have h := Polynomial.X_mul_divX_add (c i)
      dsimp [b]
      linear_combination h.symm
    have hmulX : p * Polynomial.X =
        (Polynomial.C (∑ i ∈ s, b i * (relation R m i).2) +
          ∑ i ∈ s, (c i).divX * relPoly R m (relation R m i)) * Polynomial.X := by
      rw [hsum]
      calc ∑ i ∈ s, c i * relPoly R m (relation R m i)
          = ∑ i ∈ s, (Polynomial.C (b i) + (c i).divX * Polynomial.X) *
              relPoly R m (relation R m i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                conv_lhs => rw [hsplit i]
        _ = (∑ i ∈ s, Polynomial.C (b i) * Polynomial.C (relation R m i).1) +
            ((∑ i ∈ s, Polynomial.C (b i) * Polynomial.C (relation R m i).2) +
              ∑ i ∈ s, (c i).divX * relPoly R m (relation R m i)) * Polynomial.X := by
                simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
                have h1 : ∀ i, Polynomial.C (b i) * relPoly R m (relation R m i) =
                    Polynomial.C (b i) * Polynomial.C (relation R m i).1 +
                      Polynomial.C (b i) * Polynomial.C (relation R m i).2 * Polynomial.X := by
                  intro i; simp [relPoly]; ring
                simp_rw [h1, Finset.sum_add_distrib]
                have h2 : ∀ i, (c i).divX * Polynomial.X * relPoly R m (relation R m i) =
                    (c i).divX * relPoly R m (relation R m i) * Polynomial.X := by
                  intro i; ring
                simp_rw [h2]
                ring
        _ = (Polynomial.C (∑ i ∈ s, b i * (relation R m i).2) +
              ∑ i ∈ s, (c i).divX * relPoly R m (relation R m i)) * Polynomial.X := by
                have hc1 : (∑ i ∈ s, Polynomial.C (b i) * Polynomial.C (relation R m i).1) = 0 := by
                  simp only [← map_mul, ← map_sum, h0, map_zero]
                have hc2 : (∑ i ∈ s, Polynomial.C (b i) * Polynomial.C (relation R m i).2) =
                    Polynomial.C (∑ i ∈ s, b i * (relation R m i).2) := by
                  simp only [← map_mul, ← map_sum]
                rw [hc1, hc2, zero_add]
    have hp : p = Polynomial.C (∑ i ∈ s, b i * (relation R m i).2) +
        ∑ i ∈ s, (c i).divX * relPoly R m (relation R m i) := by
      apply Polynomial.ext
      intro n
      have h := congrArg (fun q : Polynomial (OtherPolynomials R m) => q.coeff (n + 1)) hmulX
      simpa [Polynomial.coeff_mul_X] using h
    rw [hp, map_add, evalPoly_C, map_sum (evalPoly R m)]
    have hrest : (∑ i ∈ s, evalPoly R m ((c i).divX * relPoly R m (relation R m i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_mul, evalPoly_relation, mul_zero]
    rw [hrest, add_zero]
  · rintro ⟨s, b, h0, rfl⟩
    have hcalc : evaluate R m (∑ i ∈ s, b i * (relation R m i).2) * SymmetricAlgebra.ι R M m =
        evalPoly R m (∑ i ∈ s, Polynomial.C (b i) * relPoly R m (relation R m i)) := by
      rw [map_sum (evalPoly R m)]
      have hterm : ∀ i, evalPoly R m (Polynomial.C (b i) * relPoly R m (relation R m i)) =
          evaluate R m (b i * (relation R m i).1) +
            evaluate R m (b i * (relation R m i).2) * SymmetricAlgebra.ι R M m := by
        intro i
        rw [map_mul, evalPoly_C, evalPoly_relPoly, mul_add, ← map_mul, ← mul_assoc, ← map_mul]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul, ← map_sum, h0, map_zero, zero_add]
    rw [hcalc, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul, evalPoly_relation, mul_zero]

end OMA.S_mo_215519

theorem OMA.solution : type_of% @OMA.S_mo_215519.main := OMA.S_mo_215519.w_main
