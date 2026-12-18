import OMAStatements.S_mo_181734
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_mo_181734.Proof

open OMA.S_mo_181734

-- =========================================================================
-- Part 1: Every finitely generated module over a PID has a finite locally free resolution
-- =========================================================================

private lemma part1 (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasFiniteLocallyFreeResolution R M := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  let K : Submodule R (Fin m → R) := LinearMap.ker f
  have : Module.Free R K := Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun R (Fin m)) K).2
  have : Module.Projective R K := Module.Projective.of_free
  have : IsNoetherianRing R := inferInstance
  have : Module.Finite R K := inferInstance
  let P : ℕ → Type := fun i =>
    match i with
    | 0 => Fin m → R
    | 1 => K
    | _ + 2 => PUnit
  letI instAdd : ∀ i, AddCommGroup (P i) := fun i =>
    match i with
    | 0 => inferInstanceAs (AddCommGroup (Fin m → R))
    | 1 => inferInstanceAs (AddCommGroup K)
    | _ + 2 => inferInstanceAs (AddCommGroup PUnit)
  letI instMod : ∀ i, Module R (P i) := fun i =>
    match i with
    | 0 => inferInstanceAs (Module R (Fin m → R))
    | 1 => inferInstanceAs (Module R K)
    | _ + 2 => inferInstanceAs (Module R PUnit)
  letI instProj : ∀ i, Module.Projective R (P i) := fun i =>
    match i with
    | 0 => inferInstanceAs (Module.Projective R (Fin m → R))
    | 1 => inferInstanceAs (Module.Projective R K)
    | _ + 2 => Module.Projective.of_free
  letI instFin : ∀ i, Module.Finite R (P i) := fun i =>
    match i with
    | 0 => inferInstanceAs (Module.Finite R (Fin m → R))
    | 1 => inferInstanceAs (Module.Finite R K)
    | _ + 2 => inferInstanceAs (Module.Finite R PUnit)
  let aug : P 0 →ₗ[R] M := f
  let d : ∀ i, P (i + 1) →ₗ[R] P i := fun i =>
    match i with
    | 0 => K.subtype
    | _ + 1 => 0
  refine ⟨1, P, instAdd, instMod, instProj, instFin, aug, d, hf, ?_, ?_, ?_⟩
  · -- range (d 0) = ker aug
    exact Submodule.range_subtype K
  · -- range (d (i + 1)) = ker (d i)
    intro i
    cases i with
    | zero =>
      change LinearMap.range (0 : PUnit →ₗ[R] K) = LinearMap.ker K.subtype
      rw [LinearMap.range_zero, Submodule.ker_subtype]
    | succ i =>
      change LinearMap.range (0 : PUnit →ₗ[R] PUnit) = LinearMap.ker (0 : PUnit →ₗ[R] P (i + 1))
      ext x
      simp [Subsingleton.elim x 0]
  · intro i hi
    match i, hi with
    | _ + 2, _ => exact inferInstanceAs (Subsingleton PUnit)

-- =========================================================================
-- Part 2: NodalCurveRing k = k[x, y] / (x * y)
-- =========================================================================

private noncomputable abbrev nodalIdeal (k : Type) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
    Set (MvPolynomial (Fin 2) k))

private noncomputable def evalAxis0 (k : Type) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)

private noncomputable def evalAxis1 (k : Type) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 1 then Polynomial.X else 0)

private noncomputable def nodalEmbed0 (k : Type) [Field k] :
    NodalCurveRing k →+* Polynomial k :=
  Ideal.Quotient.lift (nodalIdeal k) (evalAxis0 k) (by
    intro p hp
    rw [nodalIdeal, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp [evalAxis0])

private noncomputable def nodalEmbed1 (k : Type) [Field k] :
    NodalCurveRing k →+* Polynomial k :=
  Ideal.Quotient.lift (nodalIdeal k) (evalAxis1 k) (by
    intro p hp
    rw [nodalIdeal, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp [evalAxis1])

private noncomputable def nodalEmbed (k : Type) [Field k] :
    NodalCurveRing k →+* Polynomial k × Polynomial k :=
  RingHom.prod (nodalEmbed0 k) (nodalEmbed1 k)

private lemma evalAxis0_eval_zero (k : Type) [Field k] (p : MvPolynomial (Fin 2) k) :
    (evalAxis0 k p).eval 0 = MvPolynomial.eval (fun _ => 0) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalAxis0]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [evalAxis0, map_mul]

private lemma evalAxis1_eval_zero (k : Type) [Field k] (p : MvPolynomial (Fin 2) k) :
    (evalAxis1 k p).eval 0 = MvPolynomial.eval (fun _ => 0) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalAxis1]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [evalAxis1, map_mul]

private lemma nodalEmbed_eval_zero_eq (k : Type) [Field k] (r : NodalCurveRing k) :
    (nodalEmbed0 k r).eval 0 = (nodalEmbed1 k r).eval 0 := by
  induction r using Quotient.inductionOn' with
  | h p =>
    change (evalAxis0 k p).eval 0 = (evalAxis1 k p).eval 0
    rw [evalAxis0_eval_zero, evalAxis1_eval_zero]

private lemma evalAxis0_coeff (k : Type) [Field k] (p : MvPolynomial (Fin 2) k) (d : ℕ) :
    (evalAxis0 k p).coeff d = MvPolynomial.coeff (Finsupp.single 0 d) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    simp only [evalAxis0, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
    by_cases h1 : s 1 = 0
    · have hsupp : s.support ⊆ {0} := by
        intro i hi
        fin_cases i
        · simp
        · exact absurd h1 (Finsupp.mem_support_iff.mp hi)
      have hprod : (∏ i ∈ s.support, (if i = (0 : Fin 2) then (Polynomial.X : Polynomial k) else 0) ^ s i) =
          Polynomial.X ^ s 0 := by
        by_cases h0 : (0 : Fin 2) ∈ s.support
        · have hs : s.support = {0} := Finset.Subset.antisymm hsupp (Finset.singleton_subset_iff.mpr h0)
          rw [hs]; simp
        · have hs : s.support = ∅ := by
            ext i; simp only [Finset.notMem_empty, iff_false]
            intro hi; exact h0 (Finset.mem_singleton.mp (hsupp hi) ▸ hi)
          have hs0 : s 0 = 0 := Finsupp.notMem_support_iff.mp h0
          rw [hs, hs0]; simp
      rw [hprod, Polynomial.coeff_C_mul_X_pow]
      have hs_eq : s = Finsupp.single 0 (s 0) := by
        ext i; fin_cases i <;> simp [h1]
      rw [MvPolynomial.coeff_monomial, hs_eq]
      by_cases hd : d = s 0
      · subst hd; simp
      · have hne : Finsupp.single (0 : Fin 2) (s 0) ≠ Finsupp.single (0 : Fin 2) d := by
          intro heq; apply hd; have := DFunLike.congr_fun heq 0; simpa using this.symm
        simp [hd, hne]
    · have h1mem : (1 : Fin 2) ∈ s.support := Finsupp.mem_support_iff.mpr h1
      have hprod : (∏ i ∈ s.support, (if i = (0 : Fin 2) then (Polynomial.X : Polynomial k) else 0) ^ s i) = 0 := by
        rw [← Finset.mul_prod_erase _ _ h1mem]
        simp [zero_pow h1]
      rw [hprod, mul_zero, Polynomial.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : s ≠ Finsupp.single (0 : Fin 2) d := by
        intro heq; apply h1; rw [heq]; simp
      simp [hne]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

private lemma evalAxis1_coeff (k : Type) [Field k] (p : MvPolynomial (Fin 2) k) (d : ℕ) :
    (evalAxis1 k p).coeff d = MvPolynomial.coeff (Finsupp.single 1 d) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    simp only [evalAxis1, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
    by_cases h0 : s 0 = 0
    · have hsupp : s.support ⊆ {1} := by
        intro i hi
        fin_cases i
        · exact absurd h0 (Finsupp.mem_support_iff.mp hi)
        · simp
      have hprod : (∏ i ∈ s.support, (if i = (1 : Fin 2) then (Polynomial.X : Polynomial k) else 0) ^ s i) =
          Polynomial.X ^ s 1 := by
        by_cases h1 : (1 : Fin 2) ∈ s.support
        · have hs : s.support = {1} := Finset.Subset.antisymm hsupp (Finset.singleton_subset_iff.mpr h1)
          rw [hs]; simp
        · have hs : s.support = ∅ := by
            ext i; simp only [Finset.notMem_empty, iff_false]
            intro hi; exact h1 (Finset.mem_singleton.mp (hsupp hi) ▸ hi)
          have hs1 : s 1 = 0 := Finsupp.notMem_support_iff.mp h1
          rw [hs, hs1]; simp
      rw [hprod, Polynomial.coeff_C_mul_X_pow]
      have hs_eq : s = Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp [h0]
      rw [MvPolynomial.coeff_monomial, hs_eq]
      by_cases hd : d = s 1
      · subst hd; simp
      · have hne : Finsupp.single (1 : Fin 2) (s 1) ≠ Finsupp.single (1 : Fin 2) d := by
          intro heq; apply hd; have := DFunLike.congr_fun heq 1; simpa using this.symm
        simp [hd, hne]
    · have h0mem : (0 : Fin 2) ∈ s.support := Finsupp.mem_support_iff.mpr h0
      have hprod : (∏ i ∈ s.support, (if i = (1 : Fin 2) then (Polynomial.X : Polynomial k) else 0) ^ s i) = 0 := by
        rw [← Finset.mul_prod_erase _ _ h0mem]
        simp [zero_pow h0]
      rw [hprod, mul_zero, Polynomial.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : s ≠ Finsupp.single (1 : Fin 2) d := by
        intro heq; apply h0; rw [heq]; simp
      simp [hne]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

private lemma mem_nodalIdeal_of_eval_zero (k : Type) [Field k] (p : MvPolynomial (Fin 2) k)
    (h0 : evalAxis0 k p = 0) (h1 : evalAxis1 k p = 0) :
    p ∈ nodalIdeal k := by
  have hcoeff : ∀ s : Fin 2 →₀ ℕ, s 0 = 0 ∨ s 1 = 0 → MvPolynomial.coeff s p = 0 := by
    intro s hs
    rcases hs with hs0 | hs1
    · have hseq : s = Finsupp.single 1 (s 1) := by ext i; fin_cases i <;> simp [hs0]
      rw [hseq, ← evalAxis1_coeff, h1, Polynomial.coeff_zero]
    · have hseq : s = Finsupp.single 0 (s 0) := by ext i; fin_cases i <;> simp [hs1]
      rw [hseq, ← evalAxis0_coeff, h0, Polynomial.coeff_zero]
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hne : MvPolynomial.coeff s p ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hs0 : 0 < s 0 := Nat.pos_of_ne_zero fun h => hne (hcoeff s (Or.inl h))
  have hs1 : 0 < s 1 := Nat.pos_of_ne_zero fun h => hne (hcoeff s (Or.inr h))
  rw [nodalIdeal, Ideal.mem_span_singleton]
  let s' : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0 - 1) + Finsupp.single 1 (s 1 - 1)
  refine ⟨MvPolynomial.monomial s' (MvPolynomial.coeff s p), ?_⟩
  have hXY : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [hXY, MvPolynomial.monomial_mul, one_mul]
  have hs_eq : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) + s' = s := by
    ext i; fin_cases i <;> simp [s'] <;> omega
  rw [hs_eq]

private lemma nodalEmbed_injective (k : Type) [Field k] : Function.Injective (nodalEmbed k) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  induction r using Quotient.inductionOn' with
  | h p =>
    have h0 : evalAxis0 k p = 0 := congrArg Prod.fst hr
    have h1 : evalAxis1 k p = 0 := congrArg Prod.snd hr
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_nodalIdeal_of_eval_zero k p h0 h1)

private noncomputable def xBar (k : Type) [Field k] : NodalCurveRing k :=
  Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))

private noncomputable def yBar (k : Type) [Field k] : NodalCurveRing k :=
  Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))

private lemma xBar_mul_yBar (k : Type) [Field k] : xBar k * yBar k = 0 := by
  apply nodalEmbed_injective k
  ext <;> simp [nodalEmbed, nodalEmbed0, nodalEmbed1, xBar, yBar, evalAxis0, evalAxis1]

private lemma yBar_mul_xBar (k : Type) [Field k] : yBar k * xBar k = 0 := by
  rw [mul_comm, xBar_mul_yBar]

private lemma ann_xBar (k : Type) [Field k] (r : NodalCurveRing k) (hr : xBar k * r = 0) :
    ∃ u : NodalCurveRing k, r = yBar k * u := by
  have h0 : (nodalEmbed0 k (xBar k * r)) = 0 := by rw [hr, map_zero]
  rw [map_mul] at h0
  have hx0 : nodalEmbed0 k (xBar k) = Polynomial.X := by
    simp [nodalEmbed0, xBar, evalAxis0]
  rw [hx0] at h0
  have hr0 : nodalEmbed0 k r = 0 := (mul_eq_zero.mp h0).resolve_left Polynomial.X_ne_zero
  have hr1_zero : (nodalEmbed1 k r).eval 0 = 0 := by
    rw [← nodalEmbed_eval_zero_eq, hr0, Polynomial.eval_zero]
  have hdvd : Polynomial.X ∣ nodalEmbed1 k r := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (show (nodalEmbed1 k r).IsRoot 0 from hr1_zero)
  rcases hdvd with ⟨q, hq⟩
  -- Lift q(Y) to u ∈ NodalCurveRing k!
  let u : NodalCurveRing k :=
    Ideal.Quotient.mk _ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) q)
  refine ⟨u, nodalEmbed_injective k ?_⟩
  have hu1_gen : ∀ q0 : Polynomial k,
      evalAxis1 k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) q0) = q0 := by
    intro q0
    induction q0 using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => simp [Polynomial.eval₂_add, map_add, h1, h2]
    | monomial n a => simp [Polynomial.eval₂_monomial, evalAxis1, Polynomial.C_mul_X_pow_eq_monomial]
  have hu1 : nodalEmbed1 k u = q := hu1_gen q
  have hy0 : nodalEmbed0 k (yBar k) = 0 := by simp [nodalEmbed0, yBar, evalAxis0]
  have hy1 : nodalEmbed1 k (yBar k) = Polynomial.X := by simp [nodalEmbed1, yBar, evalAxis1]
  ext
  · simp [nodalEmbed, hr0, hy0]
  · simp [nodalEmbed, hq, hy1, hu1]

private lemma ann_yBar (k : Type) [Field k] (r : NodalCurveRing k) (hr : yBar k * r = 0) :
    ∃ u : NodalCurveRing k, r = xBar k * u := by
  have h1 : (nodalEmbed1 k (yBar k * r)) = 0 := by rw [hr, map_zero]
  rw [map_mul] at h1
  have hy1 : nodalEmbed1 k (yBar k) = Polynomial.X := by
    simp [nodalEmbed1, yBar, evalAxis1]
  rw [hy1] at h1
  have hr1 : nodalEmbed1 k r = 0 := (mul_eq_zero.mp h1).resolve_left Polynomial.X_ne_zero
  have hr0_zero : (nodalEmbed0 k r).eval 0 = 0 := by
    rw [nodalEmbed_eval_zero_eq, hr1, Polynomial.eval_zero]
  have hdvd : Polynomial.X ∣ nodalEmbed0 k r := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (show (nodalEmbed0 k r).IsRoot 0 from hr0_zero)
  rcases hdvd with ⟨q, hq⟩
  let u : NodalCurveRing k :=
    Ideal.Quotient.mk _ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) q)
  refine ⟨u, nodalEmbed_injective k ?_⟩
  have hu0_gen : ∀ q0 : Polynomial k,
      evalAxis0 k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) q0) = q0 := by
    intro q0
    induction q0 using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => simp [Polynomial.eval₂_add, map_add, h1, h2]
    | monomial n a => simp [Polynomial.eval₂_monomial, evalAxis0, Polynomial.C_mul_X_pow_eq_monomial]
  have hu0 : nodalEmbed0 k u = q := hu0_gen q
  have hx0 : nodalEmbed0 k (xBar k) = Polynomial.X := by simp [nodalEmbed0, xBar, evalAxis0]
  have hx1 : nodalEmbed1 k (xBar k) = 0 := by simp [nodalEmbed1, xBar, evalAxis1]
  ext
  · simp [nodalEmbed, hq, hx0, hu0]
  · simp [nodalEmbed, hr1, hx1]

-- For any projective module P over NodalCurveRing k:
-- xBar • p = 0 → ∃ q, p = yBar • q, and yBar • p = 0 → ∃ q, p = xBar • q
private lemma proj_ann_xBar (k : Type) [Field k]
    {P : Type} [AddCommGroup P] [Module (NodalCurveRing k) P]
    [Module.Projective (NodalCurveRing k) P]
    (p : P) (hp : xBar k • p = 0) : ∃ q : P, p = yBar k • q := by
  let R := NodalCurveRing k
  let l : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
  have hl : Function.Surjective l := fun x => ⟨Finsupp.single x 1, by simp [l]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property l LinearMap.id hl
  have hsp : ∀ i : P, xBar k * s p i = 0 := by
    intro i
    have h1 : xBar k • s p = 0 := by rw [← map_smul, hp, map_zero]
    exact congrFun (congrArg DFunLike.coe h1) i
  have hex : ∀ i : P, ∃ u : R, s p i = yBar k * u ∧ (s p i = 0 → u = 0) := by
    intro i
    by_cases hi : s p i = 0
    · exact ⟨0, by simp [hi], fun _ => rfl⟩
    · rcases ann_xBar k (s p i) (hsp i) with ⟨u, hu⟩
      exact ⟨u, hu, fun h => absurd h hi⟩
  choose u hu hu0 using hex
  let qF : P →₀ R :=
    { support := (s p).support
      toFun := u
      mem_support_toFun := fun i => by
        constructor
        · intro hi hu_zero
          exact (Finsupp.mem_support_iff.mp hi) (by rw [hu i, hu_zero, mul_zero])
        · intro hu_ne
          exact Finsupp.mem_support_iff.mpr fun h0 => hu_ne (hu0 i h0) }
  have hsq : s p = yBar k • qF := by
    ext i; exact hu i
  refine ⟨l qF, ?_⟩
  have h1 : l (s p) = p := LinearMap.congr_fun hs p
  rw [← h1, hsq, map_smul]

private lemma proj_ann_yBar (k : Type) [Field k]
    {P : Type} [AddCommGroup P] [Module (NodalCurveRing k) P]
    [Module.Projective (NodalCurveRing k) P]
    (p : P) (hp : yBar k • p = 0) : ∃ q : P, p = xBar k • q := by
  let R := NodalCurveRing k
  let l : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
  have hl : Function.Surjective l := fun x => ⟨Finsupp.single x 1, by simp [l]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property l LinearMap.id hl
  have hsp : ∀ i : P, yBar k * s p i = 0 := by
    intro i
    have h1 : yBar k • s p = 0 := by rw [← map_smul, hp, map_zero]
    exact congrFun (congrArg DFunLike.coe h1) i
  have hex : ∀ i : P, ∃ u : R, s p i = xBar k * u ∧ (s p i = 0 → u = 0) := by
    intro i
    by_cases hi : s p i = 0
    · exact ⟨0, by simp [hi], fun _ => rfl⟩
    · rcases ann_yBar k (s p i) (hsp i) with ⟨u, hu⟩
      exact ⟨u, hu, fun h => absurd h hi⟩
  choose u hu hu0 using hex
  let qF : P →₀ R :=
    { support := (s p).support
      toFun := u
      mem_support_toFun := fun i => by
        constructor
        · intro hi hu_zero
          exact (Finsupp.mem_support_iff.mp hi) (by rw [hu i, hu_zero, mul_zero])
        · intro hu_ne
          exact Finsupp.mem_support_iff.mpr fun h0 => hu_ne (hu0 i h0) }
  have hsq : s p = xBar k • qF := by
    ext i; exact hu i
  refine ⟨l qF, ?_⟩
  have h1 : l (s p) = p := LinearMap.congr_fun hs p
  rw [← h1, hsq, map_smul]

-- Syzygy propagation: HasNonTrivX M → HasNonTrivY K and HasNonTrivY M → HasNonTrivX K
private def HasNonTrivX (k : Type) [Field k] (M : Type) [AddCommGroup M]
    [Module (NodalCurveRing k) M] : Prop :=
  ∃ m : M, xBar k • m = 0 ∧ ∀ z : M, m ≠ yBar k • z

private def HasNonTrivY (k : Type) [Field k] (M : Type) [AddCommGroup M]
    [Module (NodalCurveRing k) M] : Prop :=
  ∃ m : M, yBar k • m = 0 ∧ ∀ z : M, m ≠ xBar k • z

private lemma syzygy_X_to_Y (k : Type) [Field k]
    {P M : Type} [AddCommGroup P] [Module (NodalCurveRing k) P]
    [Module.Projective (NodalCurveRing k) P]
    [AddCommGroup M] [Module (NodalCurveRing k) M]
    (π : P →ₗ[NodalCurveRing k] M) (hπ : Function.Surjective π)
    (hM : HasNonTrivX k M) :
    HasNonTrivY k (LinearMap.ker π) := by
  rcases hM with ⟨m, hxm, hny⟩
  rcases hπ m with ⟨p, rfl⟩
  have hxp_ker : xBar k • p ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_smul, hxm]
  let z0 : LinearMap.ker π := ⟨xBar k • p, hxp_ker⟩
  refine ⟨z0, ?_, ?_⟩
  · apply Subtype.ext
    change yBar k • (xBar k • p) = 0
    rw [smul_smul, yBar_mul_xBar]
    exact zero_smul (NodalCurveRing k) p
  · intro w hw
    have hw' : xBar k • p = xBar k • w.val := congrArg Subtype.val hw
    have hdiff : xBar k • (p - w.val) = 0 := by rw [smul_sub, hw', sub_self]
    rcases proj_ann_xBar k (p - w.val) hdiff with ⟨q, hq⟩
    have hπq : π p = yBar k • π q := by
      have h1 := congrArg π hq
      rw [map_sub, LinearMap.mem_ker.mp w.property, sub_zero, map_smul] at h1
      exact h1
    exact hny (π q) hπq

private lemma syzygy_Y_to_X (k : Type) [Field k]
    {P M : Type} [AddCommGroup P] [Module (NodalCurveRing k) P]
    [Module.Projective (NodalCurveRing k) P]
    [AddCommGroup M] [Module (NodalCurveRing k) M]
    (π : P →ₗ[NodalCurveRing k] M) (hπ : Function.Surjective π)
    (hM : HasNonTrivY k M) :
    HasNonTrivX k (LinearMap.ker π) := by
  rcases hM with ⟨m, hym, hnx⟩
  rcases hπ m with ⟨p, rfl⟩
  have hyp_ker : yBar k • p ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_smul, hym]
  let z0 : LinearMap.ker π := ⟨yBar k • p, hyp_ker⟩
  refine ⟨z0, ?_, ?_⟩
  · apply Subtype.ext
    change xBar k • (yBar k • p) = 0
    rw [smul_smul, xBar_mul_yBar]
    exact zero_smul (NodalCurveRing k) p
  · intro w hw
    have hw' : yBar k • p = yBar k • w.val := congrArg Subtype.val hw
    have hdiff : yBar k • (p - w.val) = 0 := by rw [smul_sub, hw', sub_self]
    rcases proj_ann_yBar k (p - w.val) hdiff with ⟨q, hq⟩
    have hπq : π p = xBar k • π q := by
      have h1 := congrArg π hq
      rw [map_sub, LinearMap.mem_ker.mp w.property, sub_zero, map_smul] at h1
      exact h1
    exact hnx (π q) hπq

private lemma not_hasFiniteProjectiveResolution_nodal (k : Type) [Field k] :
    ¬ HasFiniteProjectiveResolution (NodalCurveRing k)
        (NodalCurveRing k ⧸ nodalMaximalIdeal k) := by
  let R := NodalCurveRing k
  let M := R ⧸ nodalMaximalIdeal k
  have h1_ne_0 : (Ideal.Quotient.mk (nodalMaximalIdeal k) (1 : R) : M) ≠ 0 := by
    intro h0
    have hmem : (1 : R) ∈ nodalMaximalIdeal k := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    -- Apply evaluation at (0, 0) via nodalEmbed0 (eval 0)
    have hzero : ∀ r ∈ nodalMaximalIdeal k, (nodalEmbed0 k r).eval 0 = 0 := by
      intro r hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · intro a ha
        rcases ha with rfl | rfl
        · simp [nodalEmbed0, evalAxis0]
        · simp [nodalEmbed0, evalAxis0]
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have h10 := hzero 1 hmem
    simp at h10
  have hM_X : HasNonTrivX k M := by
    refine ⟨Ideal.Quotient.mk (nodalMaximalIdeal k) (1 : R), ?_, ?_⟩
    · change Ideal.Quotient.mk (nodalMaximalIdeal k) (xBar k * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inl rfl)
    · intro z hz
      have hyz : yBar k • z = 0 := by
        induction z using Quotient.inductionOn' with
        | h r =>
          change Ideal.Quotient.mk (nodalMaximalIdeal k) (yBar k * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right r _ (Ideal.subset_span (Or.inr rfl))
      exact h1_ne_0 (hz.trans hyz)
  rintro ⟨n, P, instAdd, instMod, instProj, aug, d, haug_surj, hex0, hexi, hvan⟩
  letI := instAdd
  letI := instMod
  letI := instProj
  -- By induction on i, ker (d i) has HasNonTrivX (if i is odd) or HasNonTrivY (if i is even)!
  -- First, ker aug has HasNonTrivY:
  have hker_aug : HasNonTrivY k (LinearMap.ker aug) := syzygy_X_to_Y k aug haug_surj hM_X
  have hker_step : ∀ i : ℕ,
      (Even i → HasNonTrivX k (LinearMap.ker (d i))) ∧
      (Odd i → HasNonTrivY k (LinearMap.ker (d i))) := by
    intro i
    induction i with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      let π0 : P 1 →ₗ[R] LinearMap.ker aug :=
        (d 0).codRestrict (LinearMap.ker aug) (fun x => by rw [← hex0]; exact LinearMap.mem_range_self _ x)
      have hπ0_surj : Function.Surjective π0 := by
        rintro ⟨y, hy⟩
        rw [← hex0] at hy
        rcases hy with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      have hY := syzygy_Y_to_X k π0 hπ0_surj hker_aug
      rcases hY with ⟨⟨p, hp⟩, hxp, hny⟩
      refine ⟨⟨p, ?_⟩, ?_, ?_⟩
      · rw [LinearMap.mem_ker] at hp ⊢
        exact congrArg Subtype.val hp
      · apply Subtype.ext
        exact congrArg (Subtype.val : LinearMap.ker π0 → P 1) hxp
      · intro ⟨q, hq⟩ hEq
        have hq' : q ∈ LinearMap.ker π0 := by
          rw [LinearMap.mem_ker] at hq ⊢; exact Subtype.ext hq
        exact hny ⟨q, hq'⟩ (Subtype.ext (congrArg (Subtype.val : LinearMap.ker (d 0) → P 1) hEq))
    | succ i ih =>
      let πi : P (i + 2) →ₗ[R] LinearMap.ker (d i) :=
        (d (i + 1)).codRestrict (LinearMap.ker (d i))
          (fun x => by rw [← hexi i]; exact LinearMap.mem_range_self _ x)
      have hπi_surj : Function.Surjective πi := by
        rintro ⟨y, hy⟩
        rw [← hexi i] at hy
        rcases hy with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      refine ⟨fun hev => ?_, fun hodd => ?_⟩
      · have hodd_i : Odd i := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        have hX := syzygy_Y_to_X k πi hπi_surj (ih.2 hodd_i)
        rcases hX with ⟨⟨p, hp⟩, hxp, hny⟩
        refine ⟨⟨p, ?_⟩, ?_, ?_⟩
        · rw [LinearMap.mem_ker] at hp ⊢; exact congrArg Subtype.val hp
        · apply Subtype.ext
          exact congrArg (Subtype.val : LinearMap.ker πi → P (i + 2)) hxp
        · intro ⟨q, hq⟩ hEq
          have hq' : q ∈ LinearMap.ker πi := by
            rw [LinearMap.mem_ker] at hq ⊢; exact Subtype.ext hq
          exact hny ⟨q, hq'⟩ (Subtype.ext (congrArg (Subtype.val : LinearMap.ker (d (i + 1)) → P (i + 2)) hEq))
      · have hev_i : Even i := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have hY := syzygy_X_to_Y k πi hπi_surj (ih.1 hev_i)
        rcases hY with ⟨⟨p, hp⟩, hyp, hnx⟩
        refine ⟨⟨p, ?_⟩, ?_, ?_⟩
        · rw [LinearMap.mem_ker] at hp ⊢; exact congrArg Subtype.val hp
        · apply Subtype.ext
          exact congrArg (Subtype.val : LinearMap.ker πi → P (i + 2)) hyp
        · intro ⟨q, hq⟩ hEq
          have hq' : q ∈ LinearMap.ker πi := by
            rw [LinearMap.mem_ker] at hq ⊢; exact Subtype.ext hq
          exact hnx ⟨q, hq'⟩ (Subtype.ext (congrArg (Subtype.val : LinearMap.ker (d (i + 1)) → P (i + 2)) hEq))
  -- Now at i = n, P (n + 1) is subsingleton, so ker (d n) is subsingleton!
  haveI : Subsingleton (P (n + 1)) := hvan (n + 1) (Nat.lt_succ_self n)
  rcases Nat.even_or_odd n with hev | hodd
  · rcases (hker_step n).1 hev with ⟨m, _, hny⟩
    exact hny 0 (by rw [smul_zero]; exact Subsingleton.elim m 0)
  · rcases (hker_step n).2 hodd with ⟨m, _, hnx⟩
    exact hnx 0 (by rw [smul_zero]; exact Subsingleton.elim m 0)

private lemma part2 (k : Type) [Field k] :
    IsReduced (NodalCurveRing k) ∧
    (∃ p q : Ideal (NodalCurveRing k), p.IsPrime ∧ q.IsPrime ∧ p ≠ q ∧ p ⊓ q = ⊥) ∧
    (∀ e : NodalCurveRing k, e * e = e → e = 0 ∨ e = 1) ∧
    Module.Finite (NodalCurveRing k) (NodalCurveRing k ⧸ nodalMaximalIdeal k) ∧
    ¬ HasFiniteProjectiveResolution (NodalCurveRing k)
        (NodalCurveRing k ⧸ nodalMaximalIdeal k) := by
  refine ⟨?_, ?_, ?_, ?_, not_hasFiniteProjectiveResolution_nodal k⟩
  · -- IsReduced
    refine ⟨fun r ⟨m, hm⟩ => ?_⟩
    apply nodalEmbed_injective k
    have hpow : (nodalEmbed k r) ^ m = 0 := by rw [← map_pow, hm, map_zero]
    rw [map_zero]
    exact Prod.ext (IsReduced.eq_zero _ ⟨m, congrArg Prod.fst hpow⟩)
      (IsReduced.eq_zero _ ⟨m, congrArg Prod.snd hpow⟩)
  · -- Two distinct primes with p ⊓ q = ⊥
    refine ⟨RingHom.ker (nodalEmbed0 k), RingHom.ker (nodalEmbed1 k),
      RingHom.ker_isPrime (nodalEmbed0 k), RingHom.ker_isPrime (nodalEmbed1 k), ?_, ?_⟩
    · intro heq
      have hx1 : xBar k ∈ RingHom.ker (nodalEmbed1 k) := by
        simp [RingHom.mem_ker, nodalEmbed1, xBar, evalAxis1]
      rw [← heq] at hx1
      have hx0 : nodalEmbed0 k (xBar k) = Polynomial.X := by
        simp [nodalEmbed0, xBar, evalAxis0]
      rw [RingHom.mem_ker, hx0] at hx1
      exact Polynomial.X_ne_zero hx1
    · rw [eq_bot_iff]
      intro r ⟨hr0, hr1⟩
      rw [Ideal.mem_bot]
      apply nodalEmbed_injective k
      exact Prod.ext hr0 hr1
  · -- Connected: only idempotents are 0 and 1
    intro e he
    have h0 : nodalEmbed0 k e * nodalEmbed0 k e = nodalEmbed0 k e := by rw [← map_mul, he]
    have h1 : nodalEmbed1 k e * nodalEmbed1 k e = nodalEmbed1 k e := by rw [← map_mul, he]
    have h0' : nodalEmbed0 k e = 0 ∨ nodalEmbed0 k e = 1 := by
      have : nodalEmbed0 k e * (nodalEmbed0 k e - 1) = 0 := by
        rw [mul_sub, mul_one, h0, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have h1' : nodalEmbed1 k e = 0 ∨ nodalEmbed1 k e = 1 := by
      have : nodalEmbed1 k e * (nodalEmbed1 k e - 1) = 0 := by
        rw [mul_sub, mul_one, h1, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hev := nodalEmbed_eval_zero_eq k e
    rcases h0' with h0z | h0o <;> rcases h1' with h1z | h1o
    · left; apply nodalEmbed_injective k; ext <;> simp [nodalEmbed, h0z, h1z]
    · exfalso; rw [h0z, h1o, Polynomial.eval_zero, Polynomial.eval_one] at hev; exact zero_ne_one hev
    · exfalso; rw [h0o, h1z, Polynomial.eval_zero, Polynomial.eval_one] at hev; exact one_ne_zero hev
    · right; apply nodalEmbed_injective k; ext <;> simp [nodalEmbed, h0o, h1o]
  · -- Module.Finite
    exact Module.Finite.of_surjective
      (Submodule.mkQ (nodalMaximalIdeal k)) (Submodule.mkQ_surjective _)

end OMA.S_mo_181734.Proof

theorem OMA.solution : type_of% @OMA.S_mo_181734.main :=
  ⟨OMA.S_mo_181734.Proof.part1, OMA.S_mo_181734.Proof.part2⟩
