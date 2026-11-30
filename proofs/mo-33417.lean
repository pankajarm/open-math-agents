import OMAStatements.S_mo_33417
import Mathlib

namespace OMA.S_mo_33417.Proof

private abbrev R2 : Type := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev Z2 : R2 := MvPolynomial.X 0
private noncomputable abbrev Y2 : R2 := MvPolynomial.X 1
private noncomputable abbrev g2 : R2 := Z2 * Y2 ^ 2

private noncomputable abbrev WhitneyRing : Type := QuadraticAlgebra R2 g2 0

private noncomputable def xW : WhitneyRing := ⟨0, 1⟩
private noncomputable def yW : WhitneyRing := ⟨Y2, 0⟩
private noncomputable def zW : WhitneyRing := ⟨Z2, 0⟩

private lemma xW_sq : xW ^ 2 = zW * yW ^ 2 := by
  rw [sq, sq]
  apply QuadraticAlgebra.ext <;> simp [xW, yW, zW, g2, sq]

private instance : Algebra.IsIntegral R2 WhitneyRing :=
  Algebra.IsIntegral.of_finite R2 WhitneyRing

private instance : Algebra.FiniteType R2 WhitneyRing := by
  refine ⟨⟨{xW}, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  have ha : a = algebraMap R2 WhitneyRing a.re + algebraMap R2 WhitneyRing a.im * xW := by
    apply QuadraticAlgebra.ext <;> simp [xW, QuadraticAlgebra.algebraMap_eq]
  rw [ha]
  exact add_mem (Subalgebra.algebraMap_mem _ _)
    (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin (by simp)))

private instance : Algebra.FiniteType ℂ WhitneyRing :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ R2)
    (inferInstance : Algebra.FiniteType R2 WhitneyRing)

private instance : IsNoetherianRing WhitneyRing :=
  Algebra.FiniteType.isNoetherianRing ℂ WhitneyRing

private lemma finSucc_Z2 :
    (MvPolynomial.finSuccEquiv ℂ 1) Z2 = Polynomial.X :=
  MvPolynomial.finSuccEquiv_X_zero

private lemma finSucc_Y2 :
    (MvPolynomial.finSuccEquiv ℂ 1) Y2 = Polynomial.C (MvPolynomial.X 0) := by
  have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  rw [Y2, h1]
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma finSucc_C (c : ℂ) :
    (MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
  (MvPolynomial.finSuccEquiv ℂ 1).commutes c

private lemma norm_ne_zero_of_ne_zero {a b : R2} (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - g2 * b ^ 2 ≠ 0 := by
  intro heq
  have hsq : a ^ 2 = g2 * b ^ 2 := sub_eq_zero.mp heq
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow two_ne_zero, mul_zero] at hsq
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero hsq
    exact h.elim (fun h1 => h1 ha0) (fun h2 => h2 hb0)
  have hg : g2 ≠ 0 := by
    unfold g2 Z2 Y2
    exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (pow_ne_zero 2 (MvPolynomial.X_ne_zero 1))
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero hg (pow_ne_zero 2 hb) hsq.symm
  let e : R2 ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1
  have heq' : (e a) ^ 2 = Polynomial.X * (Polynomial.C (MvPolynomial.X 0) * e b) ^ 2 := by
    have h1 : e (a ^ 2) = e (g2 * b ^ 2) := congrArg e hsq
    simp only [map_pow, map_mul, g2, e, finSucc_Z2, finSucc_Y2] at h1
    rw [h1]
    ring
  have hea : e a ≠ 0 := fun h0 => ha (e.injective (by simpa using h0))
  have heb : e b ≠ 0 := fun h0 => hb (e.injective (by simpa using h0))
  have hcyb : Polynomial.C (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) * e b ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)) heb
  have hdegL : ((e a) ^ 2).natDegree = 2 * (e a).natDegree := by
    rw [Polynomial.natDegree_pow]
  have hdegR : (Polynomial.X * (Polynomial.C (MvPolynomial.X 0) * e b) ^ 2).natDegree =
      1 + 2 * (Polynomial.C (MvPolynomial.X 0) * e b).natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hcyb),
      Polynomial.natDegree_X, Polynomial.natDegree_pow]
  have hdeg := congrArg Polynomial.natDegree heq'
  rw [hdegL, hdegR] at hdeg
  omega

private instance : NoZeroDivisors WhitneyRing where
  eq_zero_or_eq_zero_of_mul_eq_zero {u v} huv := by
    by_contra h
    push Not at h
    rcases h with ⟨hu, hv⟩
    have hu' : u.re ≠ 0 ∨ u.im ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hu (QuadraticAlgebra.ext h0.1 h0.2)
    have hv' : v.re ≠ 0 ∨ v.im ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (QuadraticAlgebra.ext h0.1 h0.2)
    have hnu : u.re ^ 2 - g2 * u.im ^ 2 ≠ 0 := norm_ne_zero_of_ne_zero hu'
    have hnv : v.re ^ 2 - g2 * v.im ^ 2 ≠ 0 := norm_ne_zero_of_ne_zero hv'
    have hprod : (u * v).re ^ 2 - g2 * (u * v).im ^ 2 =
        (u.re ^ 2 - g2 * u.im ^ 2) * (v.re ^ 2 - g2 * v.im ^ 2) := by
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
      ring
    rw [huv] at hprod
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero] at hprod
    exact mul_ne_zero hnu hnv hprod.symm

private instance : IsDomain WhitneyRing := NoZeroDivisors.to_isDomain _

private noncomputable def evalY0R2 : R2 →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]

private lemma evalY0R2_Z2 : evalY0R2 Z2 = Polynomial.X := by
  simp [evalY0R2, Z2]

private lemma evalY0R2_Y2 : evalY0R2 Y2 = 0 := by
  simp [evalY0R2, Y2]

private lemma evalY0R2_g2 : evalY0R2 g2 = 0 := by
  simp [g2, evalY0R2_Y2]

private noncomputable def piW : WhitneyRing →+* Polynomial ℂ where
  toFun a := evalY0R2 a.re
  map_one' := by simp [QuadraticAlgebra.re_one, evalY0R2]
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, map_add, map_mul, g2, map_pow, evalY0R2_Y2,
      zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
  map_zero' := by simp [evalY0R2]
  map_add' a b := by
    simp only [QuadraticAlgebra.re_add, map_add]

private lemma ringKrullDim_R2 : ringKrullDim R2 = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  norm_num

private lemma ringKrullDim_whitney : ringKrullDim WhitneyRing = (2 : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [← ringKrullDim_R2, ringKrullDim, ringKrullDim]
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R2 WhitneyRing)) ?_
    intro P Q hPQ
    exact Ideal.IsIntegral.comap_lt_comap hPQ
  · let P0 : PrimeSpectrum WhitneyRing := ⟨⊥, Ideal.isPrime_bot⟩
    let P1 : PrimeSpectrum WhitneyRing := ⟨RingHom.ker piW, RingHom.ker_isPrime piW⟩
    let ev0 : WhitneyRing →+* ℂ := (Polynomial.evalRingHom (0 : ℂ)).comp piW
    let P2 : PrimeSpectrum WhitneyRing := ⟨RingHom.ker ev0, RingHom.ker_isPrime ev0⟩
    have h01 : P0 < P1 := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      have hy1 : yW ∈ P1.asIdeal := by
        show piW yW = 0
        exact evalY0R2_Y2
      have hy0 : yW ∈ P0.asIdeal := heq ▸ hy1
      have : yW = 0 := Ideal.mem_bot.mp hy0
      exact MvPolynomial.X_ne_zero (R := ℂ) (1 : Fin 2) (congrArg QuadraticAlgebra.re this)
    have h12 : P1 < P2 := by
      refine lt_of_le_of_ne ?_ ?_
      · intro a ha
        show Polynomial.eval 0 (piW a) = 0
        rw [RingHom.mem_ker.mp ha, Polynomial.eval_zero]
      · intro heq
        have hz2 : zW ∈ P2.asIdeal := by
          show Polynomial.eval 0 (piW zW) = 0
          change Polynomial.eval 0 (evalY0R2 Z2) = 0
          rw [evalY0R2_Z2, Polynomial.eval_X]
        have hz1 : zW ∈ P1.asIdeal := heq ▸ hz2
        have hX0 : (Polynomial.X : Polynomial ℂ) = 0 := by
          change evalY0R2 Z2 = 0 at hz1
          rwa [evalY0R2_Z2] at hz1
        exact Polynomial.X_ne_zero hX0
    let s : LTSeries (PrimeSpectrum WhitneyRing) :=
      { length := 2
        toFun := ![P0, P1, P2]
        step := fun i => by
          fin_cases i
          · exact h01
          · exact h12 }
    exact le_iSup (fun t : LTSeries (PrimeSpectrum WhitneyRing) => (t.length : WithBot ℕ∞)) s

private lemma r2_reg_pair (z0 y0 : ℂ) {u v : R2}
    (h : (Y2 - MvPolynomial.C y0) * u = (Z2 - MvPolynomial.C z0) * v) :
    (Z2 - MvPolynomial.C z0) ∣ u := by
  let e : R2 ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1
  have he := congrArg e h
  simp only [map_mul, map_sub, e, finSucc_Z2, finSucc_Y2, finSucc_C] at he
  have hev := congrArg (Polynomial.eval (MvPolynomial.C z0)) he
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul] at hev
  have hne : (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C y0 : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ => y0 + 1)) h0
    simp at this
  have hroot : Polynomial.IsRoot (e u) (MvPolynomial.C z0) :=
    (mul_eq_zero.mp hev).resolve_left hne
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨q, hq⟩
  refine ⟨e.symm q, ?_⟩
  apply e.injective
  simp only [map_mul, map_sub, AlgEquiv.apply_symm_apply, e, finSucc_Z2, finSucc_C]
  exact hq

private lemma whitney_reg_pair (z0 y0 : ℂ) (a b : WhitneyRing)
    (h : algebraMap R2 WhitneyRing (Y2 - MvPolynomial.C y0) * a =
      algebraMap R2 WhitneyRing (Z2 - MvPolynomial.C z0) * b) :
    algebraMap R2 WhitneyRing (Z2 - MvPolynomial.C z0) ∣ a := by
  have hre : (Y2 - MvPolynomial.C y0) * a.re = (Z2 - MvPolynomial.C z0) * b.re := by
    have := congrArg QuadraticAlgebra.re h
    simpa [QuadraticAlgebra.algebraMap_eq] using this
  have him : (Y2 - MvPolynomial.C y0) * a.im = (Z2 - MvPolynomial.C z0) * b.im := by
    have := congrArg QuadraticAlgebra.im h
    simpa [QuadraticAlgebra.algebraMap_eq] using this
  rcases r2_reg_pair z0 y0 hre with ⟨c1, hc1⟩
  rcases r2_reg_pair z0 y0 him with ⟨c2, hc2⟩
  refine ⟨⟨c1, c2⟩, ?_⟩
  ext
  · simp [QuadraticAlgebra.algebraMap_eq, hc1]
  · simp [QuadraticAlgebra.algebraMap_eq, hc2]

private lemma isSMulRegular_quot_zero {S : Type*} [CommRing S] [IsDomain S]
    {r : S} (hr : r ≠ 0) (rs : List S) :
    IsSMulRegular (S ⧸ (Ideal.ofList (rs.take 0) • (⊤ : Submodule S S))) r := by
  have hbot : (Ideal.ofList (rs.take 0) • (⊤ : Submodule S S)) = ⊥ := by
    simp [Ideal.ofList]
  intro q1 q2 hq
  induction q1 using Submodule.Quotient.induction_on with | H x =>
  induction q2 using Submodule.Quotient.induction_on with | H y =>
  dsimp only at hq
  rw [Submodule.Quotient.eq, hbot, Submodule.mem_bot, sub_eq_zero]
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    hbot, Submodule.mem_bot, smul_eq_mul, smul_eq_mul, sub_eq_zero] at hq
  exact mul_left_cancel₀ hr hq

private lemma isSMulRegular_quot_localization {p : Ideal WhitneyRing} [p.IsPrime]
    {r1 r2 : WhitneyRing}
    (hpair : ∀ a b : WhitneyRing, r2 * a = r1 * b → r1 ∣ a) :
    let Ap := Localization.AtPrime p
    let r1' := algebraMap WhitneyRing Ap r1
    let r2' := algebraMap WhitneyRing Ap r2
    IsSMulRegular (Ap ⧸ (Ideal.ofList ([r1', r2'].take 1) • (⊤ : Submodule Ap Ap))) r2' := by
  intro Ap r1' r2'
  have hI : (Ideal.ofList ([r1', r2'].take 1) • (⊤ : Submodule Ap Ap)) = Ideal.span {r1'} := by
    simp [Ideal.ofList]
  intro q1 q2 hq
  induction q1 using Submodule.Quotient.induction_on with | H x =>
  induction q2 using Submodule.Quotient.induction_on with | H y =>
  dsimp only at hq
  rw [Submodule.Quotient.eq, hI]
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hI] at hq
  change r2' * x - r2' * y ∈ Ideal.span {r1'} at hq
  rw [← mul_sub, Ideal.mem_span_singleton] at hq
  rcases hq with ⟨w, hw⟩
  rcases IsLocalization.mk'_surjective p.primeCompl (x - y) with ⟨⟨a, s⟩, has⟩
  rcases IsLocalization.mk'_surjective p.primeCompl w with ⟨⟨b, t⟩, hbt⟩
  dsimp only at has hbt
  rw [← has, ← hbt] at hw
  have hfrac : IsLocalization.mk' Ap (r2 * a) s = IsLocalization.mk' Ap (r1 * b) t := by
    dsimp only [r1', r2'] at hw
    rw [← IsLocalization.mk'_one (M := p.primeCompl) Ap r2,
      ← IsLocalization.mk'_one (M := p.primeCompl) Ap r1,
      ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul, one_mul, one_mul] at hw
    exact hw
  rw [IsLocalization.mk'_eq_iff_eq] at hfrac
  rcases (IsLocalization.eq_iff_exists p.primeCompl Ap).mp hfrac with ⟨u, hu⟩
  have heqA : r2 * (u.1 * t.1 * a) = r1 * (u.1 * s.1 * b) := by
    have : u.1 * (t.1 * (r2 * a)) = u.1 * (s.1 * (r1 * b)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hu
    ring_nf at this ⊢
    exact this
  rcases hpair _ _ heqA with ⟨c, hc⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨IsLocalization.mk' Ap c (u * t * s), ?_⟩
  rw [← has]
  dsimp only [r1']
  rw [← IsLocalization.mk'_one (M := p.primeCompl) Ap r1, ← IsLocalization.mk'_mul, one_mul]
  rw [IsLocalization.mk'_eq_iff_eq]
  have hmul : (u * t * s).1 * a = s.1 * (r1 * c) := by
    calc (u * t * s).1 * a = (u.1 * t.1 * a) * s.1 := by
          simp only [Submonoid.coe_mul]
          ring
      _ = (r1 * c) * s.1 := by rw [hc]
      _ = s.1 * (r1 * c) := by ring
  exact congrArg (algebraMap WhitneyRing Ap) hmul

private lemma whitney_isCohenMacaulay : IsCohenMacaulayRing WhitneyRing := by
  intro p hp
  have hdim_eq : ringKrullDim (Localization.AtPrime p) = (p.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  have hht_le : (p.height : WithBot ℕ∞) ≤ 2 := by
    rw [← ringKrullDim_whitney]
    exact Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top
  have hht_le' : p.height ≤ (2 : ℕ) := WithBot.coe_le_coe.mp hht_le
  have hht_cases : p.height = 0 ∨ p.height = 1 ∨ p.height = 2 := by
    have hne_top : p.height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hht_le'
    have hcast : (p.height.toNat : ℕ∞) = p.height := ENat.natCast_toNat hne_top
    have htoNat : p.height.toNat ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), hcast]
      exact hht_le'
    have : p.height.toNat = 0 ∨ p.height.toNat = 1 ∨ p.height.toNat = 2 := by omega
    rcases this with hn | hn | hn
    · exact Or.inl (by rw [← hcast, hn]; rfl)
    · exact Or.inr (Or.inl (by rw [← hcast, hn]; rfl))
    · exact Or.inr (Or.inr (by rw [← hcast, hn]; rfl))
  rcases hht_cases with h0 | h1 | h2
  · refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_, ?_⟩
    · refine ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero i)⟩, ?_⟩
      simp [Ideal.ofList]
    · simp [hdim_eq, h0]
  · have hp_ne_bot : p ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.height_bot] at h1
      exact zero_ne_one h1
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hp_ne_bot with ⟨r, hrp, hr0⟩
    let r' : Localization.AtPrime p := algebraMap WhitneyRing (Localization.AtPrime p) r
    have hr'_mem : r' ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hrp
    have hr'_ne0 : r' ≠ 0 := by
      intro h0
      have hinj : Function.Injective (algebraMap WhitneyRing (Localization.AtPrime p)) :=
        IsLocalization.injective (Localization.AtPrime p) (Ideal.primeCompl_le_nonZeroDivisors p)
      exact hr0 (hinj (h0.trans (map_zero _).symm))
    refine ⟨[r'], fun x hx => ?_, ?_, ?_⟩
    · simp only [List.mem_singleton] at hx
      exact hx ▸ hr'_mem
    · refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
        (Localization.AtPrime p)
        (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hr'_mem) ?_
      refine ⟨fun i hi => ?_⟩
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      exact isSMulRegular_quot_zero hr'_ne0 [r']
    · simp [hdim_eq, h1]
  · have hp_max : p.IsMaximal := by
      rcases Ideal.exists_le_maximal p hp.ne_top with ⟨m, hm, hpm⟩
      have hpeqm : p = m := by
        by_contra hne
        have hlt : p < m := lt_of_le_of_ne hpm hne
        have hm_gt : p.height < m.height := Ideal.height_strict_mono_of_isPrime hlt
        have hm_le : (m.height : WithBot ℕ∞) ≤ 2 := by
          rw [← ringKrullDim_whitney]
          exact Ideal.height_le_ringKrullDim_of_ne_top hm.isPrime.ne_top
        have hm_le' : m.height ≤ 2 := WithBot.coe_le_coe.mp hm_le
        rw [h2] at hm_gt
        exact not_lt_of_ge hm_le' hm_gt
      exact hpeqm ▸ hm
    have hq_max : (p.under R2).IsMaximal := Ideal.IsMaximal.under R2 p
    rcases MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hq_max with ⟨pt, hpt⟩
    let z0 : ℂ := pt 0
    let y0 : ℂ := pt 1
    let r1 : WhitneyRing := algebraMap R2 WhitneyRing (Z2 - MvPolynomial.C z0)
    let r2 : WhitneyRing := algebraMap R2 WhitneyRing (Y2 - MvPolynomial.C y0)
    have hr1_mem : r1 ∈ p := by
      have h1q : Z2 - MvPolynomial.C z0 ∈ p.under R2 := by
        rw [hpt, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp [Z2, z0]
      exact h1q
    have hr2_mem : r2 ∈ p := by
      have h2q : Y2 - MvPolynomial.C y0 ∈ p.under R2 := by
        rw [hpt, MvPolynomial.mem_vanishingIdeal_singleton_iff]
        simp [Y2, y0]
      exact h2q
    let r1' : Localization.AtPrime p := algebraMap WhitneyRing (Localization.AtPrime p) r1
    let r2' : Localization.AtPrime p := algebraMap WhitneyRing (Localization.AtPrime p) r2
    have hr1'_mem : r1' ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hr1_mem
    have hr2'_mem : r2' ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hr2_mem
    have hr1_ne0 : r1 ≠ 0 := by
      intro h0
      have hre : Z2 - MvPolynomial.C z0 = 0 := by
        simpa [r1, QuadraticAlgebra.algebraMap_eq] using congrArg QuadraticAlgebra.re h0
      have := congrArg (MvPolynomial.eval ![z0 + 1, 0]) hre
      simp [Z2] at this
    have hr1'_ne0 : r1' ≠ 0 := by
      intro h0
      have hinj : Function.Injective (algebraMap WhitneyRing (Localization.AtPrime p)) :=
        IsLocalization.injective (Localization.AtPrime p) (Ideal.primeCompl_le_nonZeroDivisors p)
      exact hr1_ne0 (hinj (h0.trans (map_zero _).symm))
    have hmem : ∀ r ∈ ([r1', r2'] : List (Localization.AtPrime p)),
        r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hr1'_mem
      · exact hr2'_mem
    refine ⟨[r1', r2'], hmem, ?_, ?_⟩
    · refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
        (Localization.AtPrime p) hmem ?_
      refine ⟨fun i hi => ?_⟩
      have hi_cases : i = 0 ∨ i = 1 := by
        simp only [List.length_cons, List.length_nil] at hi
        omega
      rcases hi_cases with rfl | rfl
      · exact isSMulRegular_quot_zero hr1'_ne0 [r1', r2']
      · exact isSMulRegular_quot_localization (p := p) (whitney_reg_pair z0 y0)
    · simp [hdim_eq, h2]

private abbrev PolyMod : Type := Polynomial ℂ

private noncomputable instance : Module WhitneyRing PolyMod :=
  Module.compHom PolyMod piW

private instance : IsScalarTower ℂ WhitneyRing PolyMod := by
  refine IsScalarTower.of_algebraMap_smul fun c m => ?_
  change evalY0R2 (MvPolynomial.C c) * m = c • m
  simp [evalY0R2, Algebra.smul_def]

private noncomputable def evalDerZ : R2 →ₗ[ℂ] Polynomial ℂ :=
  evalY0R2.toLinearMap.comp (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap

private noncomputable def evalDerY : R2 →ₗ[ℂ] Polynomial ℂ :=
  evalY0R2.toLinearMap.comp (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap

private lemma evalDerZ_mul (a b : R2) :
    evalDerZ (a * b) = evalY0R2 a * evalDerZ b + evalY0R2 b * evalDerZ a := by
  change evalY0R2 ((MvPolynomial.pderiv (0 : Fin 2)) (a * b)) = _
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  rfl

private lemma evalDerY_mul (a b : R2) :
    evalDerY (a * b) = evalY0R2 a * evalDerY b + evalY0R2 b * evalDerY a := by
  change evalY0R2 ((MvPolynomial.pderiv (1 : Fin 2)) (a * b)) = _
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  rfl

private lemma evalDerZ_g2 : evalDerZ g2 = 0 := by
  change evalY0R2 ((MvPolynomial.pderiv (0 : Fin 2)) (Z2 * Y2 ^ 2)) = 0
  rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, Derivation.leibniz_pow,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp [evalY0R2_Y2]

private lemma evalDerY_g2 : evalDerY g2 = 0 := by
  change evalY0R2 ((MvPolynomial.pderiv (1 : Fin 2)) (Z2 * Y2 ^ 2)) = 0
  rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
  simp [evalY0R2_Y2]

private noncomputable def whitneyDeriv : Derivation ℂ WhitneyRing (Fin 3 → PolyMod) where
  toFun a := ![evalY0R2 a.im, evalDerY a.re, evalDerZ a.re]
  map_add' a b := by
    funext i
    fin_cases i <;> simp
  map_smul' c a := by
    funext i
    fin_cases i <;> simp
  map_one_eq_zero' := by
    funext i
    fin_cases i
    · simp [QuadraticAlgebra.im_one]
    · change evalY0R2 ((MvPolynomial.pderiv (1 : Fin 2)) 1) = 0
      simp
    · change evalY0R2 ((MvPolynomial.pderiv (0 : Fin 2)) 1) = 0
      simp
  leibniz' a b := by
    funext i
    fin_cases i
    · change evalY0R2 (a.re * b.im + a.im * b.re + 0 * a.im * b.im) =
        evalY0R2 a.re * evalY0R2 b.im + evalY0R2 b.re * evalY0R2 a.im
      simp only [zero_mul, add_zero, map_add, map_mul]
      ring
    · change evalDerY (a.re * b.re + g2 * a.im * b.im) =
        evalY0R2 a.re * evalDerY b.re + evalY0R2 b.re * evalDerY a.re
      rw [map_add, evalDerY_mul, mul_assoc g2, evalDerY_mul, evalY0R2_g2, evalDerY_g2]
      ring
    · change evalDerZ (a.re * b.re + g2 * a.im * b.im) =
        evalY0R2 a.re * evalDerZ b.re + evalY0R2 b.re * evalDerZ a.re
      rw [map_add, evalDerZ_mul, mul_assoc g2, evalDerZ_mul, evalY0R2_g2, evalDerZ_g2]
      ring

private lemma whitneyDeriv_apply (a : WhitneyRing) :
    whitneyDeriv a = ![evalY0R2 a.im, evalDerY a.re, evalDerZ a.re] := rfl

private lemma whitney_omega2_not_torsionFree :
    ¬ Module.IsTorsionFree WhitneyRing
        (ExteriorAlgebra.exteriorPower WhitneyRing 2 (KaehlerDifferential ℂ WhitneyRing)) := by
  intro htf
  let D := KaehlerDifferential.D ℂ WhitneyRing
  let ι := exteriorPower.ιMulti WhitneyRing 2 (M := KaehlerDifferential ℂ WhitneyRing)
  let ω : ExteriorAlgebra.exteriorPower WhitneyRing 2 (KaehlerDifferential ℂ WhitneyRing) :=
    (2 * zW) • ι ![D xW, D yW] + yW • ι ![D xW, D zW]
  have hy_ne0 : yW ≠ 0 := fun h =>
    MvPolynomial.X_ne_zero (R := ℂ) (1 : Fin 2) (congrArg QuadraticAlgebra.re h)
  have hy_reg : IsRegular yW := isRegular_iff_ne_zero.mpr hy_ne0
  have hrel : (2 * xW) • D xW = yW ^ 2 • D zW + (2 * zW * yW) • D yW := by
    have hD := congrArg D xW_sq
    simp only [Derivation.leibniz_pow, Derivation.leibniz] at hD
    rw [pow_one, pow_one, two_smul, two_smul] at hD
    have h1 : xW • D xW + xW • D xW = (2 * xW) • D xW := by
      rw [two_mul, add_smul]
    have h2 : zW • (yW • D yW + yW • D yW) + yW ^ 2 • D zW =
        yW ^ 2 • D zW + (2 * zW * yW) • D yW := by
      rw [add_comm, smul_add, smul_smul, ← add_smul]
      congr 2
      ring
    rw [← h1, hD, h2]
  have hy_smul_omega : yW • ω = 0 := by
    have hxx : ι ![D xW, D xW] = 0 :=
      ι.map_eq_zero_of_eq ![D xW, D xW] (i := 0) (j := 1) rfl (by decide)
    have h0 : ι ![D xW, (2 * xW) • D xW] = 0 := by
      have hupd : (![D xW, (2 * xW) • D xW] : Fin 2 → _) =
          Function.update ![D xW, D xW] 1 ((2 * xW) • D xW) := by
        ext i; fin_cases i <;> rfl
      have hself : Function.update (![D xW, D xW] : Fin 2 → _) 1 (D xW) = ![D xW, D xW] := by
        ext i; fin_cases i <;> rfl
      rw [hupd, ι.map_update_smul, hself, hxx, smul_zero]
    rw [hrel] at h0
    have hupd_add : (![D xW, yW ^ 2 • D zW + (2 * zW * yW) • D yW] : Fin 2 → _) =
        Function.update ![D xW, D xW] 1 (yW ^ 2 • D zW + (2 * zW * yW) • D yW) := by
      ext i; fin_cases i <;> rfl
    rw [hupd_add, ι.map_update_add] at h0
    have h1 : Function.update ![D xW, D xW] 1 (yW ^ 2 • D zW) =
        Function.update ![D xW, D zW] 1 (yW ^ 2 • D zW) := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![D xW, D xW] 1 ((2 * zW * yW) • D yW) =
        Function.update ![D xW, D yW] 1 ((2 * zW * yW) • D yW) := by
      ext i; fin_cases i <;> rfl
    have hself1 : Function.update (![D xW, D zW] : Fin 2 → _) 1 (D zW) = ![D xW, D zW] := by
      ext i; fin_cases i <;> rfl
    have hself2 : Function.update (![D xW, D yW] : Fin 2 → _) 1 (D yW) = ![D xW, D yW] := by
      ext i; fin_cases i <;> rfl
    rw [h1, h2, ι.map_update_smul, ι.map_update_smul, hself1, hself2] at h0
    have heq_yω : yW • ω = yW ^ 2 • ι ![D xW, D zW] + (2 * zW * yW) • ι ![D xW, D yW] := by
      simp only [ω, smul_add, smul_smul]
      rw [add_comm]
      congr 2 <;> ring
    rw [heq_yω]
    exact h0
  have hω_eq0 : ω = 0 := (htf.isSMulRegular hy_reg) (by simpa using hy_smul_omega)
  let φ : KaehlerDifferential ℂ WhitneyRing →ₗ[WhitneyRing] (Fin 3 → PolyMod) :=
    whitneyDeriv.liftKaehlerDifferential
  let B : AlternatingMap WhitneyRing (KaehlerDifferential ℂ WhitneyRing) PolyMod (Fin 2) :=
    { toFun := fun v => φ (v 0) 0 * φ (v 1) 1 - φ (v 0) 1 * φ (v 1) 0
      map_update_add' := fun v i x y => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
            map_add, Pi.add_apply]
          ring
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
            map_add, Pi.add_apply]
          ring
      map_update_smul' := fun v i r x => by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
            map_smul, Pi.smul_apply]
          change (piW r * φ x 0) * φ (v 1) 1 - (piW r * φ x 1) * φ (v 1) 0 =
            piW r * (φ x 0 * φ (v 1) 1 - φ x 1 * φ (v 1) 0)
          ring
        · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
            map_smul, Pi.smul_apply]
          change φ (v 0) 0 * (piW r * φ x 1) - φ (v 0) 1 * (piW r * φ x 0) =
            piW r * (φ (v 0) 0 * φ x 1 - φ (v 0) 1 * φ x 0)
          ring
      map_eq_zero_of_eq' := fun v {i j} hij hne => by
        have hv : v 0 = v 1 := by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hne
          · exact hij
          · exact hij.symm
          · exact absurd rfl hne
        rw [hv]
        ring }
  let Φ : ExteriorAlgebra.exteriorPower WhitneyRing 2 (KaehlerDifferential ℂ WhitneyRing) →ₗ[WhitneyRing] PolyMod :=
    exteriorPower.alternatingMapLinearEquiv B
  have hΦ0 : Φ ω = 0 := by rw [hω_eq0, map_zero]
  have hφx : φ (D xW) = ![1, 0, 0] := by
    change whitneyDeriv.liftKaehlerDifferential (KaehlerDifferential.D ℂ WhitneyRing xW) = ![1, 0, 0]
    rw [Derivation.liftKaehlerDifferential_comp_D, whitneyDeriv_apply]
    funext i
    fin_cases i
    · change evalY0R2 1 = 1; simp
    · change evalDerY 0 = 0; simp
    · change evalDerZ 0 = 0; simp
  have hφy : φ (D yW) = ![0, 1, 0] := by
    change whitneyDeriv.liftKaehlerDifferential (KaehlerDifferential.D ℂ WhitneyRing yW) = ![0, 1, 0]
    rw [Derivation.liftKaehlerDifferential_comp_D, whitneyDeriv_apply]
    funext i
    fin_cases i
    · change evalY0R2 0 = 0; simp
    · change evalY0R2 ((MvPolynomial.pderiv (1 : Fin 2)) Y2) = 1
      simp [Y2]
    · change evalY0R2 ((MvPolynomial.pderiv (0 : Fin 2)) Y2) = 0
      rw [Y2, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp
  have hφz : φ (D zW) = ![0, 0, 1] := by
    change whitneyDeriv.liftKaehlerDifferential (KaehlerDifferential.D ℂ WhitneyRing zW) = ![0, 0, 1]
    rw [Derivation.liftKaehlerDifferential_comp_D, whitneyDeriv_apply]
    funext i
    fin_cases i
    · change evalY0R2 0 = 0; simp
    · change evalY0R2 ((MvPolynomial.pderiv (1 : Fin 2)) Z2) = 0
      rw [Z2, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp
    · change evalY0R2 ((MvPolynomial.pderiv (0 : Fin 2)) Z2) = 1
      simp [Z2]
  have hΦω : Φ ω = 2 * Polynomial.X := by
    have hxy : Φ (ι ![D xW, D yW]) = 1 := by
      change (exteriorPower.alternatingMapLinearEquiv B) (exteriorPower.ιMulti WhitneyRing 2 ![D xW, D yW]) = 1
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change φ (D xW) 0 * φ (D yW) 1 - φ (D xW) 1 * φ (D yW) 0 = 1
      rw [hφx, hφy]
      norm_num
    have hxz : Φ (ι ![D xW, D zW]) = 0 := by
      change (exteriorPower.alternatingMapLinearEquiv B) (exteriorPower.ιMulti WhitneyRing 2 ![D xW, D zW]) = 0
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change φ (D xW) 0 * φ (D zW) 1 - φ (D xW) 1 * φ (D zW) 0 = 0
      rw [hφx, hφz]
      norm_num
    simp only [ω, map_add, map_smul, hxy, hxz]
    change piW (2 * zW) * 1 + piW yW * 0 = 2 * Polynomial.X
    rw [map_mul, map_ofNat]
    simp [piW, zW, evalY0R2_Z2]
  rw [hΦω] at hΦ0
  have h2X : (2 : Polynomial ℂ) * Polynomial.X ≠ 0 :=
    mul_ne_zero (by norm_num) Polynomial.X_ne_zero
  exact h2X hΦ0

private lemma main_proof :
    ¬ (∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
        [IsDomain A] [IsNoetherianRing A],
        ringKrullDim A = (n : WithBot ℕ∞) →
        IsCohenMacaulayRing A →
        Module.IsTorsionFree A (ExteriorAlgebra.exteriorPower A n (KaehlerDifferential ℂ A))) := by
  intro hall
  exact whitney_omega2_not_torsionFree
    (hall 2 WhitneyRing ringKrullDim_whitney whitney_isCohenMacaulay)

end OMA.S_mo_33417.Proof

theorem OMA.solution : type_of% @OMA.S_mo_33417.main :=
  OMA.S_mo_33417.Proof.main_proof
