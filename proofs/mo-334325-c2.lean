import OMAStatements.S_mo_334325_c2
import Mathlib

namespace Y1_334325
open MvPolynomial OMA.S_mo_334325_c2

/-- First order neighbourhood of a point of `ℂ³`. -/
abbrev R := TrivSqZeroExt ℂ (Fin 3 → ℂ)

noncomputable def jet (P : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] R :=
  aeval fun i => TrivSqZeroExt.inl (P i) + TrivSqZeroExt.inr (Pi.single i 1)

lemma jet_eq (P : Fin 3 → ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    (jet P f).fst = eval P f ∧ ∀ j, (jet P f).snd j = eval P (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : jet P (C a) = TrivSqZeroExt.inl a := by
      rw [jet, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    rw [this]; simp
  | add p q hp hq => simp [hp.1, hq.1, hp.2, hq.2]
  | mul_X p i hp =>
    have : jet P (X i) = TrivSqZeroExt.inl (P i) + TrivSqZeroExt.inr (Pi.single i 1) := by simp [jet]
    rw [map_mul, this]
    refine ⟨by simp [hp.1], fun j => ?_⟩
    simp [hp.1, hp.2, pderiv_X, Pi.single_apply, eq_comm (a := i) (b := j)]
    split_ifs <;> simp

lemma core (I : Ideal (MvPolynomial (Fin 3) ℂ)) (e : Coord I →ₐ[ℂ] ℂ)
    (h : ∀ f ∈ I, ∀ j, eval (fun i => e (Ideal.Quotient.mk I (X i))) (pderiv j f) = 0) :
    ¬ LocallyPlanarAt e := by
  rintro ⟨u, v, huv⟩
  set P : Fin 3 → ℂ := fun i => e (Ideal.Quotient.mk I (X i)) with hP
  have he : ∀ f, e (Ideal.Quotient.mk I f) = eval P f := by
    have : (e.comp (Ideal.Quotient.mkₐ ℂ I)) = aeval P := by
      apply MvPolynomial.algHom_ext; intro i; simp [hP]
    intro f
    have := DFunLike.congr_fun this f
    simpa [aeval_eq_eval] using this
  have hI : ∀ f ∈ I, jet P f = 0 := by
    intro f hf
    refine TrivSqZeroExt.ext ?_ (funext fun j => ?_)
    · rw [(jet_eq P f).1, ← he, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]; rfl
    · rw [(jet_eq P f).2, h f hf]; rfl
  let g : Coord I →ₐ[ℂ] R := Ideal.Quotient.liftₐ I (jet P) hI
  have hg : ∀ f, g (Ideal.Quotient.mk I f) = jet P f := fun f => rfl
  have hu : ∀ y : (RingHom.ker e).primeCompl, IsUnit ((g : Coord I →+* R) y) := by
    rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    show IsUnit (g (Ideal.Quotient.mk I f)).fst
    rw [hg, (jet_eq P f).1, ← he]
    exact isUnit_iff_ne_zero.mpr hy
  let Φ : LocalRingAt e →+* R := IsLocalization.lift hu
  have hΦ : ∀ a, Φ (algebraMap (Coord I) _ a) = g a := fun a => IsLocalization.lift_eq hu a
  let W : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ {(Φ u).snd, (Φ v).snd}
  have hW : ∀ f : MvPolynomial (Fin 2) ℂ, (Φ (aeval ![u, v] f)).snd ∈ W := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have : Φ (aeval ![u, v] (C a)) = TrivSqZeroExt.inl a := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ (Coord I), hΦ,
          AlgHom.commutes]; rfl
      rw [this]; simp
    | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.snd_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, aeval_X, TrivSqZeroExt.snd_mul]
      refine add_mem (W.smul_mem _ ?_) ?_
      · fin_cases i
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      · rw [op_smul_eq_smul]; exact W.smul_mem _ hp
  have hall : ∀ z, (Φ z).snd ∈ W := by
    intro z
    obtain ⟨f, d, hd, hz⟩ := huv z
    have h1 := congrArg (fun r => (Φ r).snd) hz
    simp only [map_mul, TrivSqZeroExt.snd_mul] at h1
    have h2 : (Φ (aeval ![u, v] d)).fst ≠ 0 :=
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp (hd.map Φ)).ne_zero
    rw [op_smul_eq_smul] at h1
    have h3 := sub_mem (hW f) (W.smul_mem (Φ z).fst (hW d))
    rw [← h1, add_sub_cancel_left] at h3
    exact (Submodule.smul_mem_iff _ h2).mp h3
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 := hall (algebraMap (Coord I) _ (Ideal.Quotient.mk I (X j)))
    rw [hΦ, hg] at h1
    have h2 : (jet P (X j)).snd = Pi.basisFun ℂ (Fin 3) j := by simp [jet]
    rwa [h2] at h1
  have h1 : Module.finrank ℂ W ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := ℂ) ({(Φ u).snd, (Φ v).snd} : Finset (Fin 3 → ℂ))
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  rw [htop, finrank_top] at h1
  simp at h1

lemma test (S : Set (MvPolynomial (Fin 3) ℂ))
    (h : Ideal.span (S ∪ {h | ∃ f ∈ S, ∃ j, h = pderiv j f}) ≠ ⊤) :
    ∃ e : Coord (Ideal.span S) →ₐ[ℂ] ℂ, ¬ LocallyPlanarAt e := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨P, rfl⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hm
  have h0 : ∀ p ∈ S ∪ {h | ∃ f ∈ S, ∃ j, h = pderiv j f}, eval P p = 0 := by
    intro p hp
    have := (mem_vanishingIdeal_singleton_iff P p).mp (hle (Ideal.subset_span hp))
    simpa [aeval_eq_eval] using this
  have h1 : Ideal.span S ≤ RingHom.ker (aeval P : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro f hf
    have := h0 f (Or.inl hf)
    simpa [RingHom.mem_ker, aeval_eq_eval] using this
  refine ⟨Ideal.Quotient.liftₐ _ (aeval P) (fun a ha => h1 ha), core _ _ ?_⟩
  have h2 : (fun i => (Ideal.Quotient.liftₐ (Ideal.span S) (aeval P) (fun a ha => h1 ha))
      (Ideal.Quotient.mk (Ideal.span S) (X i))) = P := by
    funext i
    show aeval P (X i) = P i
    simp
  rw [h2]
  intro f hf j
  induction hf using Submodule.span_induction with
  | mem f hf => exact h0 _ (Or.inr ⟨f, hf, j, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b hb hb' =>
    have h3 : eval P b = 0 := by
      have := h1 hb
      simpa [RingHom.mem_ker, aeval_eq_eval] using this
    simp [hb', h3]

/-- The linear coefficients of `f` are coefficients of `f(s³,s⁴,s⁵)`. -/
lemma lin (f : MvPolynomial (Fin 3) ℂ) :
    (∀ j : Fin 3, eval (0 : Fin 3 → ℂ) (pderiv j f) =
      (aeval ![(Polynomial.X : Polynomial ℂ) ^ 3, Polynomial.X ^ 4, Polynomial.X ^ 5] f).coeff (3 + j)) ∧
    eval (0 : Fin 3 → ℂ) f =
      (aeval ![(Polynomial.X : Polynomial ℂ) ^ 3, Polynomial.X ^ 4, Polynomial.X ^ 5] f).coeff 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨fun j => ?_, ?_⟩
    · rw [map_add, map_add, hp.1, hq.1, map_add, Polynomial.coeff_add]
    · rw [map_add, hp.2, hq.2, map_add, Polynomial.coeff_add]
  | monomial m a =>
    have h1 : aeval ![(Polynomial.X : Polynomial ℂ) ^ 3, Polynomial.X ^ 4, Polynomial.X ^ 5] (monomial m a) =
        Polynomial.C a * Polynomial.X ^ (3 * m 0 + 4 * m 1 + 5 * m 2) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp [Fin.prod_univ_three, pow_add, pow_mul, mul_assoc]
    have h2 : ∀ n : Fin 3 →₀ ℕ, ∀ b : ℂ, eval (0 : Fin 3 → ℂ) (monomial n b) = if n = 0 then b else 0 := by
      intro n b
      simp [constantCoeff_monomial]
    rw [h1]
    constructor
    · intro j
      rw [pderiv_monomial, h2, Polynomial.coeff_C_mul_X_pow]
      have e0 : (m - Finsupp.single j 1 = 0) ↔ (m 0 - (if j = 0 then 1 else 0) = 0 ∧
          m 1 - (if j = 1 then 1 else 0) = 0 ∧ m 2 - (if j = 2 then 1 else 0) = 0) := by
        rw [Finsupp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        simp [Finsupp.single_apply]
      rw [if_congr e0 rfl rfl]
      fin_cases j
      · show (if m 0 - 1 = 0 ∧ m 1 - 0 = 0 ∧ m 2 - 0 = 0 then a * (m 0 : ℂ) else 0) =
          if 3 + 0 = 3 * m 0 + 4 * m 1 + 5 * m 2 then a else 0
        split_ifs with h h' h'
        · rw [show m 0 = 1 by omega]; simp
        · rw [show m 0 = 0 by omega]; simp
        · omega
        · rfl
      · show (if m 0 - 0 = 0 ∧ m 1 - 1 = 0 ∧ m 2 - 0 = 0 then a * (m 1 : ℂ) else 0) =
          if 3 + 1 = 3 * m 0 + 4 * m 1 + 5 * m 2 then a else 0
        split_ifs with h h' h'
        · rw [show m 1 = 1 by omega]; simp
        · rw [show m 1 = 0 by omega]; simp
        · omega
        · rfl
      · show (if m 0 - 0 = 0 ∧ m 1 - 0 = 0 ∧ m 2 - 1 = 0 then a * (m 2 : ℂ) else 0) =
          if 3 + 2 = 3 * m 0 + 4 * m 1 + 5 * m 2 then a else 0
        split_ifs with h h' h'
        · rw [show m 2 = 1 by omega]; simp
        · rw [show m 2 = 0 by omega]; simp
        · omega
        · rfl
    · rw [h2, Polynomial.coeff_C_mul_X_pow]
      have e0 : m = 0 ↔ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0) := by
        rw [Finsupp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
        simp
      rw [if_congr e0 rfl rfl]
      congr 1
      apply propext; omega

lemma mono (f) (hf : f ∈ monomialCurve) :
    (∀ j : Fin 3, eval (0 : Fin 3 → ℂ) (pderiv j f) = 0) ∧ eval (0 : Fin 3 → ℂ) f = 0 := by
  have h : aeval ![(Polynomial.X : Polynomial ℂ) ^ 3, Polynomial.X ^ 4, Polynomial.X ^ 5] f = 0 := hf
  have := lin f
  simpa [h] using this

end Y1_334325

open MvPolynomial Y1_334325 OMA.S_mo_334325_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_334325_c2.main := by
  refine ⟨test, RingHom.ker_isPrime _, ?_, ?_⟩
  · intro h
    have h1 : Ideal.span ((monomialCurve : Set (MvPolynomial (Fin 3) ℂ)) ∪
        {h | ∃ f ∈ monomialCurve, ∃ j, h = pderiv j f}) ≤ RingHom.ker (eval (0 : Fin 3 → ℂ)) := by
      rw [Ideal.span_le]
      rintro _ (hf | ⟨f, hf, j, rfl⟩)
      · exact (mono _ hf).2
      · exact (mono f hf).1 j
    rw [h] at h1
    have := h1 (Submodule.mem_top (x := (1 : MvPolynomial (Fin 3) ℂ)))
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  · have h0 : ∀ i, (Ideal.Quotient.liftₐ monomialCurve (aeval (0 : Fin 3 → ℂ)) (fun a ha => by
        have := (mono a ha).2; simpa [aeval_eq_eval] using this)) (Ideal.Quotient.mk monomialCurve (X i)) = 0 := by
      intro i
      show aeval (0 : Fin 3 → ℂ) (X i) = 0
      simp
    refine ⟨_, h0, core _ _ ?_⟩
    rw [show (fun i => _) = (0 : Fin 3 → ℂ) from funext h0]
    exact fun f hf j => (mono f hf).1 j
