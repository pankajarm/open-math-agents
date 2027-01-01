import OMAStatements.S_mo_124959_c2
import Mathlib

namespace RingClass
open OMA.S_mo_124959_c2

section completion
variable {R : Type} [CommRing R]

private lemma compMap_compat {P : Type} [CommRing P] (f : P →+* R) (J : Ideal P) (I : Ideal R)
    (h : ∀ n, J ^ n ≤ (I ^ n).comap f) : ∀ {m n : ℕ} (hle : m ≤ n),
    (Ideal.Quotient.factorPow I hle).comp
      ((Ideal.quotientMap (I ^ n) f (h n)).comp (AdicCompletion.evalₐ J n : AdicCompletion J P →+* P ⧸ J ^ n)) =
      (Ideal.quotientMap (I ^ m) f (h m)).comp (AdicCompletion.evalₐ J m : AdicCompletion J P →+* P ⧸ J ^ m) := by
  intro m n hle
  ext x
  obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective J P x
  have h1 : y m - y n ∈ J ^ m := by
    have := y.2 hle
    rw [SModEq.sub_mem] at this
    simpa using this
  have h2 := h m h1
  rw [Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq] at h2
  simp [h2]

/-- The map from the completion of `P` at `J` to the completion of `R` at `I`, when `f` maps `J` into `I`. -/
private noncomputable def compMap {P : Type} [CommRing P] (f : P →+* R) (J : Ideal P) (I : Ideal R)
    (h : ∀ n, J ^ n ≤ (I ^ n).comap f) : AdicCompletion J P →+* AdicCompletion I R :=
  AdicCompletion.liftRingHom I
    (fun n => (Ideal.quotientMap (I ^ n) f (h n)).comp (AdicCompletion.evalₐ J n : AdicCompletion J P →+* P ⧸ J ^ n))
    (compMap_compat f J I h)

private lemma compMap_surjective {P : Type} [CommRing P] (f : P →+* R) (hf : Function.Surjective f)
    (J : Ideal P) (I : Ideal R) (hJ : J.map f = I) (h : ∀ n, J ^ n ≤ (I ^ n).comap f) :
    Function.Surjective (compMap f J I h) := by
  intro y
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective I R y
  have key : ∀ n, ∃ q ∈ J ^ n, f q = r (n + 1) - r n := by
    intro n
    have h1 : r (n + 1) - r n ∈ I ^ n := by
      have := (r.2 (Nat.le_succ n)).symm
      rw [SModEq.sub_mem] at this
      simpa using this
    have h2 : r (n + 1) - r n ∈ (J ^ n).map f := by rwa [Ideal.map_pow, hJ]
    exact (Ideal.mem_map_iff_of_surjective f hf).1 h2
  choose q hq hfq using key
  obtain ⟨p0, hp0⟩ := hf (r 0)
  let p : ℕ → P := fun n => p0 + ∑ k ∈ Finset.range n, q k
  have hp : ∀ n, f (p n) = r n := by
    intro n
    induction n with
    | zero => simp [p, hp0]
    | succ n ih =>
      have : p (n + 1) = p n + q n := by simp [p, Finset.sum_range_succ, add_assoc]
      rw [this, map_add, ih, hfq]; ring
  have hc : ∀ n, p n ≡ p (n + 1) [SMOD (J ^ n • ⊤ : Submodule P P)] := by
    intro n
    have : p (n + 1) = p n + q n := by simp [p, Finset.sum_range_succ, add_assoc]
    rw [SModEq.sub_mem, this]
    simpa using hq n
  refine ⟨AdicCompletion.mk J P (AdicCompletion.AdicCauchySequence.mk J P p hc), ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  have e1 := AdicCompletion.evalₐ_liftRingHom I
    (fun n => (Ideal.quotientMap (I ^ n) f (h n)).comp (AdicCompletion.evalₐ J n : AdicCompletion J P →+* P ⧸ J ^ n))
    (compMap_compat f J I h) n 
    (AdicCompletion.mk J P (AdicCompletion.AdicCauchySequence.mk J P p hc))
  refine e1.trans ?_
  have e2 := AdicCompletion.evalₐ_mk J n (AdicCompletion.AdicCauchySequence.mk J P p hc)
  rw [AdicCompletion.evalₐ_mk, RingHom.comp_apply]
  erw [e2]
  rw [Ideal.quotientMap_mk]
  exact congrArg _ (hp n)

private lemma completion_noetherian [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  let f : MvPolynomial (Fin n) R →+* R := MvPolynomial.eval g
  have hf : Function.Surjective f := fun r => ⟨MvPolynomial.C r, by simp [f]⟩
  let J := MvPolynomial.idealOfVars (Fin n) R
  have hJ : J.map f = I := by
    simp only [J, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    rw [← hg]
    congr 1
    ext x; simp [f]
  have h : ∀ k, J ^ k ≤ (I ^ k).comap f := fun k => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hJ]
  have : IsNoetherianRing (AdicCompletion J (MvPolynomial (Fin n) R)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ _ (compMap_surjective f hf J I hJ h)

end completion

private lemma basic_noetherian (R : Type) [CommRing R] (h : Basic R) : IsNoetherianRing R := by
  induction h with
  | int => infer_instance
  | iso e _ ih => exact isNoetherianRing_of_ringEquiv _ e
  | localization M _ ih => exact IsLocalization.isNoetherianRing M _ ih
  | quotient I _ ih => infer_instance
  | polynomial _ ih => infer_instance
  | completion I _ ih => exact completion_noetherian I

private lemma basic_full (R : Type) [CommRing R] (h : Basic R) : Full R := by
  induction h with
  | int => exact .int
  | iso e _ ih => exact .iso e ih
  | localization M _ ih => exact .localization M ih
  | quotient I _ ih => exact .quotient I ih
  | polynomial _ ih => exact .polynomial ih
  | completion I _ ih => exact .completion I ih

private noncomputable abbrev PB : Subring (Polynomial ℤ × ZMod 2) :=
  RingHom.eqLocus ((Polynomial.mapRingHom (Int.castRingHom (ZMod 2))).comp (RingHom.fst _ _))
    (Polynomial.C.comp (RingHom.snd _ _))

private lemma PB_coeff (a : PB) (i : ℕ) (hi : i ≠ 0) : (2 : ℤ) ∣ a.1.1.coeff i := by
  have h : Polynomial.map (Int.castRingHom (ZMod 2)) a.1.1 = Polynomial.C a.1.2 := a.2
  have h2 := congrArg (fun p => Polynomial.coeff p i) h
  simp only [Polynomial.coeff_map, Polynomial.coeff_C, if_neg hi] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa using h2)

/-- Pairs whose polynomial has even coefficients, divisible by `4` from degree `N` on. -/
private noncomputable def S (N : ℕ) : Ideal PB where
  carrier := {p | (∀ i, (2 : ℤ) ∣ p.1.1.coeff i) ∧ ∀ i, N ≤ i → (4 : ℤ) ∣ p.1.1.coeff i}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun i => by simpa using dvd_add (h1 i) (h3 i),
      fun i hi => by simpa using dvd_add (h2 i hi) (h4 i hi)⟩
  smul_mem' := by
    rintro a b ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have : (a • b).1.1.coeff i = (a.1.1 * b.1.1).coeff i := rfl
      rw [this, Polynomial.coeff_mul]
      exact Finset.dvd_sum fun x _ => Dvd.dvd.mul_left (h1 _) _
    · have : (a • b).1.1.coeff i = (a.1.1 * b.1.1).coeff i := rfl
      rw [this, Polynomial.coeff_mul]
      refine Finset.dvd_sum fun x hx => ?_
      have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_cases h0 : x.1 = 0
      · exact Dvd.dvd.mul_left (h2 _ (by omega)) _
      · have := mul_dvd_mul (PB_coeff a x.1 h0) (h1 x.2)
        norm_num at this; exact this

private noncomputable def w (N : ℕ) : PB := ⟨(Polynomial.monomial N 2, 0), by
  show Polynomial.map _ (Polynomial.monomial N (2 : ℤ)) = Polynomial.C 0
  rw [Polynomial.map_monomial]
  have : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  rw [this]; simp⟩

private lemma PB_not_noetherian : ¬ IsNoetherianRing PB := by
  intro h
  let F : ℕ →o Ideal PB := ⟨S, fun M N hMN x hx => ⟨hx.1, fun i hi => hx.2 i (hMN.trans hi)⟩⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 h F
  have h1 : w N ∈ S (N + 1) := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · show (2 : ℤ) ∣ (Polynomial.monomial N (2 : ℤ)).coeff i
      rw [Polynomial.coeff_monomial]; split_ifs <;> simp
    · show (4 : ℤ) ∣ (Polynomial.monomial N (2 : ℤ)).coeff i
      rw [Polynomial.coeff_monomial, if_neg (by omega)]; simp
  have h2 : S N = S (N + 1) := hN (N + 1) (Nat.le_succ N)
  rw [← h2] at h1
  have h3 : (4 : ℤ) ∣ (Polynomial.monomial N (2 : ℤ)).coeff N := h1.2 N le_rfl
  rw [Polynomial.coeff_monomial, if_pos rfl] at h3
  norm_num at h3

private lemma full_zmod2 : Full (ZMod 2) :=
  .iso (Int.quotientSpanNatEquivZMod 2) (.quotient _ .int)

end RingClass

open RingClass in
theorem OMA.solution : type_of% @OMA.S_mo_124959_c2.main := by
  refine ⟨basic_noetherian, basic_full, PB, inferInstance, ?_, PB_not_noetherian⟩
  exact .pullback _ _ (.polynomial .int) full_zmod2 (.polynomial full_zmod2)
