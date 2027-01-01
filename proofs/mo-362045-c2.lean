import OMAStatements.S_mo_362045_c2
import Mathlib

namespace ElemIwasawa
open PowerSeries OMA.S_mo_362045_c2

section gen
variable {R : Type} [CommRing R]

lemma mem_sm {M : Type} [AddCommGroup M] [Module R M] (w : R) (x : M) :
    x ∈ (Ideal.span {w} • (⊤ : Submodule R M)) ↔ ∃ y, w • y = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- the order of `(R / I) / w` computed by an additive map with the right kernel -/
lemma card_cyc (I : Ideal R) (w : R) {S : Type} [AddCommGroup S] (θ : R →+ S) (hs : Function.Surjective θ)
    (hk : ∀ x, θ x = 0 ↔ ∃ b, x - w * b ∈ I) :
    Nat.card ((R ⧸ I) ⧸ (Ideal.span {w} • (⊤ : Submodule R (R ⧸ I)))) = Nat.card S := by
  let π : R →+ ((R ⧸ I) ⧸ (Ideal.span {w} • (⊤ : Submodule R (R ⧸ I)))) :=
    ((Submodule.mkQ (Ideal.span {w} • (⊤ : Submodule R (R ⧸ I)))).comp (Submodule.mkQ I)).toAddMonoidHom
  have hπ : Function.Surjective π := (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  have hker : π.ker = θ.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hk]
    show Submodule.Quotient.mk (Submodule.Quotient.mk x) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, mem_sm]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hy
      exact ⟨b, hy⟩
    · rintro ⟨b, hb⟩
      refine ⟨Submodule.Quotient.mk b, ?_⟩
      rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
      exact hb
  have e1 := QuotientAddGroup.quotientKerEquivOfSurjective π hπ
  have e2 := QuotientAddGroup.quotientKerEquivOfSurjective θ hs
  rw [← Nat.card_congr e1.toEquiv, hker, Nat.card_congr e2.toEquiv]

lemma card_prod {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (w : R) :
    Nat.card ((M × N) ⧸ (Ideal.span {w} • (⊤ : Submodule R (M × N)))) =
      Nat.card (M ⧸ (Ideal.span {w} • (⊤ : Submodule R M))) *
        Nat.card (N ⧸ (Ideal.span {w} • (⊤ : Submodule R N))) := by
  let f : (M × N) →ₗ[R] (M ⧸ (Ideal.span {w} • (⊤ : Submodule R M))) × (N ⧸ (Ideal.span {w} • (⊤ : Submodule R N))) :=
    (Submodule.mkQ _).prodMap (Submodule.mkQ _)
  have hf : Function.Surjective f := (Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)
  have hk : LinearMap.ker f = Ideal.span {w} • (⊤ : Submodule R (M × N)) := by
    ext ⟨x, y⟩
    rw [LinearMap.mem_ker, mem_sm]
    show ((Submodule.Quotient.mk x, Submodule.Quotient.mk y) : _ × _) = 0 ↔ _
    rw [Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, mem_sm, mem_sm]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩; exact ⟨(a, b), rfl⟩
    · rintro ⟨⟨a, b⟩, h⟩; exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩
  rw [← hk, Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_prod]

lemma card_pi {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (w : R) :
    Nat.card ((∀ i, M i) ⧸ (Ideal.span {w} • (⊤ : Submodule R (∀ i, M i)))) =
      ∏ i, Nat.card (M i ⧸ (Ideal.span {w} • (⊤ : Submodule R (M i)))) := by
  let f : (∀ i, M i) →ₗ[R] ∀ i, (M i ⧸ (Ideal.span {w} • (⊤ : Submodule R (M i)))) :=
    LinearMap.pi fun i => (Submodule.mkQ _).comp (LinearMap.proj i)
  have hf : Function.Surjective f := by
    intro y
    choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
    exact ⟨x, funext hx⟩
  have hk : LinearMap.ker f = Ideal.span {w} • (⊤ : Submodule R (∀ i, M i)) := by
    ext x
    rw [LinearMap.mem_ker, mem_sm, funext_iff]
    have : ∀ i, f x i = 0 ↔ ∃ y, w • y = x i := by
      intro i
      show Submodule.Quotient.mk (x i) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero, mem_sm]
    constructor
    · intro h
      choose y hy using fun i => (this i).1 (h i)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩ i
      exact (this i).2 ⟨y i, rfl⟩
  rw [← hk, Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_pi]

end gen

variable {p : ℕ} [hp : Fact p.Prime]

/-- coordinates of a power series modulo a distinguished polynomial -/
lemma coords (q : Polynomial ℤ_[p]) (hq : q.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    ∃ c : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] (Fin q.natDegree → ℤ_[p]), Function.Surjective c ∧
      ∀ x, c x = 0 ↔ ∃ y, x = (q : ℤ_[p]⟦X⟧) * y := by
  let e1 := hq.algEquivQuotient.symm.toLinearEquiv
  let e2 : (Polynomial ℤ_[p] ⧸ Ideal.span {q}) ≃ₗ[ℤ_[p]] (Fin q.natDegree → ℤ_[p]) :=
    (AdjoinRoot.powerBasisAux' hq.monic).equivFun
  let m : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(q : ℤ_[p]⟦X⟧)}) := (Ideal.Quotient.mkₐ ℤ_[p] _).toLinearMap
  refine ⟨(e1.trans e2).toLinearMap.comp m, ?_, ?_⟩
  · exact (e1.trans e2).surjective.comp Ideal.Quotient.mk_surjective
  · intro x
    show (e1.trans e2) (m x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    show Ideal.Quotient.mk _ x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact Iff.rfl

noncomputable def omP (p : ℕ) [Fact p.Prime] (n : ℕ) : Polynomial ℤ_[p] := (1 + Polynomial.X) ^ (p ^ n) - 1

lemma omP_coe (n : ℕ) : ((omP p n : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) = omega p n := by
  simp [omP, omega]

lemma pn_pos (n : ℕ) : 0 < p ^ n := pow_pos hp.out.pos n

lemma omP_lt (n : ℕ) : (1 : Polynomial ℤ_[p]).degree < ((1 + Polynomial.X : Polynomial ℤ_[p]) ^ (p ^ n)).degree := by
  have h : (1 + Polynomial.X : Polynomial ℤ_[p]) = Polynomial.X + Polynomial.C 1 := by rw [map_one]; ring
  rw [h, Polynomial.degree_pow, Polynomial.degree_X_add_C, Polynomial.degree_one]
  have := pn_pos (p := p) n
  rw [nsmul_one]
  exact_mod_cast this

lemma one_add_monic (n : ℕ) : ((1 + Polynomial.X : Polynomial ℤ_[p]) ^ (p ^ n)).Monic := by
  have h : (1 + Polynomial.X : Polynomial ℤ_[p]) = Polynomial.X + Polynomial.C 1 := by rw [map_one]; ring
  rw [h]; exact (Polynomial.monic_X_add_C 1).pow _

lemma omP_monic (n : ℕ) : (omP p n).Monic := (one_add_monic n).sub_of_left (omP_lt n)

lemma omP_deg (n : ℕ) : (omP p n).natDegree = p ^ n := by
  have h : (1 + Polynomial.X : Polynomial ℤ_[p]) = Polynomial.X + Polynomial.C 1 := by rw [map_one]; ring
  unfold omP
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · rw [h, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  · rw [h, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one, Polynomial.natDegree_one]
    exact pn_pos n

lemma omP_dist (n : ℕ) : (omP p n).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) where
  monic := omP_monic n
  mem := by
    intro i hi
    rw [omP_deg] at hi
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    unfold omP
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one]
    by_cases h0 : i = 0
    · simp [h0]
    · rw [if_neg (by omega), sub_zero]
      have := hp.out.dvd_choose_pow (n := n) (k := i) h0 hi.ne
      exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) this

lemma toZModPow_eq_zero (k : ℕ) (x : ℤ_[p]) : PadicInt.toZModPow k x = 0 ↔ (p : ℤ_[p]) ^ k ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma toZModPow_surj (k : ℕ) : Function.Surjective (PadicInt.toZModPow (p := p) k) := ZMod.ringHom_surjective _

lemma card_mu (m n : ℕ) :
    Nat.card (Level p (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m}) n) = p ^ (m * p ^ n) := by
  obtain ⟨c, hc, hk⟩ := coords (omP p n) (omP_dist n)
  let r : (Fin (omP p n).natDegree → ℤ_[p]) →+ (Fin (omP p n).natDegree → ZMod (p ^ m)) :=
    { toFun := fun f i => PadicInt.toZModPow m (f i)
      map_zero' := by funext i; simp
      map_add' := by intro f g; funext i; simp }
  have hr : Function.Surjective r := by
    intro y
    choose x hx using fun i => toZModPow_surj (p := p) m (y i)
    exact ⟨x, funext hx⟩
  have h := card_cyc (Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m}) (omega p n) (r.comp c.toAddMonoidHom) (hr.comp hc) ?_
  · rw [h, Nat.card_fun, Nat.card_zmod, Nat.card_fin, omP_deg, ← pow_mul]
  · intro x
    have hsm : ∀ y : ℤ_[p]⟦X⟧, (p : ℤ_[p]⟦X⟧) ^ m * y = ((p : ℤ_[p]) ^ m) • y := by
      intro y
      rw [PowerSeries.smul_eq_C_mul, map_pow, map_natCast]
    have h1 : (r.comp c.toAddMonoidHom) x = 0 ↔ ∀ i, (p : ℤ_[p]) ^ m ∣ c x i := by
      rw [funext_iff]
      exact forall_congr' fun i => toZModPow_eq_zero m (c x i)
    rw [h1]
    constructor
    · intro h
      choose d hd using h
      obtain ⟨y, hy⟩ := hc d
      have h2 : c (x - (p : ℤ_[p]⟦X⟧) ^ m * y) = 0 := by
        rw [hsm, map_sub, map_smul, hy, sub_eq_zero]
        funext i; exact hd i
      obtain ⟨b, hb⟩ := (hk _).1 h2
      rw [omP_coe] at hb
      refine ⟨b, Ideal.mem_span_singleton.2 ⟨y, ?_⟩⟩
      linear_combination hb
    · rintro ⟨b, hb⟩ i
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hb
      have h2 : c (x - (p : ℤ_[p]⟦X⟧) ^ m * y) = 0 := (hk _).2 ⟨b, by rw [omP_coe]; linear_combination hy⟩
      rw [hsm, map_sub, map_smul, sub_eq_zero] at h2
      exact ⟨c y i, by rw [h2]; rfl⟩

/-- evaluation at a point of the maximal ideal -/
lemma evalHom (a : ℤ_[p]) (ha : (p : ℤ_[p]) ∣ a) : ∃ ev : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p],
    ev X = a ∧ ∀ x, ev x = 0 ↔ x ∈ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)} := by
  have hd : (Polynomial.X - Polynomial.C a).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
    { monic := Polynomial.monic_X_sub_C a
      mem := by
        intro i hi
        rw [Polynomial.natDegree_X_sub_C] at hi
        have : i = 0 := by omega
        subst this
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
        simpa using ha }
  have hco : ((Polynomial.X - Polynomial.C a : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) = X - C a := by simp
  let e := hd.algEquivQuotient.symm.trans (Polynomial.quotientSpanXSubCAlgEquiv a)
  let ev : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p] := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℤ_[p] _)
  have hk : ∀ x, ev x = 0 ↔ x ∈ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)} := by
    intro x
    show e (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem, hco]
  refine ⟨ev, ?_, hk⟩
  have h1 := (hk (X - C a)).2 (Ideal.mem_span_singleton_self _)
  have h2 : (C a : ℤ_[p]⟦X⟧) = algebraMap ℤ_[p] _ a := rfl
  rw [map_sub, h2, AlgHom.commutes, sub_eq_zero] at h1
  exact h1

lemma val_omega (h2 : p ≠ 2) (a : ℤ_[p]) (ha : (p : ℤ_[p]) ∣ a) (ha0 : a ≠ 0) (n : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ (n + a.valuation) ∣ x ↔ ((1 + a) ^ (p ^ n) - 1) ∣ x := by
  have hpp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have h1 : emultiplicity (p : ℤ_[p]) a = a.valuation := by
    rw [emultiplicity_eq_coe]
    have hs := PadicInt.unitCoeff_spec ha0
    have hu := (PadicInt.unitCoeff ha0).isUnit
    constructor
    · exact ⟨_, hs.trans (mul_comm _ _)⟩
    · rintro ⟨d, hd⟩
      have h3 : (p : ℤ_[p]) ^ a.valuation * (PadicInt.unitCoeff ha0 : ℤ_[p]) = p ^ a.valuation * (p * d) := by
        rw [mul_comm, ← hs, ← mul_assoc, ← pow_succ]; exact hd
      have h4 := mul_left_cancel₀ (pow_ne_zero _ hpp.ne_zero) h3
      exact hpp.not_isUnit (isUnit_of_dvd_unit ⟨d, h4⟩ hu)
  have h3 := emultiplicity_pow_prime_pow_sub_pow_prime_pow (R := ℤ_[p]) (p := p) (x := 1 + a) (y := 1) hpp
    (hp.out.odd_of_ne_two h2) (by simpa using ha) (fun h => hpp.not_isUnit (isUnit_of_dvd_one ((dvd_add_left ha).1 h))) n
  rw [one_pow, add_sub_cancel_left, h1] at h3
  have h4 : emultiplicity (p : ℤ_[p]) ((1 + a) ^ p ^ n - 1) = ((n + a.valuation : ℕ) : ℕ∞) := by
    rw [h3, add_comm]; push_cast; rfl
  obtain ⟨⟨u, hu⟩, hnd⟩ := emultiplicity_eq_coe.1 h4
  have huu : IsUnit u := by
    by_contra h
    have : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal u).2 h
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    obtain ⟨d, rfl⟩ := this
    exact hnd ⟨d, by rw [hu, pow_succ]; ring⟩
  rw [hu]
  exact (huu.mul_right_dvd).symm

lemma card_lin (h2 : p ≠ 2) (a : ℤ_[p]) (ha : (p : ℤ_[p]) ∣ a) (ha0 : a ≠ 0) (n : ℕ) :
    Nat.card (Level p (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)}) n) = p ^ (n + a.valuation) := by
  obtain ⟨ev, hX, hk⟩ := evalHom a ha
  have hev : Function.Surjective ev := fun y => ⟨algebraMap _ _ y, by rw [AlgHom.commutes]; rfl⟩
  have hom : ev (omega p n) = (1 + a) ^ (p ^ n) - 1 := by
    unfold omega; rw [map_sub, map_pow, map_add, hX, map_one]
  have h := card_cyc (Ideal.span {(X - C a : ℤ_[p]⟦X⟧)}) (omega p n)
    ((PadicInt.toZModPow (p := p) (n + a.valuation)).toAddMonoidHom.comp ev.toRingHom.toAddMonoidHom)
    ((toZModPow_surj _).comp hev) ?_
  · rw [h, Nat.card_zmod]
  · intro x
    show PadicInt.toZModPow (n + a.valuation) (ev x) = 0 ↔ _
    rw [toZModPow_eq_zero, val_omega h2 a ha ha0]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨b, rfl⟩ := hev d
      exact ⟨b, (hk _).1 (by rw [map_sub, map_mul, hom, hd, sub_self])⟩
    · rintro ⟨b, hb⟩
      have := (hk _).2 hb
      rw [map_sub, map_mul, hom, sub_eq_zero] at this
      exact ⟨_, this⟩

lemma card_fin (n : ℕ) : Nat.card (Level p (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧), X}) n) = p := by
  have h := card_cyc (Ideal.span {(p : ℤ_[p]⟦X⟧), X}) (omega p n)
    ((PadicInt.toZModPow (p := p) 1).toAddMonoidHom.comp (constantCoeff (R := ℤ_[p])).toAddMonoidHom)
    ((toZModPow_surj _).comp (fun y => ⟨C y, by simp⟩)) ?_
  · rw [h, Nat.card_zmod, pow_one]
  · intro x
    show PadicInt.toZModPow 1 (constantCoeff x) = 0 ↔ _
    rw [toZModPow_eq_zero, pow_one]
    have hw : constantCoeff (omega p n) = 0 := by simp [omega]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨0, Ideal.mem_span_pair.2 ?_⟩
      have h1 : constantCoeff (x - C (constantCoeff x)) = 0 := by simp
      obtain ⟨y, hy⟩ := X_dvd_iff.2 h1
      refine ⟨C d, y, ?_⟩
      have h3 : (C (constantCoeff x) : ℤ_[p]⟦X⟧) = (p : ℤ_[p]⟦X⟧) * C d := by
        rw [hd, map_mul, map_natCast]
      linear_combination -hy - h3
    · rintro ⟨b, hb⟩
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hb
      have := congrArg constantCoeff huv
      simp [hw] at this
      exact ⟨constantCoeff u, by rw [← this]; ring⟩

lemma X_inj_mu (m : ℕ) (x : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧) ^ m}) (h : (X : ℤ_[p]⟦X⟧) • x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := h
  rw [smul_eq_mul] at hy
  have h1 : (X : ℤ_[p]⟦X⟧) ∣ (p : ℤ_[p]⟦X⟧) ^ m * y := ⟨x, hy.symm⟩
  rcases (X_prime (R := ℤ_[p])).dvd_or_dvd h1 with h2 | h2
  · exfalso
    have := X_dvd_iff.1 h2
    simp [hp.out.ne_zero] at this
  · obtain ⟨z, rfl⟩ := h2
    refine ⟨z, mul_left_cancel₀ (X_ne_zero (R := ℤ_[p])) ?_⟩
    rw [hy]; ring

lemma X_inj_lin (a : ℤ_[p]) (ha : (p : ℤ_[p]) ∣ a) (ha0 : a ≠ 0)
    (x : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X - C a : ℤ_[p]⟦X⟧)}) (h : (X : ℤ_[p]⟦X⟧) • x = 0) : x = 0 := by
  obtain ⟨ev, hX, hk⟩ := evalHom a ha
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hk, smul_eq_mul, map_mul, hX] at h
  rw [Submodule.Quotient.mk_eq_zero, ← hk]
  exact (mul_eq_zero.1 h).resolve_left ha0

lemma no_fin {M : Type} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (hi : ∀ x : M, (X : ℤ_[p]⟦X⟧) • x = 0 → x = 0)
    (N : Submodule ℤ_[p]⟦X⟧ M) (hN : Finite N) : N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hpow : ∀ (k : ℕ) (y : M), (X : ℤ_[p]⟦X⟧) ^ k • y = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro y h; simpa using h
    | succ k ih => intro y h; rw [pow_succ, mul_smul] at h; exact hi _ (ih _ h)
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(X : ℤ_[p]⟦X⟧) ^ k • x, N.smul_mem _ hx⟩ : N))
  have key : ∀ i j : ℕ, i < j → (X : ℤ_[p]⟦X⟧) ^ i • x = (X : ℤ_[p]⟦X⟧) ^ j • x → x = 0 := by
    intro i j hij h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h1 : (X : ℤ_[p]⟦X⟧) ^ i • ((1 - X ^ (k + 1) : ℤ_[p]⟦X⟧) • x) = 0 := by
      rw [smul_smul, mul_sub, mul_one, ← pow_add, sub_smul, ← add_assoc, ← h, sub_self]
    have h2 := hpow i _ h1
    have hu : IsUnit (1 - X ^ (k + 1) : ℤ_[p]⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    exact (hu.smul_eq_zero).1 h2
  have h' := congrArg Subtype.val h
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact key i j hl h'
  · exact key j i hl h'.symm

end ElemIwasawa

theorem OMA.solution : type_of% @OMA.S_mo_362045_c2.main := by
  intro p hp h2
  refine ⟨fun ι κ _ _ μ a ha => ⟨fun n => ?_, fun N hN => ElemIwasawa.no_fin ?_ N hN⟩, ElemIwasawa.card_fin⟩
  · have e1 := ElemIwasawa.card_prod (M := ∀ i, PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p]) ^ μ i})
      (N := ∀ j, PowerSeries ℤ_[p] ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C (a j) : PowerSeries ℤ_[p])})
      (OMA.S_mo_362045_c2.omega p n)
    refine e1.trans ?_
    rw [ElemIwasawa.card_pi, ElemIwasawa.card_pi]
    have e2 := fun i => ElemIwasawa.card_mu (p := p) (μ i) n
    have e3 := fun j => ElemIwasawa.card_lin (p := p) h2 (a j) (ha j).1 (ha j).2 n
    rw [Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_congr rfl fun j _ => e3 j,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, add_assoc]
  · rintro ⟨x, y⟩ h
    have h1 : ∀ i, x i = 0 := fun i => ElemIwasawa.X_inj_mu _ _ (congrFun (congrArg Prod.fst h) i)
    have h3 : ∀ j, y j = 0 := fun j =>
      ElemIwasawa.X_inj_lin _ (ha j).1 (ha j).2 _ (congrFun (congrArg Prod.snd h) j)
    exact Prod.ext (funext h1) (funext h3)
