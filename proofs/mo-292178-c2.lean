import OMAStatements.S_mo_292178_c2

open Polynomial AlgebraicGeometry CategoryTheory OMA.S_mo_292178_c2

namespace PlaneHilb

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

private lemma series_inj (m : ℕ) : Function.Injective (series (R := R) m) := by
  have co (v : Fin m → R) (i : Fin m) : (series m v).coeff i.val = v i := by
    simp [series, finsetSum_coeff, Fin.val_inj]
  intro v w h
  funext i
  rw [← co v i, h, co]

private lemma binary_inj (n : ℕ) : Function.Injective (binary (R := R) n) := by
  intro v w h
  funext i
  have hh := congrFun (series_inj (R := Polynomial R) (n + 1) h) i
  simpa [coeff_monomial] using congrArg (fun p => coeff p (n - i.val)) hh

private lemma form_inj (n m : ℕ) : Function.Injective (form (R := R) n m) := by
  intro v w h
  funext ⟨i, j⟩
  have h₁ := congrFun (series_inj m h) i
  exact congrFun (binary_inj _ h₁) j

private lemma linear_lt (hd : 2 ≤ d) (v : Params d → R) : (linearForm d v).degree < d :=
  (degree_sum_fin_lt _).trans_le (WithBot.coe_le_coe.mpr hd)

private lemma tail_lt (v : Params d → R) : (tailForm d v).degree < d :=
  degree_sum_fin_lt _

private lemma curve_monic (v : Params d → R) : (curveEq d v).Monic :=
  monic_X_pow_sub (tail_lt v)

private lemma curve_deg [Nontrivial R] (v : Params d → R) : (curveEq d v).degree = d := by
  unfold curveEq
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact tail_lt v

private lemma x_mem (v : Params d → R) : planeEq d v ∈ equations d v :=
  Ideal.subset_span (Set.mem_insert _ _)

private lemma y_mem (v : Params d → R) : C (curveEq d v) ∈ equations d v :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- Evaluation at the plane equation, followed by reduction modulo the
monic equation, detects all relations on the remaining coordinates. -/
private lemma on_chart (v : Params d → R) : OnChart d (equations d v) := by
  refine ⟨⟨v, le_rfl⟩, ?_⟩
  intro q hdeg hq
  nontriviality R
  have hle : equations d v ≤ Ideal.comap (evalRingHom (linearForm d v))
      (Ideal.span {curveEq d v}) := by
    apply Ideal.span_le.mpr
    intro p hp
    change (evalRingHom (linearForm d v)) p ∈ Ideal.span {curveEq d v}
    apply Ideal.mem_span_singleton.mpr
    rw [coe_evalRingHom]
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · simp [planeEq]
    · rw [Set.mem_singleton_iff.mp hp, eval_C]
  have dvd : curveEq d v ∣ q := by
    have hm := hle hq
    apply Ideal.mem_span_singleton.mp
    rw [Ideal.mem_comap, coe_evalRingHom, eval_C] at hm
    exact hm
  by_contra hn
  exact (curve_monic v).not_dvd_of_degree_lt hn ((curve_deg v).symm ▸ hdeg) dvd

private lemma equations_inj (hd : 2 ≤ d) : Function.Injective (equations (R := R) d) := by
  intro v w h
  have hx := x_mem w
  have hy := y_mem w
  rw [← h] at hx hy
  have h₁ : linearForm d v = linearForm d w := by
    apply sub_eq_zero.mp
    apply (on_chart v).2 _ ((degree_sub_le _ _).trans_lt (max_lt (linear_lt hd v) (linear_lt hd w)))
    simpa only [planeEq, sub_sub_sub_cancel_left, _root_.map_sub] using
      (equations d v).sub_mem hx (x_mem v)
  have h₂ : tailForm d v = tailForm d w := by
    apply sub_eq_zero.mp
    apply (on_chart v).2 _ ((degree_sub_le _ _).trans_lt (max_lt (tail_lt v) (tail_lt w)))
    simpa only [curveEq, ← _root_.map_sub, sub_sub_sub_cancel_left] using
      (equations d v).sub_mem hy (y_mem v)
  funext i
  cases i with
  | inl a => exact congrFun (form_inj 1 2 h₁) a
  | inr a => exact congrFun (form_inj d d h₂) a

private lemma remainder_mem (v : Params d → R) (p : Ambient R) :
    ∃ q : Ternary R, q.degree < d ∧ p - C q ∈ equations d v := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    refine ⟨0, by simp, ?_⟩
    rw [Subsingleton.elim (p - C (0 : Ternary R)) 0]
    exact (equations d v).zero_mem
  | inr h =>
    let r := p.eval (linearForm d v)
    let q := r %ₘ curveEq d v
    refine ⟨q, (degree_modByMonic_lt r (curve_monic v)).trans_eq (curve_deg v), ?_⟩
    have hx : p - C r ∈ equations d v :=
      (equations d v).mem_of_dvd X_sub_C_dvd_sub_C_eval (x_mem v)
    have hy : C (q - r) ∈ equations d v :=
      (equations d v).mem_of_dvd (_root_.map_dvd C (dvd_modByMonic_sub r (curveEq d v))) (y_mem v)
    rw [_root_.map_sub] at hy
    simpa only [sub_sub_sub_cancel_right] using (equations d v).sub_mem hx hy

private lemma normal {I : Ideal (Ambient R)} (h : OnChart d I) (p : Ambient R) :
    ∃! q : Ternary R, q.degree < d ∧ p - C q ∈ I := by
  obtain ⟨v, hv⟩ := h.1
  obtain ⟨q, hq, hp⟩ := remainder_mem v p
  refine ⟨q, ⟨hq, hv hp⟩, ?_⟩
  rintro r ⟨hr, hm⟩
  apply sub_eq_zero.mp
  apply h.2 _ ((degree_sub_le _ _).trans_lt (max_lt hr hq))
  simpa only [sub_sub_sub_cancel_left, _root_.map_sub] using I.sub_mem (hv hp) hm

private lemma eq_span {I : Ideal (Ambient R)} (h : OnChart d I) :
    ∃ v : Params d → R, equations d v = I := by
  obtain ⟨v, hv⟩ := h.1
  refine ⟨v, le_antisymm hv ?_⟩
  intro p hp
  obtain ⟨q, hq, hm⟩ := remainder_mem v p
  have hz := h.2 q hq ((I.sub_mem_iff_right hp).mp (hv hm))
  simpa [hz] using hm

private lemma binary_map (f : R →+* S) (n : ℕ) (v : Fin (n+1) → R) :
    binaryMap f (binary n v) = binary n (f ∘ v) := by
  change (series (n+1) (fun i => monomial (n-i.val) (v i))).map (mapRingHom f) =
    series (n+1) (fun i => monomial (n-i.val) (f (v i)))
  simp only [series, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, coe_mapRingHom, Polynomial.map_monomial]

private lemma extend_eq (v : Params d → R) (f : R →+* S) :
    extend f (equations d v) = equations d (f ∘ v) := by
  simp only [extend, equations, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    planeEq, curveEq, linearForm, tailForm, form, series, coe_mapRingHom, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_mul, binary_map, Function.comp_def]

private lemma model (k : Type) [Field k] (hd : 2 ≤ d) :
    Represents k d (MvPolynomial (Params d) k) (equations d MvPolynomial.X) := by
  refine ⟨on_chart _, ?_⟩
  intro B _ _
  constructor
  · intro f
    rw [extend_eq]
    exact on_chart _
  intro I hI
  obtain ⟨v, rfl⟩ := eq_span hI
  refine ⟨MvPolynomial.aeval v, ?_, ?_⟩
  · dsimp only
    rw [extend_eq]
    congr 1
    funext i
    exact MvPolynomial.aeval_X v i
  intro g hg
  rw [extend_eq] at hg
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X]
  exact congrFun (equations_inj hd hg) i

/-- The universal ideal yields a retraction, so this applies to any affine
representative of the chart, without choosing parameters on it. -/
private lemma reduced {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]
    {J : Ideal (Ambient A)} (h : Represents k d A J)
    (hp : Represents k d (MvPolynomial (Params d) k) (equations d MvPolynomial.X)) :
    _root_.IsReduced A := by
  obtain ⟨f, hf, _⟩ := (h.2 _).2 _ hp.1
  obtain ⟨g, hg, _⟩ := (hp.2 _).2 _ h.1
  have bcomp : (binaryMap g.toRingHom).comp (binaryMap f.toRingHom) =
      binaryMap (g.comp f).toRingHom := by
    exact (mapRingHom_comp (mapRingHom g.toRingHom) (mapRingHom f.toRingHom)).trans
      (congrArg (fun u : A[X] →+* A[X] => mapRingHom u)
        (mapRingHom_comp g.toRingHom f.toRingHom))
  have bid : binaryMap (RingHom.id A) = RingHom.id (Binary A) := by
    unfold binaryMap
    rw [mapRingHom_id, mapRingHom_id]
    rfl
  have hs : g.comp f = AlgHom.id k A := by
    apply ((h.2 A).2 J h.1).unique
    · rw [← hf] at hg
      unfold extend at hg
      rw [Ideal.map_map, mapRingHom_comp, mapRingHom_comp, bcomp] at hg
      exact hg
    · change extend (RingHom.id A) J = J
      simp only [extend, bid, mapRingHom_id, Ideal.map_id]
  apply isReduced_of_injective f
  intro a b hab
  have hg' : (g.comp f) a = (g.comp f) b := congrArg g hab
  rw [hs] at hg'
  exact hg'

private lemma hilbert_count (hd : 2 ≤ d) (n : ℕ) (hn : d ≤ n) :
    (Fintype.card (Terms n d) : ℤ) =
      (d : ℤ) * n + 1 - (((d - 1) * (d - 2) / 2 : ℕ) : ℤ) := by
  have hc : (Fintype.card (Terms n d) : ℤ) =
      ∑ i ∈ Finset.range d, ((n : ℤ) + 1 - i) := by
    unfold Terms
    rw [Fintype.card_sigma, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_sub (i.isLt.le.trans hn)]
    ring
  rw [hc]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  have he : 2 + m = m + 1 + 1 := by omega
  rw [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Nat.cast_sum, Finset.sum_range_succ, Finset.sum_range_id]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [show m + 1 + 1 - 2 = m by omega]
  ring

end PlaneHilb

theorem OMA.solution : type_of% @OMA.S_mo_292178_c2.main := by
  intro k _ d hd
  have hp := PlaneHilb.model k hd
  refine ⟨PlaneHilb.hilbert_count hd, fun R _ I h => PlaneHilb.normal h,
    hp, ?_⟩
  intro A _ _ J h U H j _ Z η hη hmeet
  have hA : _root_.IsReduced A := PlaneHilb.reduced h hp
  have hηU : η ∈ Set.range j := (hη.mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr hmeet
  obtain ⟨x, rfl⟩ := hηU
  have hx := isReduced_stalk_of_isReduced U.toScheme x
  exact isReduced_of_injective (j.stalkMap x).hom
    (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).1

