import OMAStatements.S_mo_252952
import Mathlib

namespace OMA.S_mo_252952.Sol

open OMA.S_mo_252952

open scoped Classical in
theorem cond_iff {V : Type} [Fintype V] (k r : ℕ) (E : Finset (Sym2 V))
    (g : E → (Fin r → Fin k)) :
    (∑ e : E, edgeExponent k r e.val (g e) = quota (V := V) k r) ↔
      (Regular E k ∧ ∀ v a b, incidentCount E (fun e => g e a = b) v = 2) := by
  rw [Finsupp.ext_iff]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v a b => ?_⟩
    · have := h (v, Sum.inl ())
      simpa [edgeExponent, quota, Finsupp.finsetSum_apply, incidentCount] using this
    · have := h (v, Sum.inr (a, b))
      simpa [edgeExponent, quota, Finsupp.finsetSum_apply, incidentCount] using this
  · rintro ⟨h1, h2⟩ ⟨v, i⟩
    rcases i with u | ⟨a, b⟩
    · have := h1 v
      simpa [edgeExponent, quota, Finsupp.finsetSum_apply, incidentCount] using this
    · have := h2 v a b
      simpa [edgeExponent, quota, Finsupp.finsetSum_apply, incidentCount] using this


open scoped Classical in
theorem coeff_eq {V : Type} [Fintype V] (k r : ℕ) (E : Finset (Sym2 V)) :
    MvPolynomial.coeff (quota (V := V) k r) (∏ e ∈ E, edgePolynomial k r e) =
      Nat.card {g : E → (Fin r → Fin k) //
        Regular E k ∧ ∀ v a b, incidentCount E (fun e => g e a = b) v = 2} := by
  rw [← Finset.prod_coe_sort]
  unfold edgePolynomial
  rw [Fintype.prod_sum]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Nat.cast_id]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact cond_iff k r E g


theorem reg_of_coloring {V : Type} (k : ℕ) (E : Finset (Sym2 V)) (c : Coloring E k) :
    Regular E k := by
  intro v
  have h1 : ∀ e : E, degreeContribution (v ∈ e.val ∧ True) =
      ∑ b : Fin k, degreeContribution (v ∈ e.val ∧ c.val e = b) := by
    intro e
    unfold degreeContribution
    by_cases hv : v ∈ e.val
    · simp [hv]
    · simp [hv]
  unfold incidentCount
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_comm]
  have h2 : ∀ b : Fin k, ∑ e : E, degreeContribution (v ∈ e.val ∧ c.val e = b) = 2 :=
    fun b => c.property v b
  rw [Finset.sum_congr rfl (fun b _ => h2 b)]
  simp [mul_comm]

open scoped Classical in
theorem card_g {V : Type} [Fintype V] (k r : ℕ) (E : Finset (Sym2 V)) :
    Nat.card {g : E → (Fin r → Fin k) //
        Regular E k ∧ ∀ v a b, incidentCount E (fun e => g e a = b) v = 2} =
      if Regular E k then Nat.card (Coloring E k) ^ r else 0 := by
  split_ifs with hE
  · have hf : Nat.card (Coloring E k) ^ r = Nat.card (Fin r → Coloring E k) := by
      rw [Nat.card_fun, Nat.card_fin]
    rw [hf]
    apply Nat.card_congr
    exact
      { toFun := fun g a => ⟨fun e => g.val e a, fun v i => g.property.2 v a i⟩
        invFun := fun h => ⟨fun e a => (h a).val e, hE, fun v a b => (h a).property v b⟩
        left_inv := fun g => rfl
        right_inv := fun h => rfl }
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨g, hg, -⟩
    exact hE hg


theorem card_coloring {V : Type} (k : ℕ) (E : Finset (Sym2 V)) :
    Nat.card (Coloring E k) = labelings V k * factorizationCount E k := by
  unfold labelings factorizationCount
  by_cases hV : Nonempty V
  · rw [if_pos hV]
    obtain ⟨v⟩ := hV
    have hfree : ∀ c : Coloring E k, MulAction.stabilizer (Equiv.Perm (Fin k)) c = ⊥ := by
      intro c
      rw [Subgroup.eq_bot_iff_forall]
      intro σ hσ
      rw [MulAction.mem_stabilizer_iff] at hσ
      ext i
      have h2 := c.property v i
      have hne : (∑ e : E, degreeContribution (v ∈ e.val ∧ c.val e = i)) ≠ 0 := by
        unfold incidentCount at h2; rw [h2]; norm_num
      obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hce : c.val e = i := by
        unfold degreeContribution at he
        by_contra hc
        apply he
        rw [if_neg]
        exact fun h => hc h.2
      have := congrArg (fun d : Coloring E k => d.val e) hσ
      change σ (c.val e) = c.val e at this
      rw [hce] at this
      exact congrArg Fin.val this
    haveI : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k)) :=
      Fintype.ofFinite _
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer
      (Equiv.Perm (Fin k)) (Coloring E k)), Nat.card_sigma]
    have : ∀ ω : MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k),
        Nat.card (Equiv.Perm (Fin k) ⧸ MulAction.stabilizer (Equiv.Perm (Fin k)) ω.out) =
          k.factorial := by
      intro ω
      rw [← Subgroup.index_eq_card, hfree, Subgroup.index_bot, Nat.card_perm, Nat.card_fin]
    rw [Finset.sum_congr rfl (fun ω _ => this ω), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
  · rw [if_neg hV, one_mul]
    have hE : IsEmpty E := by
      constructor
      intro e
      obtain ⟨e, -⟩ := e
      induction e using Sym2.ind with
      | h x y => exact hV ⟨x⟩
    have c0 : Coloring E k := ⟨fun e => (hE.false e).elim, fun v => (hV ⟨v⟩).elim⟩
    have hsub : Subsingleton (Coloring E k) := by
      constructor
      intro a b
      apply Subtype.ext
      funext e
      exact (hE.false e).elim
    haveI : Unique (Coloring E k) := uniqueOfSubsingleton c0
    haveI : Unique (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Coloring E k)) :=
      { default := Quotient.mk'' c0
        uniq := fun q => by
          induction q using Quotient.inductionOn' with
          | h a => exact congrArg _ (Subsingleton.elim a c0) }
    rw [Nat.card_unique, Nat.card_unique]


theorem labelings_pos (V : Type) (k : ℕ) : 0 < labelings V k := by
  unfold labelings
  split_ifs
  · exact Nat.factorial_pos k
  · exact one_pos

open scoped Classical in
theorem term_eq {V : Type} [Fintype V] (k r : ℕ) (E : Finset (Sym2 V)) :
    MvPolynomial.coeff (quota (V := V) k r) (∏ e ∈ E, edgePolynomial k r e) =
      if Regular E k then (labelings V k * factorizationCount E k) ^ r else 0 := by
  rw [coeff_eq, card_g, card_coloring]

end OMA.S_mo_252952.Sol

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_252952.main := by
  intro V _ k
  constructor
  · intro G _
    have h := OMA.S_mo_252952.Sol.term_eq (V := V) k 1 G.edgeFinset
    have h2 : (if OMA.S_mo_252952.Regular G.edgeFinset k then
        (OMA.S_mo_252952.labelings V k * OMA.S_mo_252952.factorizationCount G.edgeFinset k) ^ 1
        else 0) =
        OMA.S_mo_252952.labelings V k * OMA.S_mo_252952.factorizationCount G.edgeFinset k := by
      split_ifs with hr
      · exact pow_one _
      · rw [← OMA.S_mo_252952.Sol.card_coloring]
        symm
        rw [Nat.card_eq_zero]
        left
        constructor
        intro c
        exact hr (OMA.S_mo_252952.Sol.reg_of_coloring k _ c)
    rw [h, h2, Nat.mul_div_cancel_left _ (OMA.S_mo_252952.Sol.labelings_pos V k)]
  · intro r
    rw [Finset.prod_add_one, MvPolynomial.coeff_sum]
    simp_rw [OMA.S_mo_252952.Sol.term_eq]
    rw [← Finset.sum_filter]
    unfold OMA.S_mo_252952.regularEdgeSets
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, Nat.mul_div_cancel_left _
      (pow_pos (OMA.S_mo_252952.Sol.labelings_pos V k) r)]
