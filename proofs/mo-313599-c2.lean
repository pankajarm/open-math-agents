import OMAStatements.S_mo_313599_c2
import Mathlib

namespace TorusProof
open OMA.S_mo_313599_c2

variable {G : Type} [Group G]

lemma mem_torus {t : G × G} : t ∈ torusHoms G ↔ t.1 * t.2 * t.1⁻¹ = t.2 := by
  change t.1 * t.2 * t.1⁻¹ * t.2⁻¹ = 1 ↔ _
  exact mul_inv_eq_one

/-- Conjugation on the elements with a conjugation invariant property. -/
abbrev conjOn (P : G → Prop) (hP : ∀ a x, P x → P (a * x * a⁻¹)) : MulAction G {x // P x} where
  smul a x := ⟨a * x.1 * a⁻¹, hP a x.1 x.2⟩
  one_smul x := Subtype.ext (show 1 * x.1 * 1⁻¹ = x.1 by simp)
  mul_smul a b x := Subtype.ext (show a * b * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹ by
    rw [mul_inv_rev]; simp only [mul_assoc])

/-- Burnside's lemma for commuting pairs whose second entry has an invariant property. -/
lemma count [Finite G] (P : G → Prop) (hP : ∀ a x, P x → P (a * x * a⁻¹)) :
    {t ∈ torusHoms G | P t.2}.ncard = Nat.card G * {c : ConjClasses G | ∃ x, P x ∧ ConjClasses.mk x = c}.ncard := by
  classical
  have : Fintype G := Fintype.ofFinite G
  letI := conjOn P hP
  have hsm : ∀ (a : G) (x : {x // P x}), (a • x).1 = a * x.1 * a⁻¹ := fun _ _ => rfl
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G {x // P x}
  rw [← Fintype.card_sigma] at hB
  have h1 : {t ∈ torusHoms G | P t.2}.ncard = Fintype.card ((a : G) × MulAction.fixedBy {x // P x} a) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective (fun t => ⟨t.1.1, ⟨⟨t.1.2, t.2.2⟩, ?_⟩⟩) ⟨?_, ?_⟩
    · exact Subtype.ext (mem_torus.1 t.2.1)
    · rintro ⟨⟨a, x⟩, h⟩ ⟨⟨b, y⟩, h'⟩ e
      have e1 : a = b := congrArg (fun s => s.1) e
      have e2 : x = y := congrArg (fun s : (a : G) × MulAction.fixedBy {x // P x} a => s.2.1.1) e
      subst e1 e2
      rfl
    · rintro ⟨a, ⟨⟨x, hx⟩, h⟩⟩
      exact ⟨⟨(a, x), mem_torus.2 (congrArg Subtype.val h), hx⟩, rfl⟩
  have h2 : {c : ConjClasses G | ∃ x, P x ∧ ConjClasses.mk x = c}.ncard =
      Fintype.card (Quotient (MulAction.orbitRel G {x // P x})) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    symm
    refine Nat.card_eq_of_bijective (fun q => Quotient.lift (s := MulAction.orbitRel G {x // P x})
      (fun x => (⟨ConjClasses.mk x.1, x.1, x.2, rfl⟩ : {c : ConjClasses G | ∃ x, P x ∧ ConjClasses.mk x = c})) ?_ q)
      ⟨?_, ?_⟩
    · rintro x y ⟨a, ha⟩
      apply Subtype.ext
      refine ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨a⁻¹, ?_⟩)
      have h3 : a * y.1 * a⁻¹ = x.1 := congrArg Subtype.val ha
      change a⁻¹ * x.1 * a⁻¹⁻¹ = y.1
      rw [← h3]; group
    · intro q r
      induction q using Quotient.inductionOn
      induction r using Quotient.inductionOn
      rename_i x y
      intro e
      have e1 : ConjClasses.mk x.1 = ConjClasses.mk y.1 := congrArg Subtype.val e
      obtain ⟨a, ha⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e1.symm)
      exact Quotient.sound ⟨a, Subtype.ext ha⟩
    · rintro ⟨c, x, hx, rfl⟩
      exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
  rw [h1, h2, hB, Nat.card_eq_fintype_card, mul_comm]

lemma regular_conj (p : ℕ) (a x : G) (hx : IsPRegular p x) : IsPRegular p (a * x * a⁻¹) := by
  unfold IsPRegular at *
  have h : orderOf (a * x * a⁻¹) = orderOf x := by
    have := orderOf_injective (MulAut.conj a).toMonoidHom (MulAut.conj a).injective x
    simpa using this
  rwa [h]

lemma all_count [Finite G] : (torusHoms G).ncard = Nat.card G * Nat.card (ConjClasses G) := by
  have h := count (G := G) (fun _ => True) (fun _ _ _ => trivial)
  have h1 : {t ∈ torusHoms G | True} = torusHoms G := by ext t; simp
  have h2 : {c : ConjClasses G | ∃ x, True ∧ ConjClasses.mk x = c} = Set.univ := by
    ext c
    simp only [true_and, Set.mem_univ, iff_true]
    exact ConjClasses.exists_rep c
  rw [h1, h2, Set.ncard_univ] at h
  exact h

lemma equal_iff [Finite G] (p : ℕ) [Fact p.Prime] :
    {t ∈ torusHoms G | IsPRegular p t.2}.ncard = (torusHoms G).ncard ↔ ¬ p ∣ Nat.card G := by
  constructor
  · intro h hp
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hp
    refine absurd h (Set.ncard_lt_ncard ?_ (Set.toFinite _)).ne
    rw [Set.ssubset_iff_of_subset (fun t ht => ht.1)]
    refine ⟨(1, y), mem_torus.2 (by simp), fun h1 => h1.2 ?_⟩
    change p ∣ orderOf y
    rw [hy]
  · intro hp
    congr 1
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, fun h1 => hp (h1.trans (orderOf_dvd_natCard _))⟩⟩

end TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_313599_c2.main := fun p _ _ _ _ =>
  ⟨TorusProof.count _ (TorusProof.regular_conj p), TorusProof.all_count, TorusProof.equal_iff p⟩
