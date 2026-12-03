import OMAStatements.S_mo_306788
import Mathlib

theorem OMA.aux306788 {R : Type*} [CommRing R] (A B : Ideal R) :
    let diagonal := (OMA.S_mo_306788.restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
        (OMA.S_mo_306788.restrictQuotient (inf_le_right : A ⊓ B ≤ B))
    let difference := (OMA.S_mo_306788.restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
        (-(OMA.S_mo_306788.restrictQuotient (le_sup_right : B ≤ A ⊔ B)))
    Function.Injective diagonal ∧ Function.Exact diagonal difference ∧
        Function.Surjective difference := by
  intro diagonal difference
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Quotient.inductionOn' with
    | h x =>
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      simp only [diagonal, AddMonoidHom.prod_apply, OMA.S_mo_306788.restrictQuotient,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Prod.fst_zero, Prod.snd_zero] at h1 h2
      change Ideal.Quotient.mk A x = 0 at h1
      change Ideal.Quotient.mk B x = 0 at h2
      rw [Ideal.Quotient.eq_zero_iff_mem] at h1 h2
      change Ideal.Quotient.mk _ x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨h1, h2⟩
  · intro p
    obtain ⟨p1, p2⟩ := p
    induction p1 using Quotient.inductionOn' with
    | h x =>
    induction p2 using Quotient.inductionOn' with
    | h y =>
    change ((Ideal.Quotient.mk (A ⊔ B) x) +
      -(Ideal.Quotient.mk (A ⊔ B) y) = 0) ↔ _
    rw [← sub_eq_add_neg, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      refine ⟨Ideal.Quotient.mk _ (x - a), ?_⟩
      ext
      · change Ideal.Quotient.mk A (x - a) = Ideal.Quotient.mk A x
        rw [Ideal.Quotient.eq]; simpa using A.neg_mem ha
      · change Ideal.Quotient.mk B (x - a) = Ideal.Quotient.mk B y
        rw [Ideal.Quotient.eq]
        have : x - a - y = b := by linear_combination -hab
        rw [this]; exact hb
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn' with
      | h z =>
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      change Ideal.Quotient.mk A z = Ideal.Quotient.mk A x at h1
      change Ideal.Quotient.mk B z = Ideal.Quotient.mk B y at h2
      rw [Ideal.Quotient.eq] at h1 h2
      have : x - y = -(z - x) + (z - y) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (A.neg_mem h1)) (Ideal.mem_sup_right h2)
  · intro q
    induction q using Quotient.inductionOn' with
    | h x =>
    refine ⟨(Ideal.Quotient.mk _ x, 0), ?_⟩
    change Ideal.Quotient.mk (A ⊔ B) x +
      -(Ideal.Quotient.mk (A ⊔ B) 0) = _
    rw [map_zero, neg_zero, add_zero]
    rfl

open AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  exact OMA.aux306788 _ _

