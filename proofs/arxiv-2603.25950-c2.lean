import OMAStatements.S_arxiv_2603_25950_c2
import Mathlib

namespace W19E
open OMA.S_arxiv_2603_25950_c2 Classical

variable {ρ : Ordinal.{0} → Ordinal.{0}} {K : Finset Ordinal.{0}}

/-- Inside the window, predecessor steps do not increase the ordinal. -/
lemma anc_le (hK : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) {a b : Ordinal.{0}} (h : Anc ρ a b) :
    b ∈ K → a ≤ b := by
  induction h with
  | refl => exact fun _ => le_rfl
  | tail _ hs ih =>
    intro hc
    obtain ⟨h0, rfl⟩ := hs
    exact (ih (hK _ hc h0).2).trans (hK _ hc h0).1.le

/-- The combination of stars, at a nonzero point of the window. -/
lemma comb_ne (hK : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) (c : K → ZMod 2) (ζ : K) (h0 : (ζ : Ordinal.{0}) ≠ 0) :
    (∑ η : K, c η • starVec ρ K η) ζ = c ζ + c ⟨ρ ζ, (hK ζ ζ.2 h0).2⟩ := by
  have hlt := (hK ζ ζ.2 h0).1
  have h : ∀ η : K, (c η • starVec ρ K η) ζ =
      (if ζ = η then c η else 0) + (if (⟨ρ ζ, (hK ζ ζ.2 h0).2⟩ : K) = η then c η else 0) := by
    intro η
    have e : IsPred ρ η ζ ↔ (⟨ρ ζ, (hK ζ ζ.2 h0).2⟩ : K) = η := by
      rw [Subtype.ext_iff]; exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
    simp only [Pi.smul_apply, starVec, e, smul_eq_mul]
    by_cases h1 : ζ = η
    · subst h1
      have h2 : (⟨ρ ζ, (hK ζ ζ.2 h0).2⟩ : K) ≠ ζ := fun h => hlt.ne (congrArg Subtype.val h)
      simp [h2]
    · simp [h1]
  rw [Finset.sum_apply, Finset.sum_congr rfl fun η _ => h η, Finset.sum_add_distrib]
  simp

/-- The combination of stars, at zero. -/
lemma comb_zero (c : K → ZMod 2) (ζ : K) (h0 : (ζ : Ordinal.{0}) = 0) :
    (∑ η : K, c η • starVec ρ K η) ζ = c ζ := by
  have h : ∀ η : K, (c η • starVec ρ K η) ζ = if ζ = η then c η else 0 := by
    intro η
    have e : ¬ IsPred ρ η ζ := fun h => h.1 h0
    simp [starVec, e]
  rw [Finset.sum_apply, Finset.sum_congr rfl fun η _ => h η]
  simp

/-- The ancestor sum satisfies the recursion along `ρ`. -/
lemma anc_ne (hK : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) (x : K → ZMod 2) (ζ : K) (h0 : (ζ : Ordinal.{0}) ≠ 0) :
    (∑ ξ : K, if Anc ρ ξ ζ then x ξ else 0) = x ζ + ∑ ξ : K, if Anc ρ ξ (ρ ζ) then x ξ else 0 := by
  have hlt := hK ζ ζ.2 h0
  have h : ∀ ξ : K, (if Anc ρ ξ ζ then x ξ else 0) =
      (if ζ = ξ then x ξ else 0) + (if Anc ρ ξ (ρ ζ) then x ξ else 0) := by
    intro ξ
    have e : Anc ρ ξ ζ ↔ ζ = ξ ∨ Anc ρ ξ (ρ ζ) := by
      rw [Subtype.ext_iff]
      refine (Relation.ReflTransGen.cases_tail_iff _ _ _).trans (or_congr Iff.rfl ?_)
      constructor
      · rintro ⟨b, hb, -, rfl⟩; exact hb
      · exact fun h => ⟨_, h, h0, rfl⟩
    by_cases h1 : ζ = ξ
    · subst h1
      have h2 : ¬ Anc ρ ζ (ρ ζ) := fun h => absurd (anc_le hK h hlt.2) (not_le.mpr hlt.1)
      simp [e, h2]
    · simp [e, h1]
  rw [Finset.sum_congr rfl fun ξ _ => h ξ, Finset.sum_add_distrib]
  simp

lemma anc_zero (x : K → ZMod 2) (ζ : K) (h0 : (ζ : Ordinal.{0}) = 0) :
    (∑ ξ : K, if Anc ρ ξ ζ then x ξ else 0) = x ζ := by
  have h : ∀ ξ : K, (if Anc ρ ξ ζ then x ξ else 0) = if ζ = ξ then x ξ else 0 := by
    intro ξ
    have e : Anc ρ ξ ζ ↔ ζ = ξ := by
      rw [Subtype.ext_iff]
      refine (Relation.ReflTransGen.cases_tail_iff _ _ _).trans (or_iff_left ?_)
      rintro ⟨b, -, hb, -⟩; exact hb h0
    simp [e]
  rw [Finset.sum_congr rfl fun ξ _ => h ξ]
  simp

/-- The coefficients of the expansion in stars. -/
lemma coeff (hK : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) (x c : K → ZMod 2) :
    x = ∑ η : K, c η • starVec ρ K η ↔ ∀ η : K, c η = ∑ ξ : K, if Anc ρ ξ η then x ξ else 0 := by
  constructor
  · intro hx η
    obtain ⟨η, hη⟩ := η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      by_cases h0 : η = 0
      · rw [anc_zero x ⟨η, hη⟩ h0, hx, comb_zero c ⟨η, hη⟩ h0]
      · have h := ih (ρ η) (hK η hη h0).1 (hK η hη h0).2
        rw [anc_ne hK x ⟨η, hη⟩ h0]
        have h' : x ⟨η, hη⟩ = c ⟨η, hη⟩ + c ⟨ρ η, (hK η hη h0).2⟩ := by
          conv_lhs => rw [hx]
          exact comb_ne hK c ⟨η, hη⟩ h0
        simp only at h ⊢
        rw [← h, h', add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro hc
    funext ζ
    by_cases h0 : (ζ : Ordinal.{0}) = 0
    · rw [comb_zero c ζ h0, hc, anc_zero x ζ h0]
    · rw [comb_ne hK c ζ h0, hc ζ, hc ⟨ρ ζ, _⟩, anc_ne hK x ζ h0, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]

/-- The fibres of an invariant quotient are the cosets of a subspace. -/
lemma dyadic (V Q X : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] [AddTorsor V Q] (π : Q → X)
    (hs : Function.Surjective π) (hπ : ∀ (q q' : Q) (v : V), π q = π q' → π (v +ᵥ q) = π (v +ᵥ q')) :
    ∃ W : Submodule (ZMod 2) V, (∀ q q' : Q, π q = π q' ↔ q -ᵥ q' ∈ W) ∧
      Nat.card X = 2 ^ Module.finrank (ZMod 2) (V ⧸ W) := by
  let H : AddSubgroup V :=
    { carrier := {v | ∀ q : Q, π (v +ᵥ q) = π q}
      zero_mem' := fun q => by rw [zero_vadd]
      add_mem' := fun {a b} ha hb q => by rw [add_vadd, ha, hb]
      neg_mem' := fun {a} ha q => by rw [← ha (-a +ᵥ q), vadd_vadd, add_neg_cancel, zero_vadd] }
  let W : Submodule (ZMod 2) V := AddSubgroup.toZModSubmodule 2 H
  have hW : ∀ v : V, v ∈ W ↔ ∀ q : Q, π (v +ᵥ q) = π q := fun v => Iff.rfl
  have hfib : ∀ q q' : Q, π q = π q' ↔ q -ᵥ q' ∈ W := by
    intro q q'
    rw [hW]
    constructor
    · intro h r
      have e1 : (q -ᵥ q') +ᵥ r = (r -ᵥ q') +ᵥ q := by
        rw [← vsub_eq_zero_iff_eq (G := V), vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, ← vsub_sub_vsub_cancel_right r q q']
        abel
      rw [e1, hπ q q' _ h, vsub_vadd]
    · intro h
      have := h q'
      rwa [vsub_vadd] at this
  refine ⟨W, hfib, ?_⟩
  obtain ⟨q₀⟩ := (inferInstance : Nonempty Q)
  have hrel : ∀ v w : V, π (v +ᵥ q₀) = π (w +ᵥ q₀) ↔ v - w ∈ W := fun v w => by
    rw [hfib, vadd_vsub_vadd_cancel_right]
  let f : V ⧸ W → X := fun z => Quotient.liftOn' z (fun v => π (v +ᵥ q₀)) fun v w h =>
    (hrel v w).mpr ((Submodule.quotientRel_def W).mp h)
  have hf : Function.Bijective f := by
    constructor
    · intro z w
      induction z using Submodule.Quotient.induction_on with | _ v
      induction w using Submodule.Quotient.induction_on with | _ w
      intro h
      exact (Submodule.Quotient.eq W).mpr ((hrel v w).mp h)
    · intro y
      obtain ⟨q, rfl⟩ := hs y
      exact ⟨Submodule.Quotient.mk (q -ᵥ q₀), by show π ((q -ᵥ q₀) +ᵥ q₀) = π q; rw [vsub_vadd]⟩
  rw [← Nat.card_eq_of_bijective f hf, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

end W19E

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_25950_c2.main :=
  ⟨fun _ _ hK => W19E.coeff hK, W19E.dyadic⟩
