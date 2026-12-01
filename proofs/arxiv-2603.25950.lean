import OMAStatements.S_arxiv_2603_25950
import Mathlib

namespace W220A
open OMA.S_arxiv_2603_25950

theorem part1 (ρ : Ordinal.{0} → Ordinal.{0}) (K : Finset Ordinal.{0})
    (hρ : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) :
    Submodule.span (ZMod 2) (Set.range (starVec ρ K)) = ⊤ := by
  classical
  set S := Submodule.span (ZMod 2) (Set.range (starVec ρ K)) with hS
  have key : ∀ N : ℕ, ∀ η : K,
      (Finset.univ.filter (fun z : K => (η : Ordinal) < z)).card = N →
      (Pi.single η (1 : ZMod 2) : K → ZMod 2) ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro η hN
      set T := Finset.univ.filter
        (fun ζ : K => ζ ≠ η ∧ (ζ : Ordinal) ≠ 0 ∧ ρ ζ = η) with hT
      have hsum : starVec ρ K η = Pi.single η 1 + ∑ ζ ∈ T, Pi.single ζ (1 : ZMod 2) := by
        funext w
        simp only [starVec, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_ite_eq]
        by_cases h1 : w = η
        · subst h1
          simp [hT]
        · simp [h1, hT]
      have hmem : starVec ρ K η ∈ S := Submodule.subset_span ⟨η, rfl⟩
      have hT' : ∀ ζ ∈ T, (Pi.single ζ (1 : ZMod 2) : K → ZMod 2) ∈ S := by
        intro ζ hζ
        rw [hT, Finset.mem_filter] at hζ
        obtain ⟨_, hne, h0, hρζ⟩ := hζ
        have hlt : (η : Ordinal) < ζ := by
          have := (hρ ζ ζ.2 h0).1
          rw [hρζ] at this
          exact this
        refine ih _ ?_ ζ rfl
        rw [← hN]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨ζ, ?_, ?_⟩
          · simpa using hlt
          · simp
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact lt_trans hlt hz
      have hs2 : ∑ ζ ∈ T, (Pi.single ζ (1 : ZMod 2) : K → ZMod 2) ∈ S :=
        Submodule.sum_mem _ hT'
      have : (Pi.single η (1 : ZMod 2) : K → ZMod 2)
          = starVec ρ K η - ∑ ζ ∈ T, Pi.single ζ (1 : ZMod 2) := by
        rw [hsum]; abel
      rw [this]
      exact Submodule.sub_mem _ hmem hs2
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ η : K, f η • (Pi.single η (1 : ZMod 2) : K → ZMod 2) := by
    funext w
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact Submodule.sum_mem _ (fun η _ => Submodule.smul_mem _ _ (key _ η rfl))

theorem part3 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (Q : Type*) [AddTorsor V Q] (X : Type*) (π : Q → X)
    (hs : Function.Surjective π)
    (hinv : ∀ (q q' : Q) (v : V), π q = π q' → π (v +ᵥ q) = π (v +ᵥ q')) :
    ∃ k : ℕ, Nat.card X = 2 ^ k := by
  classical
  obtain ⟨q0⟩ : Nonempty Q := inferInstance
  let f : V → X := fun v => π (v +ᵥ q0)
  let H : AddSubgroup V :=
    { carrier := {v | π (v +ᵥ q0) = π q0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_vadd, hinv _ _ a hb, ha]
      zero_mem' := by simp
      neg_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := hinv _ _ (-a) ha.symm
        rw [neg_vadd_vadd] at this
        exact this }
  have hiff : ∀ a b : V, f a = f b ↔ -a + b ∈ H := by
    intro a b
    constructor
    · intro h
      show π ((-a + b) +ᵥ q0) = π q0
      have := hinv _ _ (-a) h
      rw [neg_vadd_vadd] at this
      rw [add_vadd, ← this]
    · intro h
      have h' : π ((-a + b) +ᵥ q0) = π q0 := h
      have := hinv _ _ a h'
      rw [add_vadd, vadd_neg_vadd] at this
      exact this.symm
  let F : V ⧸ H → X := Quotient.lift (s := QuotientAddGroup.leftRel H) f
    (fun a b hab => (hiff a b).2 (QuotientAddGroup.leftRel_apply.1 hab))
  have hF : Function.Bijective F := by
    constructor
    · intro u w huw
      induction u using Quotient.inductionOn with
      | h a =>
      induction w using Quotient.inductionOn with
      | h b =>
      apply Quotient.sound
      exact QuotientAddGroup.leftRel_apply.2 ((hiff a b).1 huw)
    · intro x
      obtain ⟨q, rfl⟩ := hs x
      refine ⟨Quotient.mk _ (q -ᵥ q0), ?_⟩
      show π ((q -ᵥ q0) +ᵥ q0) = π q
      rw [vsub_vadd]
  have hX : Nat.card X = Nat.card (V ⧸ H) := (Nat.card_eq_of_bijective F hF).symm
  have hdvd : Nat.card X ∣ 2 ^ Module.finrank (ZMod 2) V := by
    rw [hX]
    have : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    rw [← this]
    exact AddSubgroup.card_quotient_dvd_card H
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  exact ⟨k, hk⟩

end W220A

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_25950.main := by
  refine ⟨W220A.part1, ?_, W220A.part3⟩
  intro G _ _ S _ _ hG hS
  have hnd : ¬ 2 ∣ Nat.card S := by
    rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hS
  obtain ⟨s, hs⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card S hnd
  exact ⟨s, fun g => hs g⟩
