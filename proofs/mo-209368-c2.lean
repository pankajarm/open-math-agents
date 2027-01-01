import OMAStatements.S_mo_209368_c2
import Mathlib

namespace RipCount

open Finset

/-- a permutation sending `a ↦ a'` and `b ↦ b'` -/
lemma exists_perm {α : Type} [DecidableEq α] {a b a' b' : α} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ τ : Equiv.Perm α, τ a = a' ∧ τ b = b' := by
  set τ1 := Equiv.swap a a' with hτ1
  have h1 : τ1 b ≠ a' := by
    intro h
    apply hab
    apply τ1.injective
    rw [h, hτ1, Equiv.swap_apply_left]
  refine ⟨Equiv.swap (τ1 b) b' * τ1, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [hτ1, Equiv.swap_apply_left, ← hτ1]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hab'
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma card_eq_of_pairs {α : Type} [Fintype α] [DecidableEq α] (i j : α) {a b a' b' : α}
    (hab : a ≠ b) (hab' : a' ≠ b') :
    #(univ.filter fun σ : Equiv.Perm α => σ i = a ∧ σ j = b) =
      #(univ.filter fun σ : Equiv.Perm α => σ i = a' ∧ σ j = b') := by
  obtain ⟨τ, h1, h2⟩ := exists_perm hab hab'
  refine Finset.card_equiv (Equiv.mulLeft τ) ?_
  intro σ
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨r1, r2⟩; rw [r1, r2]; exact ⟨h1, h2⟩
  · rintro ⟨r1, r2⟩
    constructor
    · apply τ.injective; rw [r1, h1]
    · apply τ.injective; rw [r2, h2]

lemma card_pair {α : Type} [Fintype α] [DecidableEq α] {i j a b : α} (hij : i ≠ j) (hab : a ≠ b) :
    #(univ.filter fun σ : Equiv.Perm α => σ i = a ∧ σ j = b) = (Fintype.card α - 2).factorial := by
  set N := #(univ.filter fun σ : Equiv.Perm α => σ i = i ∧ σ j = j) with hN
  have hsum : #(univ : Finset (Equiv.Perm α)) =
      ∑ p ∈ (univ : Finset α).offDiag, #(univ.filter fun σ : Equiv.Perm α => (σ i, σ j) = p) := by
    apply Finset.card_eq_sum_card_fiberwise
    intro σ _
    simp only [coe_offDiag, coe_univ, Set.mem_offDiag, Set.mem_univ, true_and]
    exact fun h => hij (σ.injective h)
  have hconst : ∀ p ∈ (univ : Finset α).offDiag,
      #(univ.filter fun σ : Equiv.Perm α => (σ i, σ j) = p) = N := by
    rintro ⟨c, d⟩ hp
    simp only [mem_offDiag, mem_univ, true_and] at hp
    simp only [Prod.mk.injEq]
    exact card_eq_of_pairs i j hp hij
  rw [Finset.sum_congr rfl hconst, sum_const, offDiag_card, card_univ, card_univ,
    Fintype.card_perm, smul_eq_mul] at hsum
  have hn : 2 ≤ Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.one_lt_card.2 ⟨i, mem_univ _, j, mem_univ _, hij⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 2 := ⟨Fintype.card α - 2, by omega⟩
  rw [card_eq_of_pairs i j hab hij, ← hN]
  rw [hk] at hsum ⊢
  simp only [Nat.add_sub_cancel]
  have e1 : (k + 2).factorial = ((k + 2) * (k + 2) - (k + 2)) * k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have : (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) := by
      rw [show (k + 2) * (k + 2) = (k + 2) * (k + 1) + (k + 2) by ring]; omega
    rw [this]; ring
  rw [e1] at hsum
  have hpos : 0 < (k + 2) * (k + 2) - (k + 2) := by
    have : (k + 2) * (k + 2) = (k + 2) * (k + 1) + (k + 2) := by ring
    have : 0 < (k + 2) * (k + 1) := by positivity
    omega
  exact (Nat.eq_of_mul_eq_mul_left hpos hsum).symm

/-- permutations mapping a fixed edge onto a fixed edge -/
lemma card_sym2 {α : Type} [Fintype α] [DecidableEq α] {e f : Sym2 α} (he : ¬ e.IsDiag)
    (hf : ¬ f.IsDiag) :
    #(univ.filter fun σ : Equiv.Perm α => e.map σ = f) = 2 * (Fintype.card α - 2).factorial := by
  induction e using Sym2.ind with
  | _ i j =>
  induction f using Sym2.ind with
  | _ a b =>
  simp only [Sym2.mk_isDiag_iff] at he hf
  have hsplit : (univ.filter fun σ : Equiv.Perm α => (s(i, j)).map σ = s(a, b)) =
      (univ.filter fun σ : Equiv.Perm α => σ i = a ∧ σ j = b) ∪
        (univ.filter fun σ : Equiv.Perm α => σ i = b ∧ σ j = a) := by
    ext σ
    simp only [Sym2.map_mk, mem_filter, mem_univ, true_and, mem_union, Sym2.eq_iff]
  rw [hsplit, card_union_of_disjoint, card_pair he hf, card_pair he (Ne.symm hf)]
  · ring
  · rw [disjoint_filter]
    rintro σ _ ⟨h1, _⟩ ⟨h2, _⟩
    exact hf (h1.symm.trans h2)

end RipCount

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_209368_c2.main := by
  intro n G _ hn
  have key : ∑ σ : Equiv.Perm (Fin n), OMA.S_mo_209368_c2.preserved G σ =
      2 * (n - 2).factorial * G.edgeFinset.card ^ 2 := by
    unfold OMA.S_mo_209368_c2.preserved
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        #(G.edgeFinset.filter (fun e => e.map σ ∈ G.edgeFinset)) =
          ∑ e ∈ G.edgeFinset, if e.map σ ∈ G.edgeFinset then 1 else 0 := by
      intro σ; rw [card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ e ∈ G.edgeFinset,
        (∑ σ : Equiv.Perm (Fin n), if e.map σ ∈ G.edgeFinset then 1 else 0) =
          2 * (n - 2).factorial * G.edgeFinset.card := by
      intro e he
      rw [← card_filter]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => e.map σ)
        (t := G.edgeFinset)]
      · have he' : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset he
        have : ∀ f ∈ G.edgeFinset,
            #((univ.filter fun σ : Equiv.Perm (Fin n) => e.map σ ∈ G.edgeFinset).filter
              fun σ : Equiv.Perm (Fin n) => e.map σ = f) = 2 * (n - 2).factorial := by
          intro f hf
          rw [Finset.filter_filter]
          have : (univ.filter fun σ : Equiv.Perm (Fin n) => e.map σ ∈ G.edgeFinset ∧ e.map σ = f)
              = univ.filter fun σ : Equiv.Perm (Fin n) => e.map σ = f := by
            ext σ
            simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
            intro h; rw [h]; exact hf
          rw [this, RipCount.card_sym2 he' (G.not_isDiag_of_mem_edgeFinset hf), Fintype.card_fin]
        rw [Finset.sum_congr rfl this, sum_const, smul_eq_mul]
        ring
      · intro σ hσ
        simpa using hσ
    rw [Finset.sum_congr rfl h2, sum_const, smul_eq_mul]
    ring
  refine ⟨key, fun hT => ?_⟩
  rw [key]
  have hc := hT.card_edgeFinset
  rw [Fintype.card_fin] at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have : G.edgeFinset.card = k + 1 := by omega
  rw [this]
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, Nat.factorial_succ]
  ring
