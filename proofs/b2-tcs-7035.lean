import OMAStatements.S_b2_tcs_7035
import Mathlib

namespace OMA_H_S
open OMA.S_b2_tcs_7035 Relation

theorem mono {n : ℕ} {G : Digraph n} {S T : Finset (Fin n)} (h : S ⊆ T) (hS : IsDFVS G S) : IsDFVS G T := by
  intro v hv
  exact hS v (TransGen.mono (fun a b hab => ⟨fun x => hab.1 (h x), fun x => hab.2.1 (h x), hab.2.2⟩) _ _ hv)

theorem tnone {n : ℕ} {G : Digraph n} {S : Finset (Fin n)} (hG : IsTournament G)
    (h : findTriangle G S = none) : IsDFVS G S := by
  have no : ∀ a b c, a ∉ S → b ∉ S → c ∉ S → G.adj a b = true → G.adj b c = true → G.adj c a = true → False := by
    intro a b c ha hb hc h1 h2 h3
    unfold findTriangle at h
    rw [List.find?_eq_none] at h
    have := h (a, b, c) (List.mem_product.2 ⟨List.mem_finRange _, List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩⟩)
    simp [ha, hb, hc, h1, h2, h3] at this
  have tr : ∀ a b, TransGen (inducedRel G S) a b → inducedRel G S a b := by
    intro a b hab
    induction hab with
    | single h => exact h
    | @tail b c _ hbc ih =>
      refine ⟨ih.1, hbc.2.1, ?_⟩
      by_cases hac : a = c
      · subst hac
        have hne : a ≠ b := by
          intro e
          have := ih.2.2
          rw [← e, hG.1] at this
          exact Bool.false_ne_true this
        have := (hG.2 a b hne).1 ih.2.2
        rw [hbc.2.2] at this
        exact absurd this (by decide)
      · by_contra hn
        have : G.adj c a = true := by
          by_contra hn2
          exact hn ((hG.2 a c hac).2 (by simpa using hn2))
        exact no a b c ih.1 ih.2.1 hbc.2.1 ih.2.2 hbc.2.2 this
  intro v hv
  have := (tr v v hv).2.2
  rw [hG.1] at this
  exact Bool.false_ne_true this

theorem tsome {n : ℕ} {G : Digraph n} {S : Finset (Fin n)} {a b c : Fin n}
    (h : findTriangle G S = some (a, b, c)) :
    a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ ∀ U : Finset (Fin n), IsDFVS G U → a ∈ U ∨ b ∈ U ∨ c ∈ U := by
  unfold findTriangle at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩ := this
  refine ⟨ha, hb, hc, fun U hU => ?_⟩
  by_contra hn
  simp only [not_or] at hn
  exact hU a (TransGen.head ⟨hn.1, hn.2.1, h1⟩ (TransGen.head ⟨hn.2.1, hn.2.2, h2⟩ (TransGen.single ⟨hn.2.2, hn.1, h3⟩)))

theorem solve {n : ℕ} (G : Digraph n) (hG : IsTournament G) (k : ℕ) : ∀ S : Finset (Fin n),
    ((solveTournamentDFVS G k S).1 = true ↔ ∃ T : Finset (Fin n), T.card ≤ k ∧ IsDFVS G (S ∪ T)) ∧
    2 * (solveTournamentDFVS G k S).2 + 1 ≤ 3 ^ (k + 1) := by
  induction k with
  | zero =>
    intro S
    unfold solveTournamentDFVS
    cases h : findTriangle G S with
    | none =>
      refine ⟨⟨fun _ => ⟨∅, by simp, by simpa using tnone hG h⟩, fun _ => rfl⟩, by simp⟩
    | some t =>
      obtain ⟨a, b, c⟩ := t
      obtain ⟨ha, hb, hc, hU⟩ := tsome h
      refine ⟨⟨fun x => by simp at x, ?_⟩, by simp⟩
      rintro ⟨T, hT, hd⟩
      have : T = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this
      rw [Finset.union_empty] at hd
      rcases hU S hd with x | x | x
      · exact absurd x ha
      · exact absurd x hb
      · exact absurd x hc
  | succ k ih =>
    intro S
    unfold solveTournamentDFVS
    cases h : findTriangle G S with
    | none =>
      refine ⟨⟨fun _ => ⟨∅, by simp, by simpa using tnone hG h⟩, fun _ => rfl⟩, ?_⟩
      have : 3 ^ 1 ≤ 3 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    | some t =>
      obtain ⟨a, b, c⟩ := t
      obtain ⟨ha, hb, hc, hU⟩ := tsome h
      dsimp only
      refine ⟨?_, ?_⟩
      swap
      · have h1 := (ih (insert a S)).2
        have h2 := (ih (insert b S)).2
        have h3 := (ih (insert c S)).2
        rw [pow_succ 3 (k+1)]
        omega
      have fwd : ∀ x, (solveTournamentDFVS G k (insert x S)).1 = true →
          ∃ T : Finset (Fin n), T.card ≤ k + 1 ∧ IsDFVS G (S ∪ T) := by
        intro x hx
        obtain ⟨T, hT, hd⟩ := (ih _).1.1 hx
        refine ⟨insert x T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
        rwa [Finset.union_insert, ← Finset.insert_union]
      have bwd : ∀ x, x ∉ S → ∀ T : Finset (Fin n), T.card ≤ k + 1 → IsDFVS G (S ∪ T) → x ∈ S ∪ T →
          (solveTournamentDFVS G k (insert x S)).1 = true := by
        intro x hx T hT hd hm
        have hxT : x ∈ T := (Finset.mem_union.1 hm).resolve_left hx
        refine (ih _).1.2 ⟨T.erase x, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hxT]; omega
        · rwa [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hxT]
      simp only [Bool.or_eq_true]
      constructor
      · rintro ((x | x) | x)
        · exact fwd a x
        · exact fwd b x
        · exact fwd c x
      · rintro ⟨T, hT, hd⟩
        rcases hU _ hd with x | x | x
        · exact Or.inl (Or.inl (bwd a ha T hT hd x))
        · exact Or.inl (Or.inr (bwd b hb T hT hd x))
        · exact Or.inr (bwd c hc T hT hd x)

end OMA_H_S

open OMA.S_b2_tcs_7035 Relation in
theorem OMA.solution : type_of% @OMA.S_b2_tcs_7035.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n G k hG
    have := OMA_H_S.solve G hG k ∅
    simpa only [Finset.empty_union] using this
  · intro n G S
    classical
    constructor
    · intro h
      refine ⟨fun u => (Finset.univ.filter (fun w => TransGen (inducedRel G S) w u)).card, ?_⟩
      intro u v hu hv huv
      have e : inducedRel G S u v := ⟨hu, hv, huv⟩
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨u, by simpa using TransGen.single e, by simpa using h u⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.tail e
    · rintro ⟨ord, h⟩ v hv
      have : ∀ a b, TransGen (inducedRel G S) a b → ord a < ord b := by
        intro a b hab
        induction hab with
        | single e => exact h _ _ e.1 e.2.1 e.2.2
        | tail _ e ih => exact ih.trans (h _ _ e.1 e.2.1 e.2.2)
      exact lt_irrefl _ (this v v hv)
  · intro n G S v
    refine ⟨?_, ?_⟩
    · intro h hS
      by_contra hv
      exact hS v (TransGen.single ⟨hv, hv, h⟩)
    · intro h
      refine ⟨fun hS => ?_, OMA_H_S.mono (Finset.erase_subset _ _)⟩
      have keep : ∀ a b, inducedRel G (S.erase v) a b → a ≠ v → b ≠ v → inducedRel G S a b := by
        intro a b e ha hb
        exact ⟨fun x => e.1 (Finset.mem_erase.2 ⟨ha, x⟩), fun x => e.2.1 (Finset.mem_erase.2 ⟨hb, x⟩), e.2.2⟩
      intro w hw
      rcases h with h | h
      · have nv : ∀ a b, inducedRel G (S.erase v) a b → b ≠ v := by
          intro a b e hb
          have := e.2.2
          rw [hb, h] at this
          exact Bool.false_ne_true this
        have wv : w ≠ v := by
          obtain ⟨c, _, e⟩ := TransGen.tail'_iff.1 hw
          exact nv _ _ e
        have : ∀ a b, TransGen (inducedRel G (S.erase v)) a b → a ≠ v → TransGen (inducedRel G S) a b ∧ b ≠ v := by
          intro a b hab ha
          induction hab with
          | single e => exact ⟨TransGen.single (keep _ _ e ha (nv _ _ e)), nv _ _ e⟩
          | tail _ e ih => exact ⟨ih.1.tail (keep _ _ e ih.2 (nv _ _ e)), nv _ _ e⟩
        exact hS w (this w w hw wv).1
      · have nv : ∀ a b, inducedRel G (S.erase v) a b → a ≠ v := by
          intro a b e ha
          have := e.2.2
          rw [ha, h] at this
          exact Bool.false_ne_true this
        have wv : w ≠ v := by
          obtain ⟨c, e, _⟩ := TransGen.head'_iff.1 hw
          exact nv _ _ e
        have : ∀ a b, TransGen (inducedRel G (S.erase v)) a b → b ≠ v → TransGen (inducedRel G S) a b ∧ a ≠ v := by
          intro a b hab hb
          induction hab using TransGen.head_induction_on with
          | single e => exact ⟨TransGen.single (keep _ _ e (nv _ _ e) hb), nv _ _ e⟩
          | head e _ ih => exact ⟨TransGen.head (keep _ _ e (nv _ _ e) ih.2) ih.1, nv _ _ e⟩
        exact hS w (this w w hw wv).1
  · intro n m G F hd hc S hS
    have : ∀ i, ∃ x, x ∈ F i ∧ x ∈ S := by
      intro i
      by_contra hn
      obtain ⟨v, _, hv⟩ := hc i
      exact hS v (TransGen.mono (fun a b e =>
        ⟨fun x => hn ⟨a, e.1, x⟩, fun x => hn ⟨b, e.2.1, x⟩, e.2.2⟩) _ _ hv)
    choose f hf using this
    have inj : Function.Injective f := by
      intro i j e
      by_contra ne
      exact Finset.disjoint_left.1 (hd i j ne) (hf i).1 (e ▸ (hf j).1)
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) f (fun i _ => (hf i).2) inj.injOn
    simpa using this
