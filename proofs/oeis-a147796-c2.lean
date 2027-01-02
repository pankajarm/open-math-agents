import OMAStatements.S_oeis_a147796_c2
import Mathlib

/-! Proof of oeis-a147796-c2. Part (i) is the proof on upstream main by @vubui (PR #48927), copied with
renamed namespaces. Part (ii) follows the inclusion-exclusion proof of Petros Hadjicostas in the entry:
a 3-set is consistent iff it has no 2-cycle and no 3-cycle, and both kinds of bad sets are double counted.
-/

namespace A147796C2
open Finset OMA.S_oeis_a147796_c2

theorem four_of_card {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card ≤ 3) {a b c d : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hsub : ({a, b, c, d} : Finset α) ⊆ S := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_insert_of_notMem (by simp [h4, h5]),
    card_pair h6] at this
  omega

/-- Chains of k relationships of S ending at x. -/
def W {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ → Fin n → Prop
  | 0, _ => True
  | k + 1, y => ∃ x, (x, y) ∈ S ∧ W S k x

theorem no_walk4 {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S ⊆ rels n) (hc : S.card = 3)
    (h2 : ∀ p ∈ S, p.swap ∉ S) (h3 : ∀ x y z, (x, y) ∈ S → (y, z) ∈ S → (z, x) ∉ S) (y : Fin n) :
    ¬ W S 4 y := by
  rintro ⟨x3, e1, x2, e2, x1, e3, x0, e4, -⟩
  have hl : ∀ u v, (u, v) ∈ S → u ≠ v := fun u v h => by
    have := hS h; simp [rels] at this; exact this
  rcases four_of_card hc.le e1 e2 e3 e4 with h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact hl _ _ e1 rfl
  · exact h2 _ e1 e2
  · exact h3 _ _ _ e3 e2 e1
  · exact hl _ _ e2 rfl
  · exact h2 _ e2 e3
  · exact hl _ _ e3 rfl

theorem consistent_iff {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S ⊆ rels n) (hc : S.card = 3) :
    Consistent S ↔ (∀ p ∈ S, p.swap ∉ S) ∧ (∀ x y z, (x, y) ∈ S → (y, z) ∈ S → (z, x) ∉ S) := by
  classical
  constructor
  · rintro ⟨f, -, hf⟩
    refine ⟨fun p hp hq => ?_, fun x y z h1 h2 h3 => ?_⟩
    · have := hf _ hp; have := hf _ hq; simp at *; omega
    · have := hf _ h1; have := hf _ h2; have := hf _ h3; simp at *; omega
  · rintro ⟨h2, h3⟩
    let w : Fin n → ℕ := fun x =>
      (if W S 1 x then 1 else 0) + (if W S 2 x then 1 else 0) + (if W S 3 x then 1 else 0)
    have hw : ∀ p ∈ S, w p.1 < w p.2 := by
      rintro ⟨x, y⟩ hp
      have s1 : W S 1 y := ⟨x, hp, trivial⟩
      have s2 : W S 1 x → W S 2 y := fun h => ⟨x, hp, h⟩
      have s3 : W S 2 x → W S 3 y := fun h => ⟨x, hp, h⟩
      have s4 : ¬ W S 3 x := fun h => no_walk4 hS hc h2 h3 y ⟨x, hp, h⟩
      simp only [w]
      by_cases a1 : W S 1 x <;> by_cases a2 : W S 2 x <;>
        simp [a1, a2, s4, s1, s2, s3] <;> split_ifs <;> omega
    refine ⟨fun x => n * w x + x.val, ?_, fun p hp => ?_⟩
    · intro x y hxy
      have hx := x.isLt; have hy := y.isLt
      simp only at hxy
      have e1 : (n * w x + x.val) % n = (n * w y + y.val) % n := by rw [hxy]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e1
      exact Fin.ext e1
    · have := hw p hp
      have hx := p.1.isLt
      nlinarith

theorem card_super {α : Type*} [DecidableEq α] (D T : Finset α) (hT : T ⊆ D) (h2 : T.card = 2) :
    ((D.powersetCard 3).filter (fun S => T ⊆ S)).card = D.card - 2 := by
  have : ((D.powersetCard 3).filter (fun S => T ⊆ S)).card = ((D \ T).powersetCard 1).card := by
    refine card_bij' (fun S _ => S \ T) (fun U _ => U ∪ T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      refine ⟨sdiff_subset_sdiff hS.1.1 le_rfl, ?_⟩
      rw [card_sdiff_of_subset hS.2, hS.1.2, h2]
    · intro U hU
      simp only [mem_filter, mem_powersetCard] at hU ⊢
      refine ⟨⟨union_subset (hU.1.trans sdiff_subset) hT, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint (disjoint_of_subset_left hU.1 sdiff_disjoint), hU.2, h2]
    · intro S hS
      simp only [mem_filter] at hS
      exact sdiff_union_of_subset hS.2
    · intro U hU
      simp only [mem_powersetCard] at hU
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint (disjoint_of_subset_left hU.1 sdiff_disjoint)]
  rw [this, card_powersetCard, Nat.choose_one_right, card_sdiff_of_subset hT, h2]

theorem loopfree {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S ⊆ rels n) {u v : Fin n}
    (h : (u, v) ∈ S) : u ≠ v := by
  have := hS h; simp [rels] at this; exact this

theorem card_bad2 (n : ℕ) :
    (((rels n).powersetCard 3).filter (fun S => ∃ p ∈ S, p.swap ∈ S)).card * 2 =
      (rels n).card * ((rels n).card - 2) := by
  classical
  refine card_mul_eq_card_mul (fun S p => p ∈ S ∧ p.swap ∈ S) ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hsub, hc⟩, p0, hp0, hq0⟩ := hS
    have hne : p0 ≠ p0.swap := by
      obtain ⟨u, v⟩ := p0
      intro h; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h; exact loopfree hsub hp0 h.1
    have : bipartiteAbove (fun S p => p ∈ S ∧ p.swap ∈ S) (rels n) S = {p0, p0.swap} := by
      ext q
      simp only [bipartiteAbove, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, hq, hsq⟩
        have hqne : q ≠ q.swap := by
          obtain ⟨u, v⟩ := q
          intro h; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h; exact loopfree hsub hq h.1
        rcases four_of_card hc.le hq hsq hp0 hq0 with h | h | h | h | h | h
        · exact absurd h hqne
        · exact Or.inl h
        · exact Or.inr h
        · right; rw [← h, Prod.swap_swap]
        · left; simpa using congrArg Prod.swap h
        · exact absurd h hne
      · rintro (rfl | rfl)
        · exact ⟨hsub hp0, hp0, hq0⟩
        · exact ⟨hsub hq0, hq0, by simpa using hp0⟩
    rw [this, card_pair hne]
  · intro p hp
    have hne : p ≠ p.swap := by
      obtain ⟨u, v⟩ := p
      intro h; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      simp [rels] at hp; exact hp h.1
    have hsp : p.swap ∈ rels n := by
      obtain ⟨u, v⟩ := p; simp [rels] at hp ⊢; exact Ne.symm hp
    have : bipartiteBelow (fun S p => p ∈ S ∧ p.swap ∈ S)
        (((rels n).powersetCard 3).filter (fun S => ∃ p ∈ S, p.swap ∈ S)) p =
        ((rels n).powersetCard 3).filter (fun S => {p, p.swap} ⊆ S) := by
      ext S
      simp only [bipartiteBelow, mem_filter, insert_subset_iff, singleton_subset_iff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, p, h2⟩, h2⟩
    rw [this, card_super _ _ (by simp [insert_subset_iff, hp, hsp]) (card_pair hne)]

def cyc {n : ℕ} (x y z : Fin n) : Finset (Fin n × Fin n) := {(x, y), (y, z), (z, x)}

theorem bad3_eq {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S ⊆ rels n) (hc : S.card = 3)
    {a b c : Fin n} (h1 : (a, b) ∈ S) (h2 : (b, c) ∈ S) (h3 : (c, a) ∈ S) : S = cyc a b c := by
  have hab := loopfree hS h1
  have hbc := loopfree hS h2
  have hca := loopfree hS h3
  symm
  apply eq_of_subset_of_card_le
  · intro q hq; simp only [cyc, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · rw [hc, cyc, card_insert_of_notMem, card_pair]
    · simp [hbc]
    · simp [hab, hca.symm]

theorem card_bad3 (n : ℕ) :
    (((rels n).powersetCard 3).filter
        (fun S => ∃ x y z, (x, y) ∈ S ∧ (y, z) ∈ S ∧ (z, x) ∈ S)).card * 3 =
      (rels n).card * (n - 2) := by
  classical
  refine card_mul_eq_card_mul (fun S p => p ∈ S) ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    have : bipartiteAbove (fun S p => p ∈ S) (rels n) S = S := by
      ext q; simp only [bipartiteAbove, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS.1.1 h, h⟩⟩
    rw [this, hS.1.2]
  · rintro ⟨x, y⟩ hp
    have hxy : x ≠ y := by simp [rels] at hp; exact hp
    have : bipartiteBelow (fun S p => p ∈ S)
        (((rels n).powersetCard 3).filter
          (fun S => ∃ x y z, (x, y) ∈ S ∧ (y, z) ∈ S ∧ (z, x) ∈ S)) (x, y) =
        ((univ : Finset (Fin n)) \ {x, y}).image (cyc x y) := by
      ext S
      simp only [bipartiteBelow, mem_filter, mem_powersetCard, mem_image, mem_sdiff, mem_univ,
        true_and, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨⟨⟨hsub, hc⟩, a, b, c, h1, h2, h3⟩, hxyS⟩
        have hab := loopfree hsub h1
        have hbc := loopfree hsub h2
        have hca := loopfree hsub h3
        rw [bad3_eq hsub hc h1 h2 h3] at hxyS ⊢
        simp only [cyc, mem_insert, mem_singleton, Prod.mk.injEq] at hxyS
        rcases hxyS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c, ⟨hca, hbc.symm⟩, rfl⟩
        · refine ⟨a, ⟨by grind, by grind⟩, ?_⟩
          simp only [cyc]; ext q; simp only [mem_insert, mem_singleton]; tauto
        · refine ⟨b, ⟨by grind, by grind⟩, ?_⟩
          simp only [cyc]; ext q; simp only [mem_insert, mem_singleton]; tauto
      · rintro ⟨z, ⟨hzx, hzy⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, x, y, z, by simp [cyc], by simp [cyc], by simp [cyc]⟩, by simp [cyc]⟩
        · intro q hq; simp only [cyc, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> simp [rels, hxy, hzx, Ne.symm hzy]
        · rw [cyc, card_insert_of_notMem, card_pair]
          · simp [Ne.symm hzy]
          · simp [hxy, Ne.symm hzx]
    rw [this, card_image_of_injOn, card_sdiff_of_subset (subset_univ _), card_pair hxy, card_univ,
      Fintype.card_fin]
    intro z hz z' hz' h
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_univ, coe_insert, coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, true_and] at hz hz'
    have : (y, z) ∈ cyc x y z' := by rw [← h]; simp [cyc]
    simp only [cyc, mem_insert, mem_singleton, Prod.mk.injEq] at this
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm hxy
    · exact h2
    · exact absurd h2 hz.1

theorem count (n : ℕ) :
    ({S : Finset (Fin n × Fin n) | S ⊆ rels n ∧ S.card = 3 ∧ Consistent S}.ncard : ℤ) = a n := by
  classical
  set T := (rels n).powersetCard 3 with hT
  set P2 : Finset (Fin n × Fin n) → Prop := fun S => ∃ p ∈ S, p.swap ∈ S
  set P3 : Finset (Fin n × Fin n) → Prop := fun S => ∃ x y z, (x, y) ∈ S ∧ (y, z) ∈ S ∧ (z, x) ∈ S
  have hset : {S : Finset (Fin n × Fin n) | S ⊆ rels n ∧ S.card = 3 ∧ Consistent S} =
      ↑(T.filter (fun S => ¬ (P2 S ∨ P3 S))) := by
    ext S
    simp only [Set.mem_ofPred_eq, coe_filter, hT, mem_powersetCard, P2, P3]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      obtain ⟨c2, c3⟩ := (consistent_iff h1 h2).1 h3
      rintro (⟨p, hp, hq⟩ | ⟨x, y, z, e1, e2, e3⟩)
      · exact c2 p hp hq
      · exact c3 x y z e1 e2 e3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, (consistent_iff h1 h2).2 ⟨fun p hp hq => h3 (Or.inl ⟨p, hp, hq⟩),
        fun x y z e1 e2 e3 => h3 (Or.inr ⟨x, y, z, e1, e2, e3⟩)⟩⟩
  have hdisj : Disjoint (T.filter P2) (T.filter P3) := by
    rw [disjoint_filter]
    rintro S hS ⟨⟨u, v⟩, hp, hq⟩ ⟨x, y, z, e1, e2, e3⟩
    simp only [hT, mem_powersetCard] at hS
    have hxy := loopfree hS.1 e1
    have hyz := loopfree hS.1 e2
    have hzx := loopfree hS.1 e3
    rw [bad3_eq hS.1 hS.2 e1 e2 e3] at hp hq
    simp only [cyc, Prod.swap_prod_mk, mem_insert, mem_singleton, Prod.mk.injEq] at hp hq
    grind
  have hsplit := card_filter_add_card_filter_not (s := T) (fun S => P2 S ∨ P3 S)
  rw [filter_or, card_union_of_disjoint hdisj] at hsplit
  have h2 := card_bad2 n
  have h3 := card_bad3 n
  have hm : (rels n).card = n * n - n := by simp [rels, offDiag_card]
  have hTc : T.card = (n * n - n).choose 3 := by rw [hT, card_powersetCard, hm]
  rw [hset, Set.ncard_coe_finset]
  rw [hm] at h2 h3
  by_cases hn : n < 3
  · have : T.card = 0 := by
      rw [hTc]; apply Nat.choose_eq_zero_of_lt; interval_cases n <;> simp
    have h0 : (T.filter (fun S => ¬ (P2 S ∨ P3 S))).card = 0 := by omega
    have : (n.choose 3) = 0 := Nat.choose_eq_zero_of_lt hn
    rw [h0]; simp [a, this]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hmk : (k + 3) * (k + 3) - (k + 3) = (k + 3) * (k + 2) := by
      rw [Nat.sub_eq_of_eq_add]; ring
    rw [hmk] at h2 h3 hTc
    have e1 : ((k + 3) * (k + 2) - 2 : ℕ) = k * k + 5 * k + 4 := by
      rw [Nat.sub_eq_of_eq_add]; ring
    rw [e1] at h2
    rw [show k + 3 - 2 = k + 1 by omega] at h3
    have hq : (((T.filter (fun S => ¬ (P2 S ∨ P3 S))).card : ℤ) : ℚ) = (a (k + 3) : ℚ) := by
      have hc : (((k + 3) * (k + 2)).choose 3 : ℚ) =
          ((k + 3) * (k + 2) : ℚ) * ((k + 3) * (k + 2) - 1) * ((k + 3) * (k + 2) - 2) / 6 := by
        rw [Nat.cast_choose_eq_descPochhammer_div]
        simp [descPochhammer_eval_eq_prod_range, Finset.prod_range_succ]
        ring
      have ha : (a (k + 3) : ℚ) = ((k + 3).choose 3 : ℚ) * ((k + 3 : ℚ) ^ 3 - 5 * (k + 3) - 6) := by
        simp [a]
      have hc3 : ((k + 3).choose 3 : ℚ) = (k + 3 : ℚ) * (k + 2) * (k + 1) / 6 := by
        rw [Nat.cast_choose_eq_descPochhammer_div]
        simp [descPochhammer_eval_eq_prod_range, Finset.prod_range_succ]
        ring
      have q2 : ((T.filter P2).card : ℚ) * 2 = ((k + 3) * (k + 2) : ℚ) * (k * k + 5 * k + 4) := by
        exact_mod_cast h2
      have q3 : ((T.filter P3).card : ℚ) * 3 = ((k + 3) * (k + 2) : ℚ) * (k + 1) := by
        exact_mod_cast h3
      have qs : ((T.filter P2).card : ℚ) + (T.filter P3).card +
          (T.filter (fun S => ¬ (P2 S ∨ P3 S))).card = (((k + 3) * (k + 2)).choose 3 : ℚ) := by
        rw [← hTc]; exact_mod_cast hsplit
      rw [ha, hc3]
      push_cast
      rw [hc] at qs
      linear_combination qs - q2 / 2 - q3 / 3
    exact_mod_cast hq

end A147796C2

open OMA.S_oeis_a147796_c2 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a147796_c2.main := by
  have h (n : ℕ) : (a n : ℚ) = n * (n - 1) * (n - 2) * (n ^ 3 - 5 * n - 6) / 6 := by
    simp [a, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range, Finset.prod_range_succ]
    ring
  refine ⟨⟨?_, fun n hn => ?_⟩, A147796C2.count⟩
  · rw [show (1 - X : ℚ⟦X⟧) ^ 7 = 1 - C 7 * X + C 21 * X ^ 2 - C 35 * X ^ 3 + C 35 * X ^ 4 - C 21 * X ^ 5 + C 7 * X ^ 6 - X ^ 7 by simp only [map_ofNat]; ring,
      show (2 * X ^ 3 * (3 + 55 * X + X ^ 2 + X ^ 3) : ℚ⟦X⟧) = C 6 * X ^ 3 + C 110 * X ^ 4 + C 2 * X ^ 5 + C 2 * X ^ 6 by simp only [map_ofNat]; ring]
    ext (_|_|_|_|_|_|_|n) <;> simp +arith [mul_add, mul_sub, mul_left_comm _ (C _), coeff_mul_X_pow', h] <;> ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    qify
    simp [h]
    ring
