import OMAStatements.S_mo_457629
import Mathlib

open OMA.S_mo_457629 in
theorem OMA.dy457629_star {m : ℕ} (x a b c : Vertex m) (r : Multiset (Edge m))
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hx : ∀ p ∈ r, x ∉ p) (hr : SimpleEdges r) : SimpleEdges (star x a b c r) := by
  have h1 : s(x, a) ∉ r := fun h => hx _ h (Sym2.mem_mk_left _ _)
  have h2 : s(x, b) ∉ r := fun h => hx _ h (Sym2.mem_mk_left _ _)
  have h3 : s(x, c) ∉ r := fun h => hx _ h (Sym2.mem_mk_left _ _)
  obtain ⟨hn, hd⟩ := hr
  unfold OMA.S_mo_457629.star SimpleEdges
  refine ⟨?_, ?_⟩
  · simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or]
    refine ⟨⟨?_, ?_, h1⟩, ⟨?_, h2⟩, h3, hn⟩ <;> simp [Sym2.eq_iff, *, Ne.symm hab, Ne.symm hbc, Ne.symm hca]
  · intro p hp
    simp only [Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · simpa using hxa
    · simpa using hxb
    · simpa using hxc
    · exact hd p hp

open OMA.S_mo_457629 in
theorem OMA.dy457629_tri {m : ℕ} (a b c : Vertex m) (r : Multiset (Edge m))
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hr : SimpleEdges r)
    (h1 : s(a, b) ∉ r) (h2 : s(b, c) ∉ r) (h3 : s(c, a) ∉ r) :
    SimpleEdges (triangle a b c r) := by
  obtain ⟨hn, hd⟩ := hr
  unfold triangle SimpleEdges
  refine ⟨?_, ?_⟩
  · simp only [Multiset.nodup_cons, Multiset.mem_cons, not_or]
    refine ⟨⟨?_, ?_, h1⟩, ⟨?_, h2⟩, h3, hn⟩ <;> simp [Sym2.eq_iff, *, Ne.symm hab, Ne.symm hbc, Ne.symm hca]
  · intro p hp
    simp only [Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · simpa using hab
    · simpa using hbc
    · simpa using hca
    · exact hd p hp

open OMA.S_mo_457629 in
theorem OMA.dy457629_tail {m : ℕ} (e1 e2 e3 : Edge m) (r : Multiset (Edge m))
    (h : SimpleEdges (e1 ::ₘ e2 ::ₘ e3 ::ₘ r)) : SimpleEdges r := by
  obtain ⟨hn, hd⟩ := h
  refine ⟨?_, fun p hp => hd p (by simp [hp])⟩
  simp only [Multiset.nodup_cons] at hn
  exact hn.2.2.2

open OMA.S_mo_457629 in
theorem OMA.dy457629_bad {m : ℕ} (a b c : Vertex m) (r : Multiset (Edge m))
    (h : s(a, b) ∈ r ∨ s(b, c) ∈ r ∨ s(c, a) ∈ r) : ¬ SimpleEdges (triangle a b c r) := by
  rintro ⟨hn, -⟩
  unfold triangle at hn
  simp only [Multiset.nodup_cons, Multiset.mem_cons] at hn
  tauto

open OMA.S_mo_457629 in
theorem OMA.dy457629_fwd {m : ℕ} (G H : Graph m) (h : DeltaY G H) (hG : Simple G) :
    Simple H := by
  obtain ⟨x, a, b, c, r, ⟨hab, hbc, hca, hxa, hxb, hxc, hx⟩, hGv, hHv⟩ := h
  unfold Simple at hG ⊢
  rw [hGv] at hG
  rw [hHv]
  exact OMA.dy457629_star x a b c r.val hab hbc hca hxa hxb hxc hx
    (OMA.dy457629_tail _ _ _ _ hG)

open OMA.S_mo_457629 in
theorem OMA.dy457629_back {m : ℕ} (G H : Graph m) (h : DeltaY H G) (hG : Simple G)
    (hH : ¬ Simple H) : Obstruction G := by
  obtain ⟨x, a, b, c, r, hA, hHv, hGv⟩ := h
  refine ⟨x, a, b, c, r, hA, hGv, ?_⟩
  obtain ⟨hab, hbc, hca, -, -, -, -⟩ := hA
  by_contra hc
  simp only [not_or] at hc
  apply hH
  unfold Simple at hG ⊢
  rw [hGv] at hG
  rw [hHv]
  exact OMA.dy457629_tri a b c r.val hab hbc hca (OMA.dy457629_tail _ _ _ _ hG) hc.1 hc.2.1 hc.2.2

open OMA.S_mo_457629 in
theorem OMA.dy457629_obs {m : ℕ} (G : Graph m) (h : Obstruction G) :
    ∃ H : Graph m, Move G H ∧ ¬ Simple H := by
  obtain ⟨x, a, b, c, r, hA, hGv, hbad⟩ := h
  have hcardG : Multiset.card G.val = m := G.2
  have hcardr : Multiset.card r.val = m - 3 := r.2
  have hm : m = m - 3 + 3 := by
    rw [hGv] at hcardG
    unfold OMA.S_mo_457629.star at hcardG
    simp only [Multiset.card_cons] at hcardG
    omega
  let H : Graph m := ⟨triangle a b c r.val, by
    unfold triangle
    simp only [Multiset.card_cons]
    omega⟩
  refine ⟨H, Or.inr ⟨x, a, b, c, r, hA, rfl, hGv⟩, ?_⟩
  exact OMA.dy457629_bad a b c r.val hbad

open OMA.S_mo_457629 in
theorem OMA.dy457629_reach {m : ℕ} (A B : SimpleState m) (h : (simpleMoves m).Reachable A B) :
    Relation.ReflTransGen Move A.val B.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih => exact Relation.ReflTransGen.head hadj.2 ih

open OMA.S_mo_457629 in
theorem OMA.solution : type_of% @OMA.S_mo_457629.main := by
  intro m G
  by_cases hG : Simple G
  · unfold passes
    rw [dif_pos hG, decide_eq_true_iff]
    have hP : (∀ H : SimpleState m, ∀ k : Fin (Fintype.card (SimpleState m)),
        ((simpleMoves m).finsetWalkLength k ⟨G, hG⟩ H).Nonempty → ¬Obstruction H.val) ↔
        (∀ H : SimpleState m, (simpleMoves m).Reachable ⟨G, hG⟩ H → ¬Obstruction H.val) := by
      constructor
      · intro h H hr
        obtain ⟨p⟩ := hr
        have hlt := p.bypass_isPath.length_lt
        refine h H ⟨_, hlt⟩ ⟨p.bypass, ?_⟩
        rw [SimpleGraph.mem_finsetWalkLength_iff]
      · intro h H k hk
        obtain ⟨p, -⟩ := hk
        exact h H ⟨p⟩
    rw [hP]
    constructor
    · intro hP H hrel
      have key : ∀ H, Relation.ReflTransGen Move G H →
          ∃ hH : Simple H, (simpleMoves m).Reachable ⟨G, hG⟩ ⟨H, hH⟩ := by
        intro H hrel
        induction hrel with
        | refl => exact ⟨hG, SimpleGraph.Reachable.refl _⟩
        | @tail H1 H2 _ hmove ih =>
          obtain ⟨h1, hr1⟩ := ih
          have h2 : Simple H2 := by
            rcases hmove with hm | hm
            · exact OMA.dy457629_fwd _ _ hm h1
            · by_contra hn
              exact hP ⟨H1, h1⟩ hr1 (OMA.dy457629_back H1 H2 hm h1 hn)
          refine ⟨h2, ?_⟩
          by_cases heq : (⟨H1, h1⟩ : SimpleState m) = ⟨H2, h2⟩
          · rw [← heq]; exact hr1
          · exact hr1.trans (SimpleGraph.Adj.reachable ⟨heq, hmove⟩)
      exact (key H hrel).1
    · intro hR H hr hobs
      obtain ⟨H2, hmove, hns⟩ := OMA.dy457629_obs H.val hobs
      exact hns (hR H2 ((OMA.dy457629_reach _ _ hr).tail hmove))
  · unfold passes
    rw [dif_neg hG]
    simp only [Bool.false_eq_true, false_iff, not_forall]
    exact ⟨G, Relation.ReflTransGen.refl, hG⟩
