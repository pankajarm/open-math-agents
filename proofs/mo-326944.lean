import OMAStatements.S_mo_326944
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_326944

lemma sq_one_of (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (hb : b = 0) : a = 1 ∨ a = -1 := by
  subst hb
  have : (a - 1) * (a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

lemma circle_eq (p q : Circle) (hc : p.c = q.c) (hs : p.s = q.s) : p = q := by
  cases p; cases q; simp_all

def cOne : Circle := ⟨1, 0, by norm_num⟩
def cNeg : Circle := ⟨-1, 0, by norm_num⟩

lemma circle_cases (p : Circle) (hs : p.s = 0) : p = cOne ∨ p = cNeg := by
  rcases sq_one_of p.c p.s p.unit hs with h | h
  · left; exact circle_eq _ _ h hs
  · right; exact circle_eq _ _ h hs

lemma crit_cases (p : Point) (hp : critical p) :
    ¬ central p ∧ (p.1 = cOne ∨ p.1 = cNeg) ∧ (p.2.1 = cOne ∨ p.2.1 = cNeg) ∧
      (p.2.2 = cOne ∨ p.2.2 = cNeg) := by
  rcases hp with ⟨_, h1, h2⟩ | ⟨hc, h1, h2, h3⟩
  · have := p.2.2.unit; rw [h1, h2] at this; norm_num at this
  · have h3' := circle_cases _ h3
    have hc3 : p.2.2.c ≠ 0 := by
      rcases h3' with h | h <;> rw [h] <;> norm_num [cOne, cNeg]
    have hs1 : p.1.s = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hc3
    have hs2 : p.2.1.s = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hc3
    exact ⟨hc, circle_cases _ hs1, circle_cases _ hs2, h3'⟩

lemma crit_of (a b c : Circle) (ha : a = cOne ∨ a = cNeg) (hb : b = cOne ∨ b = cNeg)
    (hc : c = cOne ∨ c = cNeg) (hn : ¬ (a = cOne ∧ b = cOne)) : critical (a, b, c) := by
  right
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    apply hn
    constructor
    · rcases ha with h | h
      · exact h
      · rw [h] at h1; norm_num [cNeg] at h1
    · rcases hb with h | h
      · exact h
      · rw [h] at h2; norm_num [cNeg] at h2
  · rcases ha with h | h <;> rw [h] <;> simp [cOne, cNeg]
  · rcases hb with h | h <;> rw [h] <;> simp [cOne, cNeg]
  · rcases hc with h | h <;> rw [h] <;> simp [cOne, cNeg]

lemma cOne_ne : cOne ≠ cNeg := by
  intro h
  have := congrArg Circle.c h
  norm_num [cOne, cNeg] at this

lemma atIndex_char (n : ℕ) (p : Point) : p ∈ atIndex n ↔
    ((p.1 = cOne ∨ p.1 = cNeg) ∧ (p.2.1 = cOne ∨ p.2.1 = cNeg) ∧
      (p.2.2 = cOne ∨ p.2.2 = cNeg) ∧ ¬ (p.1 = cOne ∧ p.2.1 = cOne)) ∧ index p = n := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨hc, ha, hb, hc'⟩ := crit_cases _ hp
    refine ⟨⟨ha, hb, hc', ?_⟩, hn⟩
    rintro ⟨h1, h2⟩
    apply hc
    simp only [central]
    simp only at h1 h2
    rw [h1, h2]; simp [cOne]
  · rintro ⟨⟨ha, hb, hc, hn⟩, hi⟩
    exact ⟨crit_of a b c ha hb hc hn, hi⟩

open Classical in
lemma idx (a b c : Circle) (ha : a = cOne ∨ a = cNeg) (hb : b = cOne ∨ b = cNeg)
    (hc : c = cOne ∨ c = cNeg) :
    index (a, b, c) = (if a = cOne ∧ b = cOne ∧ c = cOne then 1 else
      if a = cOne ∧ b = cOne ∧ c = cNeg then 2 else
      if a = cOne ∧ b = cNeg ∧ c = cOne then 2 else
      if a = cOne ∧ b = cNeg ∧ c = cNeg then 1 else
      if a = cNeg ∧ b = cOne ∧ c = cOne then 2 else
      if a = cNeg ∧ b = cOne ∧ c = cNeg then 1 else
      if a = cNeg ∧ b = cNeg ∧ c = cOne then 3 else 0) := by
  have hne := cOne_ne
  have hne' := hne.symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [index, negCount, cOne, cNeg, hne, hne'] <;> norm_num

lemma ncard_index (n : ℕ) : (atIndex n).ncard =
    if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 2 else if n = 3 then 1 else 0 := by
  have hne := cOne_ne
  have hne' := hne.symm
  have key : atIndex n =
      (if n = 0 then {(cNeg, cNeg, cNeg)} else if n = 1 then {(cOne, cNeg, cNeg), (cNeg, cOne, cNeg)}
        else if n = 2 then {(cOne, cNeg, cOne), (cNeg, cOne, cOne)}
        else if n = 3 then {(cNeg, cNeg, cOne)} else ∅) := by
    ext ⟨a, b, c⟩
    rw [atIndex_char]
    constructor
    · rintro ⟨⟨ha, hb, hc, hn⟩, hi⟩
      rw [idx a b c ha hb hc] at hi
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp [hne, hne'] at hi hn ⊢ <;> subst hi <;> simp [hne, hne']
    · intro h
      split_ifs at h with h0 h1 h2 h3
      · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, by simp [hne, hne']⟩, ?_⟩
        rw [idx _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]; simp [hne, hne', h0]
      · simp at h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨⟨Or.inl rfl, Or.inr rfl, Or.inr rfl, by simp [hne, hne']⟩, ?_⟩
          rw [idx _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]; simp [hne, hne', h1]
        · refine ⟨⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, by simp [hne, hne']⟩, ?_⟩
          rw [idx _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]; simp [hne, hne', h1]
      · simp at h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, by simp [hne, hne']⟩, ?_⟩
          rw [idx _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)]; simp [hne, hne', h2]
        · refine ⟨⟨Or.inr rfl, Or.inl rfl, Or.inl rfl, by simp [hne, hne']⟩, ?_⟩
          rw [idx _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]; simp [hne, hne', h2]
      · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, by simp [hne, hne']⟩, ?_⟩
        rw [idx _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]; simp [hne, hne', h3]
      · simp at h
  rw [key]
  split_ifs <;> simp [Set.ncard_pair, hne, hne']

lemma obstruction_holds : obstruction := by
  intro A B _ f g m₂ m₃ U W hg0 hsurj hinj hm2 hm3
  obtain ⟨a, ha⟩ := hsurj (1, 0, 0) (by simp [d])
  obtain ⟨b, hb⟩ := hsurj (0, 1, 0) (by simp [d])
  have haa : m₂ a a = 0 := by
    apply hinj _ (-(U a a))
    have e := hm2 a a
    rw [ha] at e
    generalize g (m₂ a a) = G at e ⊢
    obtain ⟨G1, G2, G3⟩ := G
    generalize U a a = V at e ⊢
    obtain ⟨u1, u2, u3⟩ := V
    simp only [wedge, d, Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at e ⊢
    refine ⟨by linarith [e.1], by linarith [e.2.1], by linarith [e.2.2]⟩
  have hab : m₂ a b = 0 := by
    apply hinj _ (0, 0, 1 - (U a b).2.2)
    have e := hm2 a b
    rw [ha, hb] at e
    generalize g (m₂ a b) = G at e ⊢
    obtain ⟨G1, G2, G3⟩ := G
    generalize U a b = V at e ⊢
    obtain ⟨u1, u2, u3⟩ := V
    simp only [wedge, d, Prod.ext_iff, Prod.mk_add_mk] at e ⊢
    refine ⟨by linarith [e.1], by linarith [e.2.1], by linarith [e.2.2]⟩
  refine ⟨a, b, fun h => ?_⟩
  have e1 := hm2 a b
  rw [hab, hg0, ha, hb] at e1
  have e2 := hm3 a a b haa hab
  rw [h, hg0, ha, hb] at e2
  simp only [wedge, d, Prod.ext_iff] at e1 e2
  simp at e1 e2
  linarith [e2.2.1]

theorem solution_aux :
    (∀ p, critical p → ¬central p ∧
      (p.1.c * p.2.2.c) * (p.2.1.c * p.2.2.c) * (-p.2.2.c) ≠ 0) ∧
    (atIndex 0).ncard = 1 ∧ (atIndex 1).ncard = 2 ∧
    (atIndex 2).ncard = 2 ∧ (atIndex 3).ncard = 1 ∧
    (∀ r s t : ℕ, (atIndex 0).ncard = 1 + r → (atIndex 1).ncard = 2 + r + s →
      (atIndex 2).ncard = 2 + s + t → r = 0 ∧ s = 0 ∧ t = 0) ∧
    obstruction := by
  have n0 : (atIndex 0).ncard = 1 := by rw [ncard_index]; simp
  have n1 : (atIndex 1).ncard = 2 := by rw [ncard_index]; simp
  have n2 : (atIndex 2).ncard = 2 := by rw [ncard_index]; simp
  have n3 : (atIndex 3).ncard = 1 := by rw [ncard_index]; simp
  refine ⟨?_, n0, n1, n2, n3, ?_, obstruction_holds⟩
  · intro p hp
    obtain ⟨hc, ha, hb, hc'⟩ := crit_cases p hp
    refine ⟨hc, ?_⟩
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hc' with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num [cOne, cNeg]
  · intro r s t h0 h1 h2
    omega

end OMA.S_mo_326944

theorem OMA.solution : type_of% @OMA.S_mo_326944.main := OMA.S_mo_326944.solution_aux
