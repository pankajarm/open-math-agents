import OMAStatements.S_arxiv_1902_07301
import Mathlib

namespace OMA.W259d

open OMA.S_arxiv_1902_07301

theorem max_row_iff {P : Type} [PartialOrder P] (I : LowerSet P) (p : P) :
    Maximal (· ∈ row I) p ↔ Minimal (· ∉ I) p := by
  have mem : ∀ q : P, q ∈ row I ↔ ∃ a, Minimal (· ∉ I) a ∧ q ≤ a := by
    intro q
    simp only [row, mem_lowerClosure, Set.mem_ofPred_eq]
  have anti : ∀ a b : P, Minimal (· ∉ I) a → Minimal (· ∉ I) b → a ≤ b → a = b :=
    fun a b ha hb hab => le_antisymm hab (hb.2 ha.1 hab)
  constructor
  · intro h
    obtain ⟨a, ha, hpa⟩ := (mem p).mp h.1
    have hap : a ≤ p := h.2 ((mem a).mpr ⟨a, ha, le_rfl⟩) hpa
    rwa [le_antisymm hpa hap]
  · intro h
    refine ⟨(mem p).mpr ⟨p, h, le_rfl⟩, ?_⟩
    intro q hq hpq
    obtain ⟨a, ha, hqa⟩ := (mem q).mp hq
    have := anti p a h ha (le_trans hpq hqa)
    rw [this]; exact hqa

theorem leave_row {P : Type} [PartialOrder P] (I : LowerSet P) (p : P) :
    leave p (row I) = enter p I := by
  unfold leave enter
  rw [max_row_iff]

end OMA.W259d

open OMA.W259d OMA.S_arxiv_1902_07301 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  classical
  intro P _ _ δ hT I k hk hper
  set O : ℕ → LowerSet P := fun i => row^[i] I with hO
  let w : LowerSet P → ℝ := fun J => ∑ i ∈ Finset.range k, if O i = J then 1 else 0
  have hsum : ∀ g : LowerSet P → ℝ, ∑ J, w J * g J = ∑ i ∈ Finset.range k, g (O i) := by
    intro g
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have hw0 : ∀ J, 0 ≤ w J := by
    intro J
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> norm_num
  have hbal : ∀ p, (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    intro p
    rw [hsum, hsum]
    have hs : ∀ i, leave p (O (i + 1)) = enter p (O i) := by
      intro i
      simp only [hO, Function.iterate_succ_apply']
      exact leave_row _ p
    have e1 := Finset.sum_range_succ' (fun i => leave p (O i)) k
    have e2 := Finset.sum_range_succ (fun i => leave p (O i)) k
    have hk' : O k = O 0 := by simp only [hO]; rw [hper]; rfl
    simp only [hs] at e1
    rw [hk'] at e2
    linarith
  have := hT w hw0 hbal
  rw [hsum] at this
  rw [this]
  have hw1 : ∑ J, w J = k := by
    have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp
  rw [hw1, mul_comm]
