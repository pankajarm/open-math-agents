import OMAStatements.S_mo_408003
import Mathlib

-- Credit: @pankajarm

namespace OMA.X199w1A

def sgn {K : Type} [Field K] (k : Fin 8) (m : Fin 4) : K :=
  if m = 0 then 1 else if Nat.testBit k.val (m.val - 1) then -1 else 1

theorem sgn_sq {K : Type} [Field K] (k : Fin 8) (m : Fin 4) : (sgn k m : K) ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem bits_inj : ∀ i j : Fin 8,
    (∀ m : Fin 3, Nat.testBit i.val m.val = Nat.testBit j.val m.val) → i = j := by
  decide

theorem sgn_inj {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (i j : Fin 8)
    (h : ∀ m : Fin 4, (sgn i m : K) = sgn j m) : i = j := by
  have hne : (1 : K) ≠ -1 := by
    intro h'
    apply h2
    have : (2 : K) = 1 + 1 := by norm_num
    rw [this]; nth_rewrite 2 [h']; ring
  apply bits_inj
  intro m
  have hm := h m.succ
  unfold sgn at hm
  simp only [Fin.succ_ne_zero, if_false, Fin.val_succ, Nat.add_sub_cancel] at hm
  cases a : Nat.testBit i.val m.val <;> cases b : Nat.testBit j.val m.val <;>
    rw [a, b] at hm <;> simp only [Bool.false_eq_true, if_false, if_true] at hm
  · exact absurd hm hne
  · exact absurd hm.symm hne

theorem part1 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) K,
        IsUnit M ∧
        (∀ c : K, M ≠ c • (1 : Matrix (Fin 4) (Fin 4) K)) ∧
        (∀ x : Fin 4 → K, x 3 = 0 → M.mulVec x = x) := by
  refine ⟨Matrix.diagonal ![1, 1, 1, -1], ?_, ?_, ?_⟩
  · have h : Matrix.diagonal ![(1 : K), 1, 1, -1] * Matrix.diagonal ![1, 1, 1, -1] = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext m; fin_cases m <;> simp
    exact ⟨⟨_, _, h, h⟩, rfl⟩
  · intro c hc
    have e0 := congrFun (congrFun hc 0) 0
    have e3 := congrFun (congrFun hc 3) 3
    simp at e0 e3
    apply h2
    have : (2 : K) = 1 - (-1) := by norm_num
    rw [this, e3, ← e0]; ring
  · intro x hx
    funext m
    rw [Matrix.mulVec_diagonal]
    fin_cases m <;> simp [hx]

theorem part2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a : Fin 4 → K) :
    ∃ M : Fin 8 → Matrix (Fin 4) (Fin 4) K,
          (∀ k : Fin 8, IsUnit (M k)) ∧
          (∀ i j : Fin 8, (∃ c : K, c ≠ 0 ∧ M i = c • M j) → i = j) ∧
          (∀ (k : Fin 8) (x : Fin 4 → K),
            (∑ i : Fin 4, ((M k).mulVec x i) ^ 2 = ∑ i : Fin 4, (x i) ^ 2) ∧
            (∑ i : Fin 4, a i * ((M k).mulVec x i) ^ 2 = ∑ i : Fin 4, a i * (x i) ^ 2)) := by
  refine ⟨fun k => Matrix.diagonal (sgn k), ?_, ?_, ?_⟩
  · intro k
    have h : Matrix.diagonal (sgn k : Fin 4 → K) * Matrix.diagonal (sgn k) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext m; rw [← sq, sgn_sq]
    exact ⟨⟨_, _, h, h⟩, rfl⟩
  · rintro i j ⟨c, -, hc⟩
    have e0 := congrFun (congrFun hc 0) 0
    simp [sgn] at e0
    subst e0
    simp only [one_smul] at hc
    apply sgn_inj h2
    intro m
    have := congrFun (congrFun hc m) m
    simpa using this
  · intro k x
    have hx : ∀ i, ((Matrix.diagonal (sgn k)).mulVec x i) ^ 2 = x i ^ 2 := by
      intro i
      rw [Matrix.mulVec_diagonal, mul_pow, sgn_sq, one_mul]
    simp only [hx]
    exact ⟨trivial, trivial⟩

end OMA.X199w1A

theorem OMA.solution : type_of% @OMA.S_mo_408003.main := by
  intro K _ h2
  exact ⟨OMA.X199w1A.part1 h2, OMA.X199w1A.part2 h2⟩
