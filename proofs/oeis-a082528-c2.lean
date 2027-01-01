import OMAStatements.S_oeis_a082528_c2
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

open OMA.S_oeis_a082528_c2

private lemma bounds (n k : Nat) :
    x n k ≤ n ∧ 4*(n+k) ≤ k^2*(k+1)^2 + 4*x n k := by
  induction k with
  | zero => simp [x]
  | succ k ih =>
    have eq := Nat.mod_add_div (x n k) ((k+1)^3)
    have sm := Nat.mod_lt (x n k) (show 0 < (k+1)^3 from Nat.pow_pos_iff.mpr (Or.inl (by omega)))
    have sum : (k+1)^2*(k+1+1)^2 = k^2*(k+1)^2 + 4*(k+1)^3 := by ring
    have aux (u v r B z : Nat) (eqn : r+v=u) (rlt : r<z)
        (h : u ≤ n ∧ 4*(n+k) ≤ B+4*u) :
        v ≤ n ∧ 4*(n+(k+1)) ≤ (B+4*z)+4*v := by omega
    rw [sum,x]
    exact aux _ _ _ _ _ eq sm ih

private lemma stop (n k : Nat) (h : n < (k+1)^3) : x n (k+1) = 0 := by
  rw [x, Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (bounds n k).1 h), Nat.mul_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a082528_c2.main := by
  intro n
  have e : ∃ k, 0 < k ∧ x n k = 0 := by
    refine ⟨n+1, by omega, stop n n ?_⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  let k := Nat.find e
  have h : 0 < k ∧ x n k = 0 := Nat.find_spec e
  have least : ∀ j, 0 < j → x n j = 0 → k ≤ j :=
    fun j hj he => Nat.find_min' e ⟨hj,he⟩
  refine ⟨k,h.1,h.2,least,?_,?_⟩
  · generalize k = m at least ⊢
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ j =>
        change (j+1)^3 ≤ n
        apply Nat.le_of_not_lt
        intro lt
        have := least (j+1) (by omega) (stop n j lt)
        omega
  · have b := (bounds n k).2
    rw [h.2] at b
    omega
