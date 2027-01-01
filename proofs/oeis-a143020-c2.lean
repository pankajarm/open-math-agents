import OMAStatements.S_oeis_a143020_c2
import Mathlib.Init

open OMA.S_oeis_a143020_c2

private theorem invariant (G : List Edge) (x n : Nat) :
    distance G x n ≤ n ∧
    (distance G x n < n → seen G (distance G x n) x = true) ∧
    ∀ k, k < distance G x n → seen G k x = false := by
  induction n with
  | zero =>
    rw [distance]
    exact ⟨Nat.le_refl _,by omega,by omega⟩
  | succ n ih =>
    rw [distance]
    rcases ih with ⟨hle,ha,hb⟩
    cases e : seen G n x with
    | true =>
      simp only [if_true, Nat.add_zero]
      refine ⟨by omega,fun _ => ?_,hb⟩
      by_cases h : distance G x n = n
      · rw [h,e]
      · exact ha (by omega)
    | false =>
      have eq : distance G x n = n := by
        apply Classical.byContradiction
        intro h
        have yes : seen G (distance G x n) x = true := ha (by omega)
        have no : ∀ j, distance G x n ≤ j → seen G j x = true := by
          intro j hj
          induction j with
          | zero => rwa [show 0 = distance G x n by omega]
          | succ j ih =>
            by_cases e' : j+1 = distance G x n
            · rwa [e']
            · rw [seen, ih (by omega), Bool.true_or]
        exact Bool.false_ne_true (e.symm.trans (no n hle))
      simp only [Bool.false_eq_true, if_false, eq]
      refine ⟨by omega,by omega,?_⟩
      intro k hk
      by_cases h : k = n
      · rw [h,e]
      · exact hb k (by omega)

set_option maxHeartbeats 1300000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143020_c2.main := by
  constructor
  · intro G x n hn
    obtain ⟨hle,ha,hb⟩ := invariant G x n
    refine ⟨?_,hb⟩
    by_cases h : distance G x n = n
    · rw [h,hn]
    · exact ha (by omega)
  · decide +kernel
