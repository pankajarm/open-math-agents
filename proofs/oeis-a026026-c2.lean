import OMAStatements.S_oeis_a026026_c2
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_oeis_a026026_c2

private theorem pascal (m : Nat) (k : Int) :
    binom (m+1) k = binom m (k-1) + binom m k := by
  by_cases h : k < 0
  · simp [binom, h, show k-1 < 0 by omega]
  by_cases hz : k = 0
  · subst k
    simp [binom]
  obtain ⟨j,hj⟩ : ∃ j : Nat, k = (j : Int)+1 := ⟨(k-1).toNat, by omega⟩
  unfold binom
  rw [if_neg h, if_neg (by omega), if_neg h, show k.toNat = j+1 by omega,
    show (k-1).toNat = j by omega, Nat.choose_succ_succ']

private theorem zeroRow (k : Int) : binom 0 k = if k = 0 then 1 else 0 := by
  by_cases h : k < 0
  · simp [binom, h, show k ≠ 0 by omega]
  by_cases hz : k = 0
  · subst k
    rfl
  unfold binom
  rw [if_neg h, if_neg hz, Nat.choose_eq_zero_of_lt (by omega)]

private theorem reflect (m s t : Nat) (k : Int)
    (h : (t : Int) = s + (m : Int) - 2*k) :
    walks m s t + binom m (k-s-1) = binom m k := by
  induction m generalizing s k with
  | zero =>
    rw [walks, zeroRow, zeroRow]
    split <;> split <;> split <;> omega
  | succ m ih =>
    rw [walks, pascal, pascal]
    have up := ih (s+1) k (by omega)
    rw [show k-((s+1 : Nat) : Int)-1 = k-s-1-1 by omega] at up
    split
    · subst s
      simp only [Int.natCast_zero, Int.sub_zero] at up ⊢
      omega
    · have down := ih (s-1) (k-1) (by omega)
      rw [show k-1-((s-1 : Nat) : Int)-1 = k-s-1 by omega] at down
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a026026_c2.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  have h := reflect (2*n-3) 3 4 ((n : Int)-2) (by omega)
  rw [show (n : Int)-2-((3 : Nat) : Int)-1 = (n : Int)-6 by omega] at h
  exact h
