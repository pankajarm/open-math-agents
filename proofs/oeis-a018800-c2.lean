import OMAStatements.S_oeis_a018800_c2
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a018800_c2

private lemma attain {n : Nat} (h : ∃ p, candidate n p) : ∃ p, least n p := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hc => Nat.find_min' h hc⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a018800_c2.main := by
  constructor
  · intro gaps n hn
    obtain ⟨N,hN⟩ := gaps n hn
    have hpow : N < 10^N := Nat.lt_pow_self (by decide)
    have big : N ≤ n * 10^N := Nat.le_trans (Nat.le_of_lt hpow)
      (Nat.le_mul_of_pos_left _ hn)
    obtain ⟨p,hp,lo,hi⟩ := hN _ big
    have top : p < (n+1)*10^N := by
      apply Nat.lt_of_mul_lt_mul_left (a := n)
      rw [Nat.mul_left_comm n (n+1)]
      exact hi
    rw [Nat.add_mul, Nat.one_mul] at top
    apply attain
    exact ⟨p,hp,N,p-n*10^N,by omega,by omega⟩
  · intro n d k _ h₁ h₂ hk prime
    have hc : candidate n (n*10^d+k) :=
      ⟨prime,d,k,by omega,rfl⟩
    obtain ⟨p,leastP⟩ := attain ⟨_,hc⟩
    have upper := leastP.2 _ hc
    refine ⟨p,leastP,?_⟩
    rintro r s ⟨small,eq⟩
    by_cases cmp : d ≤ r
    · have le := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 10) cmp)
      omega
    · have le := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : r+1 ≤ d)
      rw [Nat.pow_succ] at le
      omega
