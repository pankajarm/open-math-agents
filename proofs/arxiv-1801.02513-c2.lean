import OMAStatements.S_arxiv_1801_02513_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_1801_02513_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02513_c2.main := by
  intro K _ _ h gw3 dt3 gw4 gv4 dt4 three gw dt four n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have mem (k : Nat) (hk : k ∈ covers n) : 0 < k ∧ k ∣ n ∧ 0 < n/k := by
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hk
      exact ⟨h2,h3,Nat.div_pos (Nat.le_of_lt_succ (mem_range.mp h1)) h2⟩
    have eq : (∑ k ∈ covers n, gv4 (n/k) / (k:K)^2) =
        ∑ k ∈ covers n, dt4 (n/k) / (k:K)^2 := by
      rw [← four n hn, gw n hn, three n hn, mul_sum]
      apply sum_congr rfl
      intro k hk
      obtain ⟨pos,dvd,qd⟩ := mem k hk
      have nz : (k:K) ≠ 0 := by exact_mod_cast pos.ne'
      have factor : (n:K) = (n/k:Nat)* (k:K) := by exact_mod_cast (Nat.div_mul_cancel dvd).symm
      rw [dt _ qd, factor]
      field_simp
      <;> ring
    have one : 1 ∈ covers n := by simp [covers,hn]
    have rest : (∑ k ∈ (covers n).erase 1, gv4 (n/k) / (k:K)^2) =
        ∑ k ∈ (covers n).erase 1, dt4 (n/k) / (k:K)^2 := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨ne,mk⟩ := mem_erase.mp hk
      obtain ⟨p,_,q⟩ := mem k mk
      rw [ih _ (Nat.div_lt_self hn (show 1 < k by omega)) q]
    rw [← add_sum_erase _ _ one, ← add_sum_erase _ (fun k => dt4 (n/k) / (k:K)^2) one, rest] at eq
    simpa using add_right_cancel eq
