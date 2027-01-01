import OMAStatements.S_oeis_a347834_c2
import Mathlib.Init

open OMA.S_oeis_a347834_c2

private theorem oddEntry (k n : Nat) (hk : 0 < k) : entry k n % 2 = 1 := by
  cases n <;> rw [entry] <;> omega

private theorem firstColumn (k : Nat) (hk : 0 < k) : entry k 0 % 8 ≠ 5 := by
  rw [entry]
  omega

private theorem later (k n : Nat) (hk : 0 < k) : entry k (n+1) % 8 = 5 := by
  have := oddEntry k n hk
  rw [entry]
  omega

private theorem found (x : Nat) (hx : x%2 = 1) :
    ∃ k n : Nat, 0 < k ∧ entry k n = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h5 : x%8 = 5
    · obtain ⟨k,n,hk,h⟩ := ih (x/4) (by omega) (by omega)
      exact ⟨k,n+1,hk,by rw [entry,h]; omega⟩
    have hrs : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 7 := by omega
    rcases hrs with h | h | h
    · exact ⟨3*(x/8)+1,0,by omega,by rw [entry]; omega⟩
    · exact ⟨3*(x/8)+2,0,by omega,by rw [entry]; omega⟩
    · exact ⟨3*(x/8)+3,0,by omega,by rw [entry]; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a347834_c2.main := by
  refine ⟨oddEntry,found,?_⟩
  intro k n j m hk hj h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [entry,entry] at h
      omega
    | succ m =>
      have := firstColumn k hk
      have := later j m hj
      omega
  | succ n ih =>
    cases m with
    | zero =>
      have := firstColumn j hj
      have := later k n hk
      omega
    | succ m =>
      rw [entry,entry] at h
      obtain ⟨rfl,rfl⟩ := ih m (by omega)
      exact ⟨rfl,rfl⟩
