import OMAStatements.S_oeis_a343883_c2
import Mathlib.Init

open OMA.S_oeis_a343883_c2

private theorem bound (s : Nat) (xs : List Nat) :
    (xs.map (fun x => s%x)).sum ≤ xs.sum ∨ 0 ∈ xs := by
  induction xs with
  | nil => exact Or.inl (Nat.le_refl _)
  | cons x xs ih =>
    by_cases hx : x = 0
    · exact Or.inr (by simp [hx])
    rcases ih with ht | ht
    · have := Nat.mod_lt s (by omega : 0 < x)
      simp only [List.map_cons,List.sum_cons]
      exact Or.inl (by omega)
    · exact Or.inr (List.mem_cons_of_mem _ ht)

private theorem smaller (n : Nat) (hn : 0 < n) : R n < S n := by
  have h1 : 1 ∈ totatives n := by
    simp only [totatives,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
    exact ⟨⟨0,hn,rfl⟩,by simp⟩
  have hz : 0 ∉ totatives n := by simp [totatives]
  change ((totatives n).map (fun x => S n % x)).sum < (totatives n).sum
  generalize S n = s
  cases h : totatives n with
  | nil => simp [h] at h1
  | cons x xs =>
    rw [h] at hz
    have hx : 0 < x := by simp at hz; omega
    have ht := (bound s xs).resolve_right (fun e => hz (List.mem_cons_of_mem _ e))
    have := Nat.mod_lt s hx
    simp only [List.map_cons,List.sum_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a343883_c2.main := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro n hn ⟨k,hk⟩
  have h := smaller n hn
  have hp : 0 < R n := by
    by_cases hz : R n = 0
    · rw [hz,Nat.zero_mul] at hk
      omega
    · omega
  have hk2 : 2 ≤ k := by
    by_cases he : k ≤ 1
    · have := Nat.mul_le_mul_left (R n) he
      omega
    · omega
  have := Nat.mul_le_mul_left (R n) hk2
  omega
