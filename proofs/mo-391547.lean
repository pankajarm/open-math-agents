import OMAStatements.S_mo_391547
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_391547

theorem cnt_x140w7 (L : List (List ℕ)) (f : List ℕ → ℕ) (k : ℕ) :
    (L.filter (fun p => f p = k)).length = (L.map f).count k := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1

theorem zero_x140w7 (L : List ℕ) (h : L.all (fun x => decide (x ≤ 3)) = true) (k : ℕ)
    (hk : 4 ≤ k) : L.count k = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  have := List.all_eq_true.mp h k hm
  simp at this; omega

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  rw [cnt_x140w7, cnt_x140w7]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases n <;> interval_cases k <;> decide
  · rw [zero_x140w7 _ ?_ k hk, zero_x140w7 _ ?_ k hk] <;> interval_cases n <;> decide
