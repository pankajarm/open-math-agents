import OMAStatements.S_oeis_a072216_c2
import Mathlib.Init

open OMA.S_oeis_a072216_c2

private theorem unique (x t k : Nat) (ht : firstAt x t = true) (hk : firstAt x k = true) :
    t = k := by
  induction t generalizing x k with
  | zero => simp [firstAt] at ht
  | succ t ih =>
    cases k with
    | zero => simp [firstAt] at hk
    | succ k =>
      by_cases he : x+rev x = rev (x+rev x)
      · simp only [firstAt,if_pos he,beq_iff_eq] at ht hk
        omega
      · simp only [firstAt,if_neg he] at ht hk
        exact congrArg Nat.succ (ih _ _ ht hk)

private def time (n : Nat) := if n < 10 then (if n < 5 then 1 else 2) else
  if n = 89 ∨ n = 98 then 24 else
  if n = 79 ∨ n = 88 ∨ n = 97 ∨ n = 99 then 6 else
  if n = 69 ∨ n = 78 ∨ n = 87 ∨ n = 96 then 4 else
  if n = 59 ∨ n = 68 ∨ n = 77 ∨ n = 86 ∨ n = 95 then 3 else
  if n%10 + n/10 = 10 ∨ n%10 + n/10 ≥ 12 then 2 else 1

private theorem short : ∀ i : Fin 10, firstAt i.val (time i.val) = true ∧
    time i.val ≤ 2 ∧ (time i.val = 2 → 5 ≤ i.val) := by decide +kernel

private theorem twoDigits : ∀ i : Fin 100, 10 ≤ i.val → firstAt i.val (time i.val) = true ∧
    time i.val ≤ 24 ∧ (time i.val = 24 → 89 ≤ i.val) := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a072216_c2.main := by
  refine ⟨unique,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,?_⟩
    intro y _ hy
    exact ⟨time y,short ⟨y,hy⟩⟩
  · refine ⟨by decide,by decide,by decide +kernel,?_⟩
    intro y hl hy
    exact ⟨time y,twoDigits ⟨y,hy⟩ hl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
