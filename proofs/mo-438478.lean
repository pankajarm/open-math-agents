import OMAStatements.S_mo_438478
import Mathlib
namespace OMA.W222
def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel+1, n, m => if n = 0 then [[]] else
      (List.range (min n m)).flatMap (fun f => (parts fuel (n-(f+1)) (f+1)).map (fun r => (f+1)::r))

theorem parts_complete : ∀ fuel n m (l : List ℕ), n ≤ fuel → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, 0 < x) → l.sum = n → (∀ x ∈ l, x ≤ m) → l ∈ parts fuel n m := by
  intro fuel
  induction fuel with
  | zero =>
    intro n m l hn _ hpos hs _
    have : n = 0 := by omega
    subst this
    cases l with
    | nil => simp [parts]
    | cons a r =>
      have := hpos a (by simp)
      simp at hs; omega
  | succ fuel ih =>
    intro n m l hn hpw hpos hs hm
    cases l with
    | nil => simp at hs; subst hs; simp [parts]
    | cons a r =>
      have ha := hpos a (by simp)
      have ham := hm a (by simp)
      simp only [List.sum_cons] at hs
      have hn0 : n ≠ 0 := by omega
      simp only [parts, hn0, if_false, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a - 1, by omega, r, ?_, by congr 1; omega⟩
      rw [List.pairwise_cons] at hpw
      have e : a - 1 + 1 = a := by omega
      rw [e]
      exact ih _ _ _ (by omega) hpw.2 (fun x hx => hpos x (by simp [hx])) (by omega)
        (fun x hx => hpw.1 x hx)
end OMA.W222

open OMA.S_mo_438478 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_438478.main := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have hm := OMA.W222.parts_complete 12 12 12 l le_rfl hl.1 hl.2.1 hl.2.2
      (fun x hx => hl.2.2 ▸ List.le_sum_of_mem hx)
    clear hl
    revert l
    decide
  · have hm := OMA.W222.parts_complete 13 13 13 l le_rfl hl.1 hl.2.1 hl.2.2
      (fun x hx => hl.2.2 ▸ List.le_sum_of_mem hx)
    clear hl
    revert l
    decide
  · have hm := OMA.W222.parts_complete 15 15 15 l le_rfl hl.1 hl.2.1 hl.2.2
      (fun x hx => hl.2.2 ▸ List.le_sum_of_mem hx)
    clear hl
    revert l
    decide

