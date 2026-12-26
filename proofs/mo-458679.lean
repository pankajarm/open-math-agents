import OMAStatements.S_mo_458679
import Mathlib
-- Credit: @pankajarm

namespace OMA.X452b

open OMA.S_mo_458679

/-- Boolean check of the identity for one shape and one residue. -/
def chk1 (n : ℕ) (lam : List ℕ) (r : ℕ) : Bool :=
  decide ((syt lam).length =
      (((List.range (lam.length + 1)).filter (fun a => isAddable lam a)).map (fun a =>
        ((syt (addCell lam a)).filter (fun w => decide (maj w % (n + 1) = r))).length)).sum)

/-- Boolean check of the identity for all shapes of size `n`. -/
def chk (n : ℕ) : Bool :=
  (partitions n).all (fun lam => (List.range (n + 1)).all (fun r => chk1 n lam r))

theorem chk0 : chk 0 = true := by decide +kernel
theorem chk1' : chk 1 = true := by decide +kernel
theorem chk2 : chk 2 = true := by decide +kernel
theorem chk3 : chk 3 = true := by decide +kernel
theorem chk4 : chk 4 = true := by decide +kernel
theorem chk5 : chk 5 = true := by decide +kernel
theorem chk6 : chk 6 = true := by decide +kernel
theorem chk7 : chk 7 = true := by decide +kernel

theorem of_chk (n : ℕ) (h : chk n = true) : ∀ lam ∈ partitions n, ∀ r ≤ n,
    (syt lam).length =
      (((List.range (lam.length + 1)).filter (fun a => isAddable lam a)).map (fun a =>
        ((syt (addCell lam a)).filter (fun w => decide (maj w % (n + 1) = r))).length)).sum := by
  intro lam hlam r hr
  unfold chk at h
  rw [List.all_eq_true] at h
  have h1 := h lam hlam
  rw [List.all_eq_true] at h1
  have h2 := h1 r (List.mem_range.mpr (by omega))
  unfold chk1 at h2
  exact of_decide_eq_true h2

end OMA.X452b

theorem OMA.solution : type_of% @OMA.S_mo_458679.main := by
  intro n hn
  interval_cases n
  · exact OMA.X452b.of_chk 0 OMA.X452b.chk0
  · exact OMA.X452b.of_chk 1 OMA.X452b.chk1'
  · exact OMA.X452b.of_chk 2 OMA.X452b.chk2
  · exact OMA.X452b.of_chk 3 OMA.X452b.chk3
  · exact OMA.X452b.of_chk 4 OMA.X452b.chk4
  · exact OMA.X452b.of_chk 5 OMA.X452b.chk5
  · exact OMA.X452b.of_chk 6 OMA.X452b.chk6
  · exact OMA.X452b.of_chk 7 OMA.X452b.chk7
