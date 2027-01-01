import OMAStatements.S_mo_85570_c2
import Mathlib.Init

open OMA.S_mo_85570_c2

private theorem commonMultiple (l : List Nat) :
    ∃ B : Nat, 0 < B ∧ ∀ a ∈ l, a ≠ 0 → a ∣ B := by
  induction l with
  | nil => exact ⟨1, by decide, fun a h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨B, hB, hd⟩ := ih
    by_cases hx : x = 0
    · refine ⟨B, hB, ?_⟩
      intro a ha h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact False.elim (h hx)
      · exact hd _ hmem h
    · refine ⟨x * B, Nat.mul_pos (Nat.pos_of_ne_zero hx) hB, ?_⟩
      intro a ha h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (hd _ hmem h) _

theorem OMA.solution : type_of% @OMA.S_mo_85570_c2.main := by
  intro library
  obtain ⟨B, hB, hd⟩ := commonMultiple library
  refine ⟨B, hB, ?_⟩
  intro k hk parts
  have hpos := Nat.mul_pos hk hB
  induction parts with
  | nil =>
    intro _ he
    change 1 = k * B + 1 at he
    omega
  | cons x xs ih =>
    intro h he
    rw [List.prod_cons] at he
    have hx : x ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_mul] at he
      omega
    have hd1 := Nat.dvd_mul_left_of_dvd (hd x (h x (List.mem_cons_self ..)) hx) k
    have hd2 : x ∣ k * B + 1 := ⟨xs.prod, he.symm⟩
    have hx1 := Nat.dvd_one.mp ((Nat.dvd_add_right hd1).mp hd2)
    rw [hx1, Nat.one_mul] at he
    exact ih (fun a ha => h a (List.mem_cons.mpr (Or.inr ha))) he
