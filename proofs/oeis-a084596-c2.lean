import OMAStatements.S_oeis_a084596_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a084596_c2

private def trial (p : Nat) : Bool :=
  (List.range 80).all (fun d => decide (d ∣ p → d = 1))

private theorem trialSpec (p : Nat) (hl : 4096 ≤ p) (hu : p ≤ 6083) :
    p.Prime ↔ trial p = true := by
  rw [Nat.prime_def_lt]
  simp only [trial,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h d hd hf
    exact h.2 d (by omega) hf
  · intro h
    refine ⟨by omega,?_⟩
    rintro d hd ⟨e,he⟩
    by_cases hh : d < 80
    · exact h d hh ⟨e,he⟩
    have hse : e < 80 := by
      by_cases hes : 80 ≤ e
      · have := Nat.mul_le_mul (Nat.le_of_not_gt hh) hes
        omega
      · omega
    have he1 := h e hse ⟨d,by rw [he,Nat.mul_comm]⟩
    rw [he1,Nat.mul_one] at he
    omega

private theorem cert (m : Nat) (h : m = 64 ∨ m = 77) :
    count m = ((interval m).filter trial).length := by
  unfold count
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  have bound : 4096 ≤ p ∧ p ≤ 6083 := by
    rcases h with rfl | rfl <;> omega
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact trialSpec p bound.1 bound.2)

theorem OMA.solution : type_of% @OMA.S_oeis_a084596_c2.main := by
  rw [cert 64 (Or.inl rfl),cert 77 (Or.inr rfl)]
  decide +kernel
