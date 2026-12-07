import OMAStatements.S_oeis_a338545
import Mathlib

namespace OMA.W230b

open OMA.S_oeis_a338545

def cyc : List ℕ := [38999070, 46099053, 81198117, 152387235, 380396016, 230297067, 530494965]

theorem step_mem : ∀ x ∈ cyc, step x ∈ cyc := by
  simp only [cyc, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    norm_num [step, rev, Nat.ofDigits_cons, Nat.ofDigits_nil]

theorem orbit_mem (i : ℕ) : orbit 38999070 i ∈ cyc := by
  induction i with
  | zero => simp [orbit, cyc]
  | succ i ih => exact step_mem _ ih

theorem aux : ¬ (∀ n : ℕ, 1 ≤ n →
    (∃ i : ℕ, orbit n i = 0) ∨ (∀ B : ℕ, ∃ i : ℕ, B < orbit n i)) := by
  intro h
  rcases h 38999070 (by norm_num) with ⟨i, hi⟩ | hB
  · have := orbit_mem i
    rw [hi] at this
    simp [cyc] at this
  · obtain ⟨i, hi⟩ := hB 530494965
    have := orbit_mem i
    simp only [cyc, List.mem_cons, List.not_mem_nil, or_false] at this
    omega

end OMA.W230b

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338545.main) := OMA.W230b.aux
