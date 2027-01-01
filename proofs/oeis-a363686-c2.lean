import OMAStatements.S_oeis_a363686_c2
import Mathlib.Init

open OMA.S_oeis_a363686_c2


private theorem offset (x s : Nat) (hs : s % 3 ≠ 0) :
    ∃ j : Nat, j < 3 ∧ (x+j*s) % 3 = 1 ∧
    ∀ i, i < 3 → (x+i*s) % 3 = 1 → i = j := by
  by_cases h : x % 3 = 1
  · refine ⟨0, by decide, by simp [h], ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  by_cases k : (x+s) % 3 = 1
  · refine ⟨1, by decide, by simp [k], ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  refine ⟨2, by decide, by omega, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a363686_c2.main := by
  intro p m e hp hm he
  unfold admissible at *
  have good : e*m % 2 = 0 ∧ e*m % 3 ≠ 0 := by
    rcases he with rfl|rfl <;> omega
  obtain ⟨j,hj,h,unique⟩ := offset (e*p) (e*m) good.2
  have scale (i : Nat) : e*(p+i*m) = e*p + i*(e*m) := by
    rw [Nat.mul_add, Nat.mul_left_comm e i]
  have odd : (p+j*m) % 2 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod j m,hm.1,hp]
    simp
  rw [← scale] at h
  refine ⟨good, j, e*(p+j*m)/3, hj, ?_, odd, by omega, ?_⟩
  · rcases he with rfl|rfl <;> omega
  · intro i t hi ht
    have eq : i = j := unique i hi (by rw [← scale, ← ht]; omega)
    subst i
    exact ⟨rfl,by omega⟩
