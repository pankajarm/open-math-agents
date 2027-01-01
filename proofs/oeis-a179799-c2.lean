import OMAStatements.S_oeis_a179799_c2
import Mathlib.Data.Nat.Sqrt

open OMA.S_oeis_a179799_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a179799_c2.main := by
  have opt : ∀ x : Nat, 0 < x → 0 < gap x ∧
      ∀ y, y^2 < x^13 → gap x ≤ x^13 - y^2 := by
    intro x hx
    have hp := Nat.pow_pos (n := 13) hx
    have hs : best x ^ 2 ≤ x^13 - 1 := Nat.sqrt_le' _
    unfold gap
    constructor
    · omega
    intro y hy
    have le : y ≤ best x := Nat.le_sqrt'.mpr (by omega)
    have := Nat.pow_le_pow_left le 2
    omega
  refine ⟨opt, ?_⟩
  have table : ∀ i j : Fin 25, i.val ∈ positions → i.val ≤ j.val →
      j.val ≠ (Nat.sqrt j.val)^2 → gap i.val ≤ gap j.val := by
    decide +kernel
  intro z hz x y hzx h24 hn hy
  have hx : 0 < x := Nat.pos_of_ne_zero fun h => hn 0 (by simp [h])
  exact Nat.le_trans (table ⟨z, by omega⟩ ⟨x, by omega⟩ hz hzx (hn _))
    ((opt x hx).2 y hy)
