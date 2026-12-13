import OMAStatements.S_mo_59321
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators
open OMA.S_mo_59321

theorem x201_yd_inner (r i : ℕ) :
    2 * ∑ j ∈ Finset.range r, ((j : ℤ) - (i : ℤ)) = (r : ℤ) * ((r : ℤ) - 2 * (i : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem x201_yd_mem (ν : YoungDiagram) (p : ℕ × ℕ) :
    p ∈ ν.cells ↔ p.1 ∈ Finset.range (ν.colLen 0) ∧ p.2 ∈ Finset.range (ν.rowLen p.1) := by
  obtain ⟨i, j⟩ := p
  simp only [YoungDiagram.mem_cells, Finset.mem_range]
  constructor
  · intro h
    refine ⟨?_, YoungDiagram.mem_iff_lt_rowLen.1 h⟩
    exact YoungDiagram.mem_iff_lt_colLen.1 (ν.up_left_mem (le_refl i) (Nat.zero_le j) h)
  · intro h
    exact YoungDiagram.mem_iff_lt_rowLen.2 h.2

theorem x201_yd_part1 (ν : YoungDiagram) :
    cutAndJoinEigenvalue ν = 2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ)) := by
  rw [Finset.sum_finset_product ν.cells (Finset.range (ν.colLen 0))
    (fun i => Finset.range (ν.rowLen i)) (x201_yd_mem ν), Finset.mul_sum]
  unfold cutAndJoinEigenvalue
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [x201_yd_inner]

theorem x201_yd_transpose_sum (ν : YoungDiagram) :
    ∑ b ∈ ν.transpose.cells, ((b.2 : ℤ) - (b.1 : ℤ)) =
      -∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ)) := by
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · intro p
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Equiv.prodComm_apply,
      Prod.swap_swap]
  · intro p _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring

theorem x201_yd_solution :
    ∀ ν : YoungDiagram,
      cutAndJoinEigenvalue ν = 2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ)) ∧
      cutAndJoinEigenvalue ν.transpose = -cutAndJoinEigenvalue ν := by
  intro ν
  refine ⟨x201_yd_part1 ν, ?_⟩
  rw [x201_yd_part1, x201_yd_part1, x201_yd_transpose_sum]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_59321.main := x201_yd_solution
