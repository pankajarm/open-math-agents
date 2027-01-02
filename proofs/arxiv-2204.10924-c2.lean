import OMAStatements.S_arxiv_2204_10924_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2204_10924_c2

open Finset
open scoped Classical

private theorem characterSum {L U : Type} [Fintype L] [Fintype U] [AddCommGroup U]
    (B : L → U → ℝ) (h : ∀ x y z, B x (y+z) = B x y * B x z) :
    (∑ x, ∑ y, B x y) = radicalMass B * Fintype.card U := by
  unfold radicalMass
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  split
  · next he => simp [he]
  · next hn =>
      obtain ⟨a,ha⟩ := not_forall.mp hn
      let shift : U ≃ U :=
        ⟨fun y => a+y, fun y => -a+y, fun y => by simp, fun y => by simp⟩
      have eq : B x a * (∑ y, B x y) = ∑ y, B x y := by
        rw [mul_sum]
        simp only [← h]
        exact Equiv.sum_comp shift (B x)
      have hz : (B x a - 1)*(∑ y, B x y) = 0 := by
        rw [sub_mul, eq, one_mul, sub_self]
      rw [zero_mul]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924_c2.main := by
  intro L U lg ug lf uf B hl hu
  let T (u : U) (l : L) := B l u
  have eq : radicalMass T * Fintype.card L = radicalMass B * Fintype.card U := by
    rw [← characterSum B hu, ← characterSum T (fun u x y => hl x y u)]
    exact sum_comm
  refine ⟨eq, ?_⟩
  intro n r N w h hpos size hd hp
  have ne : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_right_cancel₀ ne
  change h = w * radicalMass T at hd
  rw [hd, hp]
  calc
    _ = 2^r * w * (radicalMass T * Fintype.card L) := by ring
    _ = radicalMass B * w * (2^r * Fintype.card U) := by rw [eq]; ring
    _ = _ := by rw [size]; ring
