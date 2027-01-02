import OMAStatements.S_arxiv_1905_12025_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1905_12025_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12025_c2.main := by
  intro R A _ _ u v π onto ker regular regularV
  have cancel {x y : R} (h : u*x = u*y) : x = y := by
    apply sub_eq_zero.mp
    apply regular
    rw [mul_sub, h, sub_self]
  have middle (x y : R) : u*x + v*y = 0 ↔ ∃ t, x = -v*t ∧ y = u*t := by
    constructor
    · intro h
      have dv : u ∣ v*y := by
        refine ⟨-x, ?_⟩
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
      obtain ⟨t, ht⟩ := regularV y dv
      refine ⟨t, cancel ?_, ht⟩
      rw [ht] at h
      calc
        u*x = -(v*(u*t)) := eq_neg_of_add_eq_zero_left h
        _ = _ := by ring
    · rintro ⟨t, rfl, rfl⟩
      ring
  refine ⟨fun _ _ h => cancel (congrArg Prod.snd h), middle,
    fun _ _ h => cancel (congrArg Prod.fst h), ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨t, ht, hx⟩ := (middle (-y) x).mp (by
        calc
          _ = -(-v*x + u*y) := by ring
          _ = 0 := by rw [h, neg_zero])
      exact ⟨t, hx, neg_injective (by simpa only [neg_mul] using ht)⟩
    · rintro ⟨t, rfl, rfl⟩
      ring
  · intro a
    obtain ⟨z, hz⟩ := onto a
    refine ⟨z, hz, ?_⟩
    intro w
    rw [← hz, ← sub_eq_zero, ← map_sub, ker]
    constructor
    · rintro ⟨x, y, h⟩
      exact ⟨-y, x, h.symm.trans (by ring)⟩
    · rintro ⟨x, y, h⟩
      exact ⟨y, -x, Eq.trans (by ring) h.symm⟩
