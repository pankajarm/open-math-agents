import OMAStatements.S_mo_409648_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_409648_c2

private theorem distinctPivots : Function.Injective pivot := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have a := congrFun (congrArg Subtype.val e) i
  have b := congrFun (congrArg Subtype.val e) j
  simp only [pivot] at a b
  have h : i = k := by split_ifs at a <;> omega
  subst k
  have h : j = l := by split_ifs at b <;> omega
  subst l
  rfl

private theorem atPivot {K : Type} [Field K] (f : Mon → K) (A : I × I → K)
    (p : I × I) : move f A (pivot p) = f (pivot p) + 5 * A p := by
  simp [move, distinctPivots.eq_iff]

private theorem elsewhere {K : Type} [Field K] (f : Mon → K) (A : I × I → K)
    (e : Mon) (h : ∀ p, pivot p ≠ e) : move f A e = f e := by
  simp [move,h]

theorem OMA.solution : type_of% @OMA.S_mo_409648_c2.main := by
  refine ⟨distinctPivots, ?_⟩
  intro K _ nz
  constructor
  · intro f
    refine ⟨fun p => -f (pivot p) / 5, ?_, ?_⟩
    · intro p
      rw [atPivot, mul_div_cancel₀ _ nz, add_neg_cancel]
    · intro A h
      funext p
      have y := h p
      rw [atPivot] at y
      apply mul_left_cancel₀ nz
      rw [mul_div_cancel₀ _ nz]
      exact eq_neg_of_add_eq_zero_right y
  · intro f g
    constructor
    · rintro ⟨A,rfl⟩ e h
      exact (elsewhere f A e h).symm
    · intro h
      refine ⟨fun p => (g (pivot p) - f (pivot p)) / 5, ?_⟩
      funext e
      by_cases w : ∃ p, pivot p = e
      · obtain ⟨p,rfl⟩ := w
        rw [atPivot, mul_div_cancel₀ _ nz, add_sub_cancel]
      · have off : ∀ p, pivot p ≠ e := fun p eq => w ⟨p,eq⟩
        rw [elsewhere _ _ _ off, h e off]
