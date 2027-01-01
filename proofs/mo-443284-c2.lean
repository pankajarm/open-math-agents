import OMAStatements.S_mo_443284_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_443284_c2

private theorem nonnegQ (x : Q) : 0 ≤ dotQ x x := by
  unfold dotQ
  exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _)
    (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem anisotropicQ (x : Q) :
    dotQ x x = 0 ↔ x = (0,0,0,0) := by
  obtain ⟨a,b,c,d⟩ := x
  simp only [dotQ, Prod.mk.injEq]
  constructor
  · intro h
    have habcd := (add_eq_zero_iff_of_nonneg
      (add_nonneg (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))
        (mul_self_nonneg c)) (mul_self_nonneg d)).mp h
    have habc := (add_eq_zero_iff_of_nonneg
      (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) (mul_self_nonneg c)).mp habcd.1
    have hab := (add_eq_zero_iff_of_nonneg
      (mul_self_nonneg a) (mul_self_nonneg b)).mp habc.1
    simpa using And.intro hab.1 (And.intro hab.2 (And.intro habc.2 habcd.2))
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp

theorem OMA.solution : type_of% @OMA.S_mo_443284_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    simp only [mulQ, dotQ, barQ]
    constructor <;> ring
  · intro a b x
    simp only [mulQ, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro x y z
    rw [add_eq_zero_iff_of_nonneg (add_nonneg (nonnegQ x) (nonnegQ y)) (nonnegQ z),
      add_eq_zero_iff_of_nonneg (nonnegQ x) (nonnegQ y), anisotropicQ, anisotropicQ,
      anisotropicQ, and_assoc]
