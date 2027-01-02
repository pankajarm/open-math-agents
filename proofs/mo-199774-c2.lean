import OMAStatements.S_mo_199774_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_199774_c2

theorem OMA.solution : type_of% @OMA.S_mo_199774_c2.main := by
  intro K _ d h2 hd
  dsimp only
  have half (a : K) : (2*a) * (2:K)⁻¹ = a := by
    rw [mul_comm 2 a, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have divd (a : K) : d*a*d⁻¹ = a := by
    rw [mul_comm d a, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have inv : ∀ x : K × K × K, restore d (blocks d x) = x := by
    rintro ⟨a,b,c⟩
    simp only [restore, blocks, Prod.mk.injEq]
    exact ⟨by rw [show a-b+(a+b) = 2*a by ring, half],
        by rw [show a+b-(a-b) = 2*b by ring, half],
        by rw [show a+b+d*c-(a+b) = d*c by ring, divd]⟩
  have rightInv : ∀ x : K × K × K, blocks d (restore d x) = x := by
    rintro ⟨a,b,c⟩
    have hs : (a+b)*(2:K)⁻¹ + (b-a)*(2:K)⁻¹ = b := by
      rw [← add_mul, show a+b+(b-a) = 2*b by ring, half]
    simp only [restore, blocks, Prod.mk.injEq]
    refine ⟨?_, hs, ?_⟩
    · rw [← sub_mul, show a+b-(b-a) = 2*a by ring, half]
    · rw [hs, ← mul_assoc, divd]
      ring
  have mult : ∀ x y, blocks d (prodB d x y) =
      ((blocks d x).1 * (blocks d y).1, (blocks d x).2.1 * (blocks d y).2.1,
        (blocks d x).2.2 * (blocks d y).2.2) := by
    intro x y
    simp only [blocks, prodB, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have inj : Function.Injective (blocks d) := fun {x y} he =>
    (inv x).symm.trans ((congrArg (restore d) he).trans (inv y))
  have hp := rightInv (1,0,0)
  have hq := rightInv (0,1,0)
  have hr := rightInv (0,0,1)
  simp only [restore, add_zero, zero_add, zero_sub, sub_zero,
    one_mul, zero_mul, neg_mul] at hp hq hr
  refine ⟨inv, rightInv, mult, hp, hq, hr, ?_, ?_, ?_⟩
  · apply inj
    rw [mult, hp]
    simp
  · apply inj
    rw [mult, hq]
    simp
  · apply inj
    rw [mult, hr]
    simp
