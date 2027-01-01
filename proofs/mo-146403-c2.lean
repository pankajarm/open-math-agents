import OMAStatements.S_mo_146403_c2
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic

open Polynomial OMA.S_mo_146403_c2

theorem OMA.solution : type_of% @OMA.S_mo_146403_c2.main := by
  intro I J _ _ q hq a b u v ha hb
  have separate (i : I) :
      (factor a).eval (a i)⁻¹ = 0 ∧ (factor b).eval (a i)⁻¹ ≠ 0 := by
    have hn : a i ≠ 0 := by
      intro h
      have hpos := pow_pos (zero_lt_one.trans hq) (2 * u i + 1)
      rw [← ha i, h, Complex.normSq_zero] at hpos
      exact (lt_irrefl _ hpos)
    unfold factor
    rw [eval_prod, eval_prod]
    constructor
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hn]
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      intro h
      have h1 := sub_eq_zero.mp h
      have h2 : b j = a i := by
        calc
          b j = b j * ((a i)⁻¹ * a i) := by rw [inv_mul_cancel₀ hn, mul_one]
          _ = a i := by rw [← mul_assoc, ← h1, one_mul]
      have he : q ^ (2 * u i + 1) = q ^ (2 * v j) := by rw [← ha i, ← hb j, h2]
      have hi := (pow_right_strictMono₀ hq).injective he
      omega
  refine ⟨separate, ?_⟩
  intro D
  constructor
  · intro h
    have hI : IsEmpty I := by
      refine ⟨fun i => ?_⟩
      apply (separate i).2
      rw [← h, eval_mul, (separate i).1, zero_mul]
    exact ⟨hI, by simpa [factor] using h⟩
  · rintro ⟨hI,rfl⟩
    simp [factor]
