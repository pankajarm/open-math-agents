import OMAStatements.S_mo_281782_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_281782_c2

private theorem bitSum (a b : Bool) :
    ∑ z, w a z * w z b = if a = b then 1 else 0 := by
  have h : scale^2 = (1:ℂ)/2 := by
    have h₀ : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    unfold scale
    rw [div_pow, h₀]
    norm_num
  cases a <;> cases b <;> simp [w,sgn] <;> ring_nf <;> rw [h] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_281782_c2.main := by
  intro n
  have orth (x y : Fin n → Bool) :
      ∑ z, K x z * K z y = if x = y then 1 else 0 := by
    have e := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
      (fun i z => w (x i) z * w z (y i))
    simp_rw [Finset.prod_mul_distrib, bitSum] at e
    unfold K
    rw [← e, Fintype.prod_boole]
    simp only [← funext_iff]
  have inv (f : (Fin n → Bool) → ℂ) : transform (transform f) = f := by
    funext x
    unfold transform
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orth]
    simp
  refine ⟨?_, inv, ?_⟩
  · intro x y j
    have bit (a b : Bool) : w (!a) b = sgn b * w a b := by
      cases a <;> cases b <;> simp [w,sgn]
    unfold K
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => w (x i) (y i)) (Finset.mem_univ j)]
    simp only [toggle, if_true, bit, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    exact fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  intro a b
  have h : transform (psi a b) = dual a b := by
    funext x
    have e := Fintype.prod_sum (κ := fun _ : Fin n => Bool)
      (fun i z => w (x i) z * (if z then b i else a i))
    simp_rw [Finset.prod_mul_distrib] at e
    unfold transform K psi dual
    rw [← e]
    apply Finset.prod_congr rfl
    intro i _
    cases hx : x i <;> simp [w,sgn] <;> ring
  exact ⟨h, h ▸ inv (psi a b)⟩
