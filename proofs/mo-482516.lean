import OMAStatements.S_mo_482516
import Mathlib
-- Credit: @pankajarm

open Polynomial OMA.S_mo_482516

namespace OMA.X176b

def toP (p : ℤ[X]) : Poly := fun k => p.coeff k

theorem sumRange_eq (m : ℕ) (h : ℕ → ℤ) : sumRange m h = ∑ i ∈ Finset.range m, h i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem polyMul_toP (p q : ℤ[X]) : polyMul (toP p) (toP q) = toP (p * q) := by
  funext k
  simp only [polyMul, toP, sumRange_eq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem polyDeriv_toP (p : ℤ[X]) : polyDeriv (toP p) = toP (derivative p) := by
  funext k
  simp only [polyDeriv, toP, Polynomial.coeff_derivative]
  push_cast; ring

theorem polyAdd_toP (p q : ℤ[X]) : polyAdd (toP p) (toP q) = toP (p + q) := by
  funext k; simp [polyAdd, toP]

theorem polySub_toP (p q : ℤ[X]) : polySub (toP p) (toP q) = toP (p - q) := by
  funext k; simp [polySub, toP]

theorem polyScale_toP (c : ℤ) (p : ℤ[X]) : polyScale c (toP p) = toP (C c * p) := by
  funext k; simp [polyScale, toP]

theorem polyConst_toP (c : ℤ) : polyConst c = toP (C c) := by
  funext k; simp only [polyConst, toP, Polynomial.coeff_C]

theorem polyMonomial_toP (d : ℕ) : polyMonomial d = toP (X ^ d) := by
  funext k; simp [polyMonomial, toP, Polynomial.coeff_X_pow]

theorem polyMulX_toP (p : ℤ[X]) : polyMulX (toP p) = toP (X * p) := by
  funext k
  cases k with
  | zero => simp [polyMulX, toP]
  | succ k => simp [polyMulX, toP, Polynomial.coeff_X_mul]

theorem slOp_toP (s t p : ℤ[X]) :
    slOp (toP s) (toP t) (toP p) = toP (s * derivative (derivative p) + t * derivative p) := by
  simp only [slOp, polyDeriv_toP, polyMul_toP, polyAdd_toP]

/-! Hermite -/

noncomputable def He : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * He (n + 1) - ((n + 1 : ℕ) : ℤ[X]) * He n

theorem hermite_eq : ∀ n, OMA.S_mo_482516.hermite n = toP (He n)
  | 0 => by rw [OMA.S_mo_482516.hermite, He, polyConst_toP, map_one]
  | 1 => by rw [OMA.S_mo_482516.hermite, He, polyMonomial_toP, pow_one]
  | n + 2 => by
    rw [OMA.S_mo_482516.hermite, He, hermite_eq (n + 1), hermite_eq n, polyMulX_toP, polyScale_toP,
      polySub_toP]
    simp only [map_natCast]

theorem He_deriv : ∀ n, derivative (He (n + 1)) = ((n + 1 : ℕ) : ℤ[X]) * He n
  | 0 => by simp [He]
  | 1 => by simp [He]; ring
  | n + 2 => by
    have h1 := He_deriv (n + 1)
    have h0 := He_deriv n
    have e2 : He (n + 3) = X * He (n + 2) - ((n + 2 : ℕ) : ℤ[X]) * He (n + 1) := rfl
    have e1 : He (n + 2) = X * He (n + 1) - ((n + 1 : ℕ) : ℤ[X]) * He n := rfl
    have d : derivative (He (n + 3)) = He (n + 2) + X * derivative (He (n + 2))
        - ((n + 2 : ℕ) : ℤ[X]) * derivative (He (n + 1)) := by
      rw [e2]; simp only [derivative_mul, derivative_sub, derivative_X, derivative_natCast]; ring
    rw [d, h1, h0]
    push_cast at e1 ⊢
    linear_combination (-(n : ℤ[X]) - 2) * e1

theorem He_eigen (n : ℕ) :
    derivative (derivative (He n)) - X * derivative (He n) = -(n : ℤ[X]) * He n := by
  rcases n with _ | _ | n
  · simp [He]
  · simp [He]
  · rw [He_deriv (n + 1), derivative_mul, derivative_natCast, zero_mul, zero_add, He_deriv n,
      He]
    push_cast; ring

/-! Chebyshev -/

noncomputable def Tc : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * (X * Tc (n + 1)) - Tc n

noncomputable def Uc : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 => C 2 * (X * Uc (n + 1)) - Uc n

theorem chebT_eq : ∀ n, chebT n = toP (Tc n)
  | 0 => by rw [chebT, Tc, polyConst_toP, map_one]
  | 1 => by rw [chebT, Tc, polyMonomial_toP, pow_one]
  | n + 2 => by
    rw [chebT, Tc, chebT_eq (n + 1), chebT_eq n, polyMulX_toP, polyScale_toP, polySub_toP]

theorem chebU_eq : ∀ n, chebU n = toP (Uc n)
  | 0 => by rw [chebU, Uc, polyConst_toP, map_one]
  | 1 => by rw [chebU, Uc, polyMonomial_toP, pow_one, polyScale_toP]
  | n + 2 => by
    rw [chebU, Uc, chebU_eq (n + 1), chebU_eq n, polyMulX_toP, polyScale_toP, polySub_toP]

theorem Tc_F : ∀ n, (1 - X ^ 2) * derivative (Tc (n + 1)) =
    ((n + 1 : ℕ) : ℤ[X]) * (Tc n - X * Tc (n + 1))
  | 0 => by simp [Tc]; ring
  | 1 => by
    have c2 : (C 2 : ℤ[X]) = 2 := by simp
    simp only [Tc, c2, derivative_mul, derivative_sub, derivative_X, derivative_ofNat,
      derivative_one]
    push_cast; ring
  | n + 2 => by
    have h1 := Tc_F (n + 1)
    have h0 := Tc_F n
    have e2 : Tc (n + 3) = C 2 * (X * Tc (n + 2)) - Tc (n + 1) := rfl
    have e1 : Tc (n + 2) = C 2 * (X * Tc (n + 1)) - Tc n := rfl
    have d : derivative (Tc (n + 3)) = C 2 * Tc (n + 2) + C 2 * X * derivative (Tc (n + 2))
        - derivative (Tc (n + 1)) := by
      rw [e2]; simp only [derivative_mul, derivative_sub, derivative_X, derivative_C]; ring
    rw [d]
    have c2 : (C 2 : ℤ[X]) = 2 := by simp
    rw [c2] at e1 e2 ⊢
    push_cast at h1 h0 ⊢
    linear_combination (2 * X) * h1 - h0 - ((n : ℤ[X]) + 1) * e1 + ((n : ℤ[X]) + 3) * X * e2


theorem Tc_eigen : ∀ n, (1 - X ^ 2) * derivative (derivative (Tc n)) - X * derivative (Tc n)
    = -((n : ℤ[X]) * (n : ℤ[X])) * Tc n
  | 0 => by simp [Tc]
  | 1 => by simp [Tc]
  | n + 2 => by
    have E1 := Tc_eigen (n + 1)
    have E0 := Tc_eigen n
    have F := Tc_F n
    have e1 : Tc (n + 2) = C 2 * (X * Tc (n + 1)) - Tc n := rfl
    have c2 : (C 2 : ℤ[X]) = 2 := by simp
    rw [c2] at e1
    have d1 : derivative (Tc (n + 2)) = 2 * Tc (n + 1) + 2 * X * derivative (Tc (n + 1))
        - derivative (Tc n) := by
      rw [e1]; simp only [derivative_mul, derivative_sub, derivative_X, derivative_ofNat]; ring
    have d2 : derivative (derivative (Tc (n + 2))) = 4 * derivative (Tc (n + 1))
        + 2 * X * derivative (derivative (Tc (n + 1))) - derivative (derivative (Tc n)) := by
      rw [d1]; simp only [derivative_mul, derivative_sub, derivative_add, derivative_X,
        derivative_ofNat]; ring
    rw [d2, d1, e1]
    push_cast at E1 E0 F ⊢
    linear_combination (2 * X) * E1 - E0 + 4 * F

/-! Laguerre -/

noncomputable def La : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 1 - X
  | n + 2 => ((2 * n + 3 : ℕ) : ℤ[X]) * La (n + 1) - X * La (n + 1)
      - (((n + 1) * (n + 1) : ℕ) : ℤ[X]) * La n

theorem laguerre_eq : ∀ n, laguerreInt n = toP (La n)
  | 0 => by rw [laguerreInt, La, polyConst_toP, map_one]
  | 1 => by rw [laguerreInt, La, polyConst_toP, polyMonomial_toP, polySub_toP, map_one, pow_one]
  | n + 2 => by
    rw [laguerreInt, La, laguerre_eq (n + 1), laguerre_eq n, polyMulX_toP, polyScale_toP,
      polyScale_toP, polySub_toP, polySub_toP]
    simp only [map_natCast]

theorem La_AB : ∀ n,
    (derivative (La (n + 1)) - ((n : ℤ[X]) + 1) * derivative (La n) = -((n : ℤ[X]) + 1) * La n) ∧
    (X * derivative (La (n + 1)) = ((n : ℤ[X]) + 1) * La (n + 1)
      - ((n : ℤ[X]) + 1) * ((n : ℤ[X]) + 1) * La n)
  | 0 => by constructor <;> simp [La]
  | n + 1 => by
    obtain ⟨hA, hB⟩ := La_AB n
    have e : La (n + 2) = ((2 * n + 3 : ℕ) : ℤ[X]) * La (n + 1) - X * La (n + 1)
      - (((n + 1) * (n + 1) : ℕ) : ℤ[X]) * La n := rfl
    have d : derivative (La (n + 2)) = ((2 * n + 3 : ℕ) : ℤ[X]) * derivative (La (n + 1))
        - La (n + 1) - X * derivative (La (n + 1))
        - (((n + 1) * (n + 1) : ℕ) : ℤ[X]) * derivative (La n) := by
      rw [e]; simp only [derivative_mul, derivative_sub, derivative_X, derivative_natCast]; ring
    push_cast at e d ⊢
    have hA' : derivative (La (n + 2)) - ((n : ℤ[X]) + 2) * derivative (La (n + 1)) =
        -((n : ℤ[X]) + 2) * La (n + 1) := by
      rw [d]; linear_combination (-1 : ℤ[X]) * hB + ((n : ℤ[X]) + 1) * hA
    refine ⟨by linear_combination hA', ?_⟩
    linear_combination X * hA' + ((n : ℤ[X]) + 2) * hB - ((n : ℤ[X]) + 2) * e

theorem La_eigen (n : ℕ) : X * derivative (derivative (La n)) + (1 - X) * derivative (La n)
    = -(n : ℤ[X]) * La n := by
  rcases n with _ | n
  · simp [La]
  · obtain ⟨hA, hB⟩ := La_AB n
    have dB := congrArg derivative hB
    simp only [derivative_mul, derivative_X, derivative_sub, derivative_natCast,
      derivative_add, derivative_one, one_mul, zero_mul, zero_add, add_zero, mul_zero] at dB
    push_cast
    linear_combination dB + ((n : ℤ[X]) + 1) * hA - hB


/-! Chebyshev generating functions -/

noncomputable def Dn : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C (-2) * X
  | 2 => 1
  | _ + 3 => 0

theorem chebDenom_eq : ∀ j, chebDenom j = toP (Dn j)
  | 0 => by rw [chebDenom, Dn, polyConst_toP, map_one]
  | 1 => by rw [chebDenom, Dn, polyMonomial_toP, pow_one, polyScale_toP]
  | 2 => by rw [chebDenom, Dn, polyConst_toP, map_one]
  | j + 3 => by rw [chebDenom, Dn, polyConst_toP, map_zero]

theorem toP_zero_of {p : ℤ[X]} (h : p = 0) (k : ℕ) : toP p k = 0 := by
  rw [h]; simp [toP]

theorem toP_congr {p q : ℤ[X]} (h : p = q) (k : ℕ) : toP p k = toP q k := by rw [h]

theorem fps_eq (A : ℕ → ℤ[X]) (A' : FPS) (hA : ∀ n, A' n = toP (A n)) (n : ℕ) :
    fpsMul chebDenom A' n = toP (∑ j ∈ Finset.range (n + 1), Dn j * A (n - j)) := by
  funext k
  simp only [fpsMul, sumRange_eq, chebDenom_eq, hA, polyMul_toP]
  simp only [toP, Polynomial.finsetSum_coeff]

theorem sum_three (A : ℕ → ℤ[X]) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2 + 1), Dn j * A (m + 2 - j) =
      A (m + 2) + C (-2) * X * A (m + 1) + A m := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∑ j ∈ Finset.range m, Dn (j + 1 + 1 + 1) * A (m + 2 - (j + 1 + 1 + 1)) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [show j + 1 + 1 + 1 = j + 3 by ring, Dn, zero_mul])
  rw [h0]
  simp only [Dn, zero_add, one_mul]
  have e1 : m + 2 - (0 + 1) = m + 1 := by omega
  have e2 : m + 2 - (0 + 1 + 1) = m := by omega
  rw [e1, e2, Nat.sub_zero]
  ring

/-! Coefficient level -/

theorem polyMul_single (p : Poly) (m : ℕ) (c : ℤ) (k : ℕ) :
    polyMul p (fun j => if j = m then c else 0) k = if m ≤ k then p (k - m) * c else 0 := by
  simp only [polyMul, sumRange_eq]
  split_ifs with h
  · rw [Finset.sum_eq_single (k - m)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega), mul_zero]
    · intro h'
      rw [Finset.mem_range] at h'
      omega
  · apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by omega), mul_zero]

theorem polyDeriv_single_succ (m : ℕ) (c : ℤ) :
    polyDeriv (fun j => if j = m + 1 then c else 0) =
      fun k => if k = m then ((m + 1 : ℕ) : ℤ) * c else 0 := by
  funext k
  simp only [polyDeriv]
  by_cases h : k = m
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

theorem polyDeriv_single_zero (c : ℤ) :
    polyDeriv (fun j => if j = 0 then c else 0) = fun k => if k = 0 then (0 : ℤ) else 0 := by
  funext k
  simp [polyDeriv]

theorem slOp_mono (σ τ : Poly) (n k : ℕ) :
    slOp σ τ (polyMonomial n) k =
      (if n ≤ k + 2 then σ (k + 2 - n) * ((n : ℤ) * ((n : ℤ) - 1)) else 0) +
      (if n ≤ k + 1 then τ (k + 1 - n) * (n : ℤ) else 0) := by
  rcases n with _ | _ | m
  · have e : polyMonomial 0 = fun j => if j = 0 then (1 : ℤ) else 0 := rfl
    simp only [slOp, polyAdd, e, polyDeriv_single_zero, polyMul_single]
    simp
  · have e : polyMonomial (0 + 1) = fun j => if j = 0 + 1 then (1 : ℤ) else 0 := rfl
    simp only [slOp, polyAdd, e, polyDeriv_single_succ, polyDeriv_single_zero, polyMul_single]
    simp
  · have e : polyMonomial (m + 1 + 1) = fun j => if j = m + 1 + 1 then (1 : ℤ) else 0 := rfl
    simp only [slOp, polyAdd, e, polyDeriv_single_succ, polyMul_single]
    have h1 : (m ≤ k) ↔ (m + 1 + 1 ≤ k + 2) := by omega
    have h2 : (m + 1 ≤ k) ↔ (m + 1 + 1 ≤ k + 1) := by omega
    have h3 : k + 2 - (m + 1 + 1) = k - m := by omega
    have h4 : k + 1 - (m + 1 + 1) = k - (m + 1) := by omega
    simp only [h1, h2]
    rw [h3, h4]
    split_ifs <;> push_cast <;> ring

theorem part1 (σ τ : Poly) (h1 : degLe (slOp σ τ (polyMonomial 1)) 1)
    (h2 : degLe (slOp σ τ (polyMonomial 2)) 2) : degLe τ 1 ∧ degLe σ 2 := by
  have hτ : degLe τ 1 := by
    intro k hk
    have := h1 k hk
    rw [slOp_mono] at this
    simpa [show 1 ≤ k + 1 by omega, show k + 1 - 1 = k by omega] using this
  refine ⟨hτ, ?_⟩
  intro k hk
  have := h2 k hk
  rw [slOp_mono, if_pos (by omega), if_pos (by omega), hτ (k + 1 - 2) (by omega),
    show k + 2 - 2 = k by omega] at this
  push_cast at this
  linarith

theorem part2 (σ τ : Poly) (n : ℕ) (hσ : degLe σ 2) (hτ : degLe τ 1) :
    degLe (slOp σ τ (polyMonomial n)) n ∧
      slOp σ τ (polyMonomial n) n = ((n : Int) * ((n : Int) - 1)) * σ 2 + (n : Int) * τ 1 := by
  constructor
  · intro k hk
    rw [slOp_mono, if_pos (by omega), if_pos (by omega), hσ _ (by omega), hτ _ (by omega)]
    ring
  · rw [slOp_mono, if_pos (by omega), if_pos (by omega), show n + 2 - n = 2 by omega,
      show n + 1 - n = 1 by omega]
    ring

end OMA.X176b

open OMA.X176b in
theorem OMA.solution : type_of% @OMA.S_mo_482516.main := by
  refine ⟨part1, part2, ?_, ?_, ?_, ?_⟩
  · intro n k
    constructor
    · rw [hermite_eq, hermite_eq, polyDeriv_toP, polyScale_toP, He_deriv]
      simp only [map_natCast]
    · rw [hermite_eq, polyConst_toP, polyMonomial_toP, polyScale_toP, slOp_toP, polyScale_toP]
      refine toP_congr ?_ k
      simp only [map_one, map_neg, map_natCast, pow_one, one_mul]
      linear_combination He_eigen n
  · intro n k
    refine ⟨?_, ?_, ?_⟩
    · rw [chebT_eq, polyConst_toP, polyMonomial_toP, polySub_toP, polyMonomial_toP,
        polyScale_toP, slOp_toP, polyScale_toP]
      refine toP_congr ?_ k
      simp only [map_one, map_neg, map_mul, map_natCast, pow_one, one_mul]
      linear_combination Tc_eigen n
    · have c2 : (C (-2) : ℤ[X]) = -2 := by simp
      have c2' : (C 2 : ℤ[X]) = 2 := by simp
      rw [fps_eq Uc _ chebU_eq]
      rcases n with _ | _ | m
      · simp [Dn, Uc, polyConst_toP, toP]
      · rw [if_neg (by omega)]
        apply toP_zero_of
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
          Nat.sub_zero, Dn, Uc]
        rw [c2, c2']; ring
      · rw [sum_three, if_neg (by omega)]
        apply toP_zero_of
        have : Uc (m + 2) = C 2 * (X * Uc (m + 1)) - Uc m := rfl
        rw [this, c2, c2']; ring
    · have c2 : (C (-2) : ℤ[X]) = -2 := by simp
      have c2' : (C 2 : ℤ[X]) = 2 := by simp
      rw [fps_eq Tc _ chebT_eq]
      rcases n with _ | _ | m
      · simp [Dn, Tc, polyConst_toP, toP]
      · rw [if_neg (by omega), if_pos (by omega), polyMonomial_toP, polyScale_toP]
        refine toP_congr ?_ k
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
          Nat.sub_zero, Dn, Tc, map_neg, map_one, pow_one]
        rw [c2']; ring
      · rw [sum_three, if_neg (by omega), if_neg (by omega)]
        apply toP_zero_of
        have : Tc (m + 2) = C 2 * (X * Tc (m + 1)) - Tc m := rfl
        rw [this, c2, c2']; ring
  · intro n k
    constructor
    · rw [laguerre_eq, laguerre_eq, polyDeriv_toP, polyDeriv_toP, polyScale_toP, polySub_toP,
        polyScale_toP]
      refine toP_congr ?_ k
      simp only [map_neg, map_natCast]
      push_cast
      linear_combination (La_AB n).1
    · rw [laguerre_eq, polyConst_toP, polyMonomial_toP, polySub_toP, slOp_toP, polyScale_toP]
      refine toP_congr ?_ k
      simp only [map_one, map_neg, map_natCast, pow_one]
      linear_combination La_eigen n
  · decide
