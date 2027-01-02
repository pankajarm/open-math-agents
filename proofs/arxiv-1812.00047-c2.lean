import OMAStatements.S_arxiv_1812_00047_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1812_00047_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00047_c2.main := by
  intro G K _ _ _ _ q n hq card χ ψ P
  constructor
  · intro eq
    subst ψ
    have same (g : G) : χ g * χ g⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h : (q : K) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have h1 : (q : K) + 1 ≠ 0 := by exact_mod_cast (show q + 1 ≠ 0 by omega)
    dsimp [P, degree]
    simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_succ]
    field_simp
  · intro ne
    let S := ∑ g : G, χ g * ψ g⁻¹
    have hz : S = 0 := by
      by_contra hn
      apply ne
      ext a
      apply mul_right_cancel₀ hn
      unfold S
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft a)
      intro g
      change χ a * (χ g * ψ g⁻¹) = ψ a * (χ (a*g) * ψ (a*g)⁻¹)
      rw [mul_inv_rev, map_mul, map_mul]
      have e : ψ a * ψ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc
        _ = (ψ a * ψ a⁻¹) * (χ a * (χ g * ψ g⁻¹)) := by rw [e, one_mul]
        _ = _ := by ring
    change degree K q * (S / (q : K) ^ (n+1)) = 0
    rw [hz, zero_div, mul_zero]
