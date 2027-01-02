import OMAStatements.S_mo_513401_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_513401_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_513401_c2.main := by
  intro V _ _ X D s M xl xr ibp a b f g hf hg n
  unfold QuarterEquation at hf hg
  let u := s + (n : ℂ) + 1
  have lf (w : V) : M n (D (D f)) w =
      1/4 * M (n+2) f w - 1/4 * M (n+1) f w - (a : ℂ)^2 * M n f w := by
    rw [hf]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, xl]
  have rg (v : V) : M n v (D (D g)) =
      1/4 * M (n+2) v g - 1/4 * M (n+1) v g - (b : ℂ)^2 * M n v g := by
    rw [hg]
    simp only [map_sub, map_smul, smul_eq_mul, xr]
  have h₀ := ibp n f g
  have h₁ := ibp n (D f) g
  have h₂ := ibp n f (D g)
  have h₃ := ibp n (D f) (D g)
  have h₄ := ibp (n+1) f g
  have h₅ := ibp (n+2) f g
  rw [lf] at h₁
  rw [rg] at h₂
  rw [lf, rg] at h₃
  rw [Nat.cast_add, Nat.cast_one] at h₄
  rw [Nat.cast_add, Nat.cast_ofNat] at h₅
  dsimp only
  linear_combination
    (u^2 + (a : ℂ)^2 - (b : ℂ)^2) * h₁ +
    (u^2 - (a : ℂ)^2 + (b : ℂ)^2) * h₂ -
    2*u * h₃ + (u/2) * h₅ - (u/2) * h₄ -
    (u^3 + u*((a : ℂ)^2 + (b : ℂ)^2)) * h₀
