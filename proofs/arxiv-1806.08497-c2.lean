import OMAStatements.S_arxiv_1806_08497_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_1806_08497_c2

private theorem evalFour (E : Counts) (n : ℕ) (a b c d : ℝ) :
    E n (fun x => a*x^6 + b*x^4 + c*x^2 + d) =
      a*moment E n 6 + b*moment E n 4 + c*moment E n 2 + d*moment E n 0 := by
  have e : (fun x : ℝ => a*x^6 + b*x^4 + c*x^2 + d) =
      a • (fun x : ℝ => x^6) + b • (fun x : ℝ => x^4) +
      c • (fun x : ℝ => x^2) + d • (fun x : ℝ => x^0) := by
    funext x
    simp [smul_eq_mul]
  rw [e]
  simp only [map_add,map_smul,smul_eq_mul,moment]

private theorem balanced (C B u v : ℝ) (hb : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ≤ v) (h' : v ≤ 2*u) :
    let K := B + 45*C^2
    2*(K*u^3) + 15*(C*u^2)*(C*v) + 15*(C*u)*(C*v^2) + 2*(K*v^3) ≤
      K*(u+v)^3 := by
  intro K
  have hk : 0 ≤ K := by unfold K; positivity
  have d : 3*(u^3+v^3) ≤ (u+v)^3 := by
    have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr h')
      (show 0 ≤ 2*v-u by linarith)) (add_nonneg hu hv)
    linarith
  have a : u*v*(u+v) ≤ (u+v)^3 := by
    nlinarith [mul_nonneg (mul_nonneg hu hv) (add_nonneg hu hv),
      pow_nonneg hu 3, pow_nonneg hv 3]
  have w := mul_le_mul_of_nonneg_left d hk
  have z := mul_le_mul_of_nonneg_left a (sq_nonneg C)
  have r := mul_nonneg hb (pow_nonneg (add_nonneg hu hv) 3)
  unfold K at w ⊢
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497_c2.main := by
  intro E C B hc hb pos symm conv mass m2 m4 init
  let K := B+45*C^2
  have pair : ∀ m (x : ℝ), E m (fun y => (x+y)^6) =
      moment E m 0*x^6 + (15*moment E m 2)*x^4 + (15*moment E m 4)*x^2 + moment E m 6 := by
    intro m x
    have e : (fun y : ℝ => (x+y)^6) + (fun y : ℝ => (x+ -y)^6) =
        fun y => 2*y^6 + (30*x^2)*y^4 + (30*x^4)*y^2 + 2*x^6 := by
      funext y
      rw [Pi.add_apply]
      ring
    have z := congrArg (E m) e
    rw [map_add, symm m (fun y => (x+y)^6), evalFour] at z
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n = 1
    · subst n
      rw [Nat.cast_one,one_pow,mul_one]
      nlinarith [sq_nonneg C]
    let i := n/2
    let j := n-i
    have hi : 0 < i := by unfold i; omega
    have hj : 0 < j := by unfold j i; omega
    have sum : i+j = n := by unfold j i; omega
    have lt1 : i ≤ j := by unfold j i; omega
    have lt2 : j ≤ 2*i := by unfold j i; omega
    have a := ih i (by omega) hi
    have b := ih j (by omega) hj
    have q := conv i j (fun x => x^6) (fun _ => by positivity)
    simp only [pair] at q
    rw [evalFour] at q
    have a₀ : 0 ≤ moment E i 0 := pos _ _ (fun x => by simp)
    have a₂ : 0 ≤ moment E i 2 := pos _ _ (fun x => sq_nonneg x)
    have a₄ : 0 ≤ moment E i 4 := pos _ _ (fun x => by positivity)
    have a₆ : 0 ≤ moment E i 6 := pos _ _ (fun x => by positivity)
    have c₁ := mul_le_mul (mass j hj) a a₆ (by norm_num)
    have c₂ := mul_le_mul (m2 j hj) (m4 i hi) a₄ (by positivity)
    have c₃ := mul_le_mul (m4 j hj) (m2 i hi) a₂ (by positivity)
    have c₄ := mul_le_mul b (mass i hi) a₀ (by positivity)
    rw [← sum, Nat.cast_add]
    apply le_trans q
    apply le_trans _ (balanced C B i j hb (by positivity) (by positivity)
      (Nat.cast_le.mpr lt1) (by exact_mod_cast lt2))
    linarith only [c₁,c₂,c₃,c₄]
