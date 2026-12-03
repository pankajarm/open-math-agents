import OMAStatements.S_mo_338650
import Mathlib

namespace OMA.W204

open OMA.S_mo_338650

theorem eval_pos : ∀ e : Expr, 1 ≤ e.eval
  | .one => by simp [Expr.eval]
  | .add a b => by have := eval_pos a; simp [Expr.eval]; omega
  | .mul a b => by
      have := eval_pos a; have := eval_pos b; simp only [Expr.eval]; nlinarith

theorem ones_pos : ∀ e : Expr, 1 ≤ e.ones
  | .one => by simp [Expr.ones]
  | .add a b => by have := ones_pos a; simp [Expr.ones]; omega
  | .mul a b => by have := ones_pos a; simp [Expr.ones]; omega

theorem key_add (a b x y : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h1 : a ^ 3 ≤ 3 ^ x) (h2 : b ^ 3 ≤ 3 ^ y) : (a + b) ^ 3 ≤ 3 ^ (x + y) := by
  rw [pow_add]
  have h3x : 3 ≤ 3 ^ x := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have h3y : 3 ≤ 3 ^ y := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) hy
  have gen : ∀ a b x y : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ x → 1 ≤ y → a ≤ b → a ^ 3 ≤ 3 ^ x →
      b ^ 3 ≤ 3 ^ y → 3 ≤ 3 ^ x → 3 ≤ 3 ^ y → (a + b) ^ 3 ≤ 3 ^ x * 3 ^ y := by
    intro a b x y ha hb hx hy hab h1 h2 h3x h3y
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · have : a = 1 := by omega
      subst this
      rcases Nat.lt_or_ge b 3 with hb3 | hb3
      · interval_cases b
        · nlinarith
        · have hy2 : 2 ≤ y := by
            by_contra hc
            interval_cases y <;> simp_all
          have : 9 ≤ 3 ^ y := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) hy2
          nlinarith
      · have : (1 + b) ^ 3 ≤ 3 * b ^ 3 := by
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
          ring_nf
          nlinarith [Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 2), Nat.zero_le c]
        nlinarith
    · have hb2 : 2 ≤ b := by omega
      have hab' : a + b ≤ a * b := by nlinarith
      calc (a + b) ^ 3 ≤ (a * b) ^ 3 := Nat.pow_le_pow_left hab' 3
        _ = a ^ 3 * b ^ 3 := by ring
        _ ≤ 3 ^ x * 3 ^ y := Nat.mul_le_mul h1 h2
  rcases le_total a b with hab | hab
  · exact gen a b x y ha hb hx hy hab h1 h2 h3x h3y
  · rw [add_comm a b, mul_comm]; exact gen b a y x hb ha hy hx hab h2 h1 h3y h3x

theorem lower : ∀ e : Expr, e.eval ^ 3 ≤ 3 ^ e.ones
  | .one => by simp [Expr.eval, Expr.ones]
  | .add a b => by
      simp only [Expr.eval, Expr.ones]
      exact key_add _ _ _ _ (eval_pos a) (eval_pos b) (ones_pos a) (ones_pos b) (lower a) (lower b)
  | .mul a b => by
      simp only [Expr.eval, Expr.ones]
      rw [mul_pow, pow_add]; exact Nat.mul_le_mul (lower a) (lower b)

def two : Expr := .add .one .one

theorem upper : ∀ n : ℕ, 2 ≤ n → ∃ e : Expr, e.eval = n ∧ 2 ^ e.ones ≤ n ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · interval_cases n
      · exact ⟨two, by simp [two, Expr.eval], by simp [two, Expr.ones]⟩
      · exact ⟨.add two .one, by simp [two, Expr.eval], by simp [two, Expr.ones]⟩
    · obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
      · obtain ⟨e, he, hb⟩ := ih m (by omega) (by omega)
        refine ⟨.mul two e, by simp [two, Expr.eval, he]; omega, ?_⟩
        simp only [two, Expr.ones]
        rw [hm, pow_add]
        have : (2:ℕ) ^ (1 + 1) = 4 := by norm_num
        rw [this]
        have : (2 * m) ^ 3 = 8 * m ^ 3 := by ring
        rw [this]
        calc 4 * 2 ^ e.ones ≤ 4 * m ^ 3 := Nat.mul_le_mul_left 4 hb
          _ ≤ 8 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      · obtain ⟨e, he, hb⟩ := ih m (by omega) (by omega)
        refine ⟨.add (.mul two e) .one, by simp [two, Expr.eval, he]; omega, ?_⟩
        simp only [two, Expr.ones]
        rw [hm]
        have : (2:ℕ) ^ (1 + 1 + e.ones + 1) = 8 * 2 ^ e.ones := by ring
        rw [this]
        have : 8 * m ^ 3 ≤ (2 * m + 1) ^ 3 := by nlinarith
        nlinarith

end OMA.W204

open OMA.S_mo_338650 in
theorem OMA.solution : type_of% @OMA.S_mo_338650.main := by
  refine ⟨fun e => ?_, fun n hn => ?_⟩
  · have h1 := OMA.W204.lower e
    have hp : (0:ℝ) < e.eval := by exact_mod_cast OMA.W204.eval_pos e
    have h2 : ((e.eval : ℝ)) ^ 3 ≤ (3:ℝ) ^ e.ones := by exact_mod_cast h1
    have h3 : Real.logb 3 ((e.eval : ℝ) ^ 3) ≤ Real.logb 3 ((3:ℝ) ^ e.ones) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
    push_cast at h3; linarith
  · obtain ⟨e, he, hb⟩ := OMA.W204.upper n hn
    refine ⟨e, he, ?_⟩
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2 : (2:ℝ) ^ e.ones ≤ (n : ℝ) ^ 3 := by exact_mod_cast hb
    have h3 : Real.logb 2 ((2:ℝ) ^ e.ones) ≤ Real.logb 2 ((n : ℝ) ^ 3) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
    push_cast at h3; linarith
