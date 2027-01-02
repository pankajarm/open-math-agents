import OMAStatements.S_mo_269415_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_269415_c2

private theorem separate {i j : ℤ} (h : (2:ℂ)^i = 2^j) : i = j := by
  have hr : (2:ℝ)^i = 2^j := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h
  exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hr

theorem OMA.solution : type_of% @OMA.S_mo_269415_c2.main := by
  intro I s d u
  have check (v : I → ℤ) : compatible s d u v ↔ ∀ i, v i = u i - s*d i := by
    constructor
    · intro h i
      have e := congrArg (fun x : Patch I => x.2 i)
        (h 2 (by norm_num) (1,fun _ => 1) one_ne_zero)
      simp only [glue, chart, fibre, mul_one, one_zpow, ← zpow_mul,
        ← zpow_add₀ (by norm_num : (2:ℂ) ≠ 0)] at e
      rw [← separate e]
      ring
    · intro h t ht x hx
      apply Prod.ext
      · simp [glue, chart, zpow_neg, mul_comm]
      · funext i
        simp only [glue, chart, fibre, h, mul_zpow, ← zpow_mul, sub_eq_add_neg,
          zpow_add₀ ht, mul_neg]
        ring
  refine ⟨?_, ?_, ?_, ?_, check, ?_⟩
  · rintro ⟨z,v⟩
    simp [chart]
    funext i
    simp [fibre]
  · intro t r _ _ x
    apply Prod.ext
    · simp [chart, mul_zpow, mul_assoc]
    · funext i
      simp [chart, fibre, mul_zpow, mul_assoc]
  · intro t a x y
    funext i
    simp [fibre]
    ring
  · intro x hx
    apply Prod.ext
    · simp [glue]
    · funext i
      simp only [glue, fibre, inv_zpow, ← mul_assoc]
      rw [inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul]
  · refine ⟨fun i => u i - s*d i, (check _).mpr (fun _ => rfl), ?_⟩
    exact fun v hv => funext ((check v).mp hv)
