import OMAStatements.S_mo_335204_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_335204_c2

open Finset

private theorem quant (n : ℕ) (hn : 0 < n) (x z : ℝ) (hx : 0 < x) :
    (z - approx n x z)^2 ≤ x^2 ∨
    (((n:ℝ)*x)^2 ≤ z^2 ∧ (z - approx n x z)^2 ≤ z^2) := by
  let s := (range (2*n)).filter (fun i => level n x i ≤ z)
  let k := s.card
  have hk : k ≤ 2*n := by
    simpa using card_le_card (filter_subset (fun i => level n x i ≤ z) (range (2*n)))
  have mon : Monotone (level n x) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hij) _) hx.le
  have left (h : 0 < k) : level n x (k-1) ≤ z := by
    by_contra bad
    have sub : s ⊆ range (k-1) := by
      intro i hi
      apply mem_range.mpr
      apply lt_of_not_ge
      intro he
      exact bad ((mon he).trans (mem_filter.mp hi).2)
    have q := card_le_card sub
    rw [card_range] at q
    change k ≤ k-1 at q
    omega
  have right (h : k < 2*n) : z < level n x k := by
    by_contra bad
    have sub : range (k+1) ⊆ s := by
      intro i hi
      have q := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mon (by omega : i ≤ k)).trans (le_of_not_gt bad)⟩
    have q := card_le_card sub
    rw [card_range] at q
    change k+1 ≤ k at q
    omega
  have form : approx n x z = level n x k := rfl
  rw [form]
  have nx : 0 < (n:ℝ)*x := by positivity
  by_cases h0 : k = 0
  · have u := right (by omega)
    rw [h0] at u ⊢
    simp [level] at u ⊢
    right
    constructor <;> nlinarith
  have lower := left (by omega)
  unfold level at lower
  rw [Nat.cast_sub (by omega),Nat.cast_one] at lower
  by_cases h : z ≤ level n x k
  · left
    unfold level at h ⊢
    exact sq_le_sq' (by linarith) (by linarith)
  have e : k = 2*n := by
    by_contra ne
    exact h (right (by omega)).le
  rw [e] at h ⊢
  have v : level n x (2*n) = n*x := by simp only [level,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [v] at h ⊢
  right
  constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_335204_c2.main := by
  intro n q p F b C y hn _ A B χ var compare best x hx
  let L := ((n:ℝ)*x)^2
  have pos : 0 < L^q := by unfold L; positivity
  have pw (z : ℝ) : (z - approx n x z)^2 ≤ x^2 + (1/L^q)*(z^2 * (z^2)^q) := by
    rcases quant n hn x z hx with h|⟨h,k⟩
    · exact le_trans h (le_add_of_nonneg_right (by positivity))
    have e : L^q ≤ (z^2)^q := pow_le_pow_left₀ (sq_nonneg _) h q
    apply le_trans k
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg x))
    rw [one_div,inv_mul_eq_div]
    apply (le_div_iff₀ pos).mpr
    exact mul_le_mul_of_nonneg_left e (sq_nonneg _)
  have hv := var x hx
  have bound := compare x _ _ hx (sq_nonneg x) (by positivity : 0 ≤ 1/L^q) pw
  have complete : 1 - χ x ≤ 1-2*x*A x + x^2*(B x+(b x)^2) := by
    unfold χ
    field_simp
    nlinarith only [sq_nonneg (A x - x*B x),
      mul_nonneg hv.le (sq_nonneg (x*b x))]
  have rate := le_trans (sub_le_sub_left (best x hx) 1) (le_trans complete bound)
  refine ⟨pw,rate,?_⟩
  intro opt
  have balance : 1/L^q = x^2 := by
    apply (div_eq_iff pos.ne').mpr
    apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
    rw [mul_one]
    apply Eq.trans opt.symm
    rw [pow_succ]
    unfold L
    ring
  rw [balance] at rate
  linarith only [rate]
