import OMAStatements.S_arxiv_2509_24609_c2
import Mathlib

/-
Route. Put `β = log_ω α` for `α ≠ 0`. Then `ω^β ≤ α < ω^(β+1)`, so `ω^(β+1) = ω^β * ω ≤ α * ω`, and
`α < ω^β * n` for some natural `n ≥ 1`, whence `α * ω ≤ ω^β * (n * ω) = ω^β * ω`. Since `ω` is a limit
ordinal it is not `β + 1`, so `α * ω ≠ ω^ω` (injectivity of `ω ^ ·`). `α * ω = ω = ω^1` forces `β = 0`,
i.e. `α < ω`.
-/

namespace K2_arxiv_2509_24609

open Ordinal Order

theorem one_lt_omega : (1 : Ordinal.{0}) < ω := by
  exact_mod_cast Ordinal.natCast_lt_omega0 1

theorem mul_omega_eq (α : Ordinal.{0}) (h : α ≠ 0) :
    α * ω = ω ^ succ (Ordinal.log ω α) := by
  set β := Ordinal.log ω α
  apply le_antisymm
  · have hlt : α < ω ^ succ β := Ordinal.lt_opow_succ_log_self one_lt_omega α
    obtain ⟨n, hn⟩ := (Ordinal.lt_omega0_opow_succ).1 hlt
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hn
      · exact h0
    calc α * ω ≤ ω ^ β * n * ω := mul_left_mono hn.le
      _ = ω ^ β * (n * ω) := by rw [mul_assoc]
      _ = ω ^ β * ω := by rw [Ordinal.natCast_mul_omega0 hn0]
      _ = ω ^ succ β := (Ordinal.opow_succ _ _).symm
  · calc ω ^ succ β = ω ^ β * ω := Ordinal.opow_succ _ _
      _ ≤ α * ω := mul_left_mono (Ordinal.opow_log_le_self ω h)

theorem ne_opow_omega (α : Ordinal.{0}) : α * ω ≠ ω ^ ω := by
  intro hα
  by_cases h : α = 0
  · subst h
    rw [zero_mul] at hα
    exact (Ordinal.opow_ne_zero ω Ordinal.omega0_ne_zero) hα.symm
  · rw [mul_omega_eq α h, Ordinal.opow_right_inj one_lt_omega] at hα
    have hlt : Ordinal.log ω α < ω :=
      lt_of_lt_of_eq (Order.lt_succ (Ordinal.log ω α)) hα
    have := Order.IsSuccLimit.succ_lt Ordinal.isSuccLimit_omega0 hlt
    rw [hα] at this
    exact lt_irrefl _ this

theorem omega_le (α : Ordinal.{0}) (h : α ≠ 0) : ω ≤ α * ω :=
  Ordinal.le_mul_right ω (pos_iff_ne_zero.2 h)

theorem eq_omega_iff (α : Ordinal.{0}) : α * ω = ω ↔ 0 < α ∧ α < ω := by
  constructor
  · intro hα
    have h0 : α ≠ 0 := by
      rintro rfl; rw [zero_mul] at hα; exact Ordinal.omega0_ne_zero hα.symm
    refine ⟨pos_iff_ne_zero.2 h0, ?_⟩
    have e := mul_omega_eq α h0
    rw [hα] at e
    have e2 : (ω : Ordinal.{0}) ^ (1 : Ordinal.{0}) = ω ^ succ (Ordinal.log ω α) := by
      rw [Ordinal.opow_one]; exact e
    rw [Ordinal.opow_right_inj one_lt_omega] at e2
    have hβ : Ordinal.log ω α = 0 := by
      have h1 : Ordinal.log ω α < 1 := by rw [e2]; exact Order.lt_succ (Ordinal.log ω α)
      exact Order.lt_one_iff.1 h1
    have := Ordinal.lt_opow_succ_log_self one_lt_omega α
    rw [hβ, Order.succ_eq_add_one, zero_add, Ordinal.opow_one] at this
    exact this
  · rintro ⟨h0, h1⟩
    exact Ordinal.mul_omega0 h0 h1

end K2_arxiv_2509_24609

open Ordinal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24609_c2.main := by
  intro α
  have hlt : α * ω < ω ↔ α = 0 := by
    constructor
    · intro h
      by_contra h0
      exact absurd (K2_arxiv_2509_24609.omega_le α h0) (not_le.2 h)
    · rintro rfl; rw [zero_mul]; exact Ordinal.omega0_pos
  refine ⟨K2_arxiv_2509_24609.mul_omega_eq α, K2_arxiv_2509_24609.ne_opow_omega α, hlt,
    K2_arxiv_2509_24609.eq_omega_iff α, ?_⟩
  rintro (h | h | h)
  · rw [hlt.1 h]; exact Ordinal.omega0_pos
  · exact ((K2_arxiv_2509_24609.eq_omega_iff α).1 h).2
  · exact absurd h (K2_arxiv_2509_24609.ne_opow_omega α)
