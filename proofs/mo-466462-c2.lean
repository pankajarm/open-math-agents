import OMAStatements.S_mo_466462_c2
import Mathlib

namespace W2M466462
open Finset

lemma split (x y : ℕ) : OMA.S_mo_466462_c2.theta (x + y) - OMA.S_mo_466462_c2.theta x =
    ∑ p ∈ (Ico (x + 1) (x + y + 1)).filter Nat.Prime, Real.log p := by
  unfold OMA.S_mo_466462_c2.theta
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_Ico_consecutive _ (m := 0) (n := x + 1) (k := x + y + 1)
    (by omega) (by omega)]
  ring

/-- Adapted from the proof of Mathlib's `primorial_add_dvd` (Mathlib, Apache 2.0 licence). -/
lemma prod_dvd (x y : ℕ) (h : y ≤ x) :
    ∏ p ∈ (Ico (x + 1) (x + y + 1)).filter Nat.Prime, p ∣ (x + y).choose y := by
  rw [← Nat.choose_symm_add]
  exact prod_primes_dvd _ (fun _ hk ↦ (mem_filter.1 hk).2.prime) fun p hp ↦ by
    rw [mem_filter, mem_Ico] at hp
    exact hp.2.dvd_choose_add hp.1.1 (h.trans_lt (x.lt_succ_self.trans_le hp.1.1))
      (Nat.lt_succ_iff.1 hp.1.2)

lemma upper (x y : ℕ) (hy : 1 ≤ y) (h : y ≤ x) :
    OMA.S_mo_466462_c2.theta (x + y) - OMA.S_mo_466462_c2.theta x ≤
      (y : ℝ) * (1 + Real.log (((x : ℝ) + y) / y)) := by
  rw [split]
  set s := (Ico (x + 1) (x + y + 1)).filter Nat.Prime with hs
  have hne : ∀ p ∈ s, ((p : ℕ) : ℝ) ≠ 0 := fun p hp => by
    have := (mem_filter.1 hp).2.pos; positivity
  rw [← Real.log_prod hne, ← Nat.cast_prod]
  have hC : 0 < (x + y).choose y := Nat.choose_pos (by omega)
  have hP : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (mem_filter.1 hp).2.pos
  have h1 : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ ((x + y).choose y : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hC (prod_dvd x y h)
  have h2 : ((x + y).choose y : ℝ) ≤ ((x + y : ℕ) : ℝ) ^ y / (y.factorial : ℝ) :=
    Nat.choose_le_pow_div y (x + y)
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hxy : (0 : ℝ) < (x : ℝ) + y := by positivity
  have hf : (0 : ℝ) < y.factorial := by exact_mod_cast Nat.factorial_pos y
  -- `y^y / y! ≤ e^y`
  have h3 : (y : ℝ) ^ y / y.factorial ≤ Real.exp y := Real.pow_div_factorial_le_exp _ hyR.le y
  have h4 : (y : ℝ) * Real.log y - Real.log y.factorial ≤ y := by
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at this
    linarith
  calc Real.log ((∏ p ∈ s, p : ℕ) : ℝ)
      ≤ Real.log (((x + y : ℕ) : ℝ) ^ y / (y.factorial : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hP) (h1.trans h2)
    _ = y * Real.log ((x : ℝ) + y) - Real.log y.factorial := by
        rw [Real.log_div (by push_cast; positivity) hf.ne', Real.log_pow]; push_cast; ring
    _ ≤ y * (1 + Real.log (((x : ℝ) + y) / y)) := by
        rw [Real.log_div hxy.ne' hyR.ne']
        nlinarith

lemma lower (x : ℕ) (hx : 1 ≤ x) :
    Real.log ((x : ℝ) + 1) ≤ OMA.S_mo_466462_c2.theta (2 * x) - OMA.S_mo_466462_c2.theta x := by
  rw [show 2 * x = x + x by ring, split]
  obtain ⟨p, hp, hxp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have hmem : p ∈ (Ico (x + 1) (x + x + 1)).filter Nat.Prime :=
    mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hp⟩
  have hsingle := Finset.single_le_sum (f := fun q : ℕ => Real.log q)
    (fun q hq => Real.log_natCast_nonneg q) hmem
  have : Real.log ((x : ℝ) + 1) ≤ Real.log p := by
    apply Real.log_le_log (by positivity)
    have : x + 1 ≤ p := hxp
    exact_mod_cast this
  exact this.trans hsingle

end W2M466462

theorem OMA.solution : type_of% @OMA.S_mo_466462_c2.main :=
  ⟨W2M466462.upper, W2M466462.lower⟩
