import OMAStatements.S_mo_424726
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_424726

theorem OMA.helper_lt_424726 (r s : ℝ) (hr : 0 ≤ r) (hrs : r < s) :
    EventuallyLt (beattyFn r) (beattyFn s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (s - r))
  refine ⟨N, fun n hn => ?_⟩
  unfold beattyFn
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 < (s - r) * n := by
    have := (div_lt_iff₀ hsr).mp (hN.trans hn')
    linarith
  have hrn : 0 ≤ r * n := mul_nonneg hr (Nat.cast_nonneg n)
  have key : r * n + 1 ≤ s * n := by nlinarith
  calc ⌊r * (n : ℝ)⌋₊ < ⌊r * (n : ℝ)⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊r * (n : ℝ) + 1⌋₊ := (Nat.floor_add_one hrn).symm
    _ ≤ ⌊s * (n : ℝ)⌋₊ := Nat.floor_le_floor key

theorem OMA.solution : type_of% @OMA.S_mo_424726.main := by
  refine ⟨fun r s hr hrs => OMA.helper_lt_424726 r s hr hrs, ?_⟩
  intro r s hr hs h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨N, hN⟩ := OMA.helper_lt_424726 r s hr hlt
    have := hN (N + 1) (Nat.lt_succ_self N)
    rw [h] at this
    exact lt_irrefl _ this
  · obtain ⟨N, hN⟩ := OMA.helper_lt_424726 s r hs hlt
    have := hN (N + 1) (Nat.lt_succ_self N)
    rw [h] at this
    exact lt_irrefl _ this
