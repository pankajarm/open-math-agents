import OMAStatements.S_mo_192308_c2
import Mathlib

namespace SignSum

open Finset

lemma sign_sum {p : ℕ} (T : Finset (ZMod p)) (f : ZMod p → ZMod p) (hf : ∀ s ∈ T, f s = 1 ∨ f s = -1) :
    ∃ m : ℤ, ∑ s ∈ T, f s = (m : ZMod p) ∧ |m| ≤ T.card ∧ Even (m - T.card) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T ha ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih (fun s hs => hf s (mem_insert_of_mem hs))
    rw [sum_insert ha, card_insert_of_notMem ha, h1]
    rcases hf a (mem_insert_self a T) with h | h
    · refine ⟨m + 1, by rw [h]; push_cast; ring, ?_, ?_⟩
      · push_cast; have := abs_add_le m 1; simp at this; linarith
      · push_cast; convert h3 using 1; ring
    · refine ⟨m - 1, by rw [h]; push_cast; ring, ?_, ?_⟩
      · push_cast; have := abs_sub m 1; simp at this; linarith
      · push_cast
        have : m - 1 - (T.card + 1) = (m - T.card) - 2 := by ring
        rw [this]; exact h3.sub (by decide)

lemma nonzero {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) (f : ZMod p → ZMod p)
    (hf : ∀ s ∈ T, f s = 1 ∨ f s = -1) (hodd : Odd T.card) (hlt : T.card < p) : ∑ s ∈ T, f s ≠ 0 := by
  obtain ⟨m, h1, h2, h3⟩ := sign_sum T f hf
  rw [h1]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hm : m = 0 := Int.eq_zero_of_abs_lt_dvd h0 (by
    have : (T.card : ℤ) < p := by exact_mod_cast hlt
    linarith)
  subst hm
  have : Odd ((T.card : ℕ) : ℤ) := by exact_mod_cast hodd
  rw [zero_sub, even_neg] at h3
  exact (Int.not_even_iff_odd.mpr this) h3

lemma term {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x s : ZMod p} (h : x ≠ s) :
    (x - s) ^ ((p - 1) / 2) = 1 ∨ (x - s) ^ ((p - 1) / 2) = -1 := by
  have hk : (p - 1) / 2 = p / 2 := by
    have := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
    omega
  rw [hk]
  exact ZMod.pow_div_two_eq_neg_one_or_one p (sub_ne_zero.mpr h)

end SignSum

open Finset SignSum OMA.S_mo_192308_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_192308_c2.main := by
  intro p _ hp2 S hS
  classical
  have hpos : (p - 1) / 2 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    have : p ≠ 2 := hp2
    omega
  have h1 : Odd S.card → ∀ x, P p S x = 0 → x ∈ S := by
    intro hodd x hx
    by_contra hxS
    exact nonzero S (fun s => (x - s) ^ ((p - 1) / 2))
      (fun s hs => term hp2 (fun h => hxS (h ▸ hs))) hodd hS hx
  refine ⟨h1, fun hodd => ?_, fun heven x hx => ?_⟩
  · refine card_le_card fun x hx => ?_
    exact h1 hodd x (mem_filter.mp hx).2
  · unfold P
    rw [← add_sum_erase S _ hx, sub_self, zero_pow hpos, zero_add]
    refine nonzero (S.erase x) (fun s => (x - s) ^ ((p - 1) / 2))
      (fun s hs => term hp2 (fun h => (ne_of_mem_erase hs) h.symm)) ?_ ?_
    · rw [card_erase_of_mem hx]
      have : 0 < S.card := card_pos.mpr ⟨x, hx⟩
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    · rw [card_erase_of_mem hx]; omega
