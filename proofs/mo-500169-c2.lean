import OMAStatements.S_mo_500169_c2
import Mathlib

namespace P500169
open OMA.S_mo_500169_c2 Finset

/-- Power sums over a finite field (the same argument as Mathlib's `FiniteField.sum_pow_lt_card_sub_one`). -/
private lemma ps {K : Type} [Field K] [Fintype K] [DecidableEq K] (e : ℕ) (he : 0 < e) :
    ∑ x : K, x ^ e = if Fintype.card K - 1 ∣ e then -1 else 0 := by
  let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
  have : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    ∑ x : K, x ^ e = ∑ x ∈ univ \ {(0 : K)}, x ^ e := by
      rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow he.ne', add_zero]
    _ = ∑ x : Kˣ, (x ^ e : K) := by simp [φ, ← this, univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units K e

private lemma S_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) :
    ∑ x : ZMod p, (x * (x - 1) * (x - t)) ^ ((p - 1) / 2) = -((-1) ^ ((p - 1) / 2) * H p t) := by
  set m := (p - 1) / 2 with hm
  have hodd := hp.out.eq_two_or_odd'.resolve_left hp2
  obtain ⟨k, hk⟩ := hodd
  have hmk : m = k := by omega
  have hp1 : p - 1 = 2 * m := by omega
  have hm1 : 1 ≤ m := by have := hp.out.two_le; omega
  have hexp : ∀ x : ZMod p, (x * (x - 1) * (x - t)) ^ m = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
      ((-1) ^ (m - i) * (m.choose i : ZMod p) * ((-t) ^ (m - j) * (m.choose j : ZMod p))) *
        x ^ (m + i + j) := by
    intro x
    have h1 : (x - 1) ^ m = ∑ i ∈ range (m + 1), x ^ i * (-1) ^ (m - i) * (m.choose i : ZMod p) := by
      rw [sub_eq_add_neg, add_pow]
    have h2 : (x - t) ^ m = ∑ j ∈ range (m + 1), x ^ j * (-t) ^ (m - j) * (m.choose j : ZMod p) := by
      rw [sub_eq_add_neg, add_pow]
    rw [mul_pow, mul_pow, h1, h2, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add]
    ring
  have hsum : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1),
      ∑ x : ZMod p, x ^ (m + i + j) = if i + j = m then -1 else 0 := by
    intro i hi j hj
    rw [mem_range] at hi hj
    rw [ps _ (by omega), ZMod.card, hp1]
    by_cases h : i + j = m
    · rw [if_pos h, if_pos ⟨1, by omega⟩]
    · rw [if_neg h, if_neg]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
  simp_rw [hexp]
  rw [sum_comm]
  rw [sum_congr rfl fun i hi => (sum_comm.trans (sum_congr rfl fun j hj => by
    rw [← mul_sum, hsum i hi j hj]))]
  simp only [mul_ite, mul_neg, mul_one, mul_zero]
  have inner : ∀ i ∈ range (m + 1), (∑ j ∈ range (m + 1), if i + j = m then
      -((-1) ^ (m - i) * (m.choose i : ZMod p) * ((-t) ^ (m - j) * (m.choose j : ZMod p))) else 0) =
      -((-1) ^ (m - i) * (m.choose i : ZMod p) * ((-t) ^ (m - (m - i)) * (m.choose (m - i) : ZMod p))) := by
    intro i hi
    rw [mem_range] at hi
    rw [sum_eq_single (m - i)]
    · rw [if_pos (by omega)]
    · intro j _ hj; rw [if_neg (by omega)]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [sum_congr rfl inner]
  unfold H
  rw [← hm, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.sub_sub_self (by omega), Nat.choose_symm (by omega)]
  have : (-1 : ZMod p) ^ m = (-1) ^ (m - i) * (-1) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [this, neg_pow t i]
  ring

end P500169

open P500169 OMA.S_mo_500169_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_500169_c2.main := by
  intro p hp hp2 t
  have := Fact.mk hp
  set m := (p - 1) / 2 with hm
  have hsq : ((-1 : ZMod p) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  refine ⟨?_, fun ht => ?_⟩
  · have e : ∑ x : ZMod p, (x * (x - 1) * (x - t)) ^ m =
        (-1) ^ m * ∑ x : ZMod p, (x * (x - 1) * (x - (1 - t))) ^ m := by
      rw [← (Equiv.subLeft (1 : ZMod p)).sum_comp, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [Equiv.subLeft_apply]
      rw [← mul_pow]
      congr 1
      ring
    rw [S_eq p hp2 t, S_eq p hp2 (1 - t)] at e
    have e2 := congrArg (fun z => -((-1 : ZMod p) ^ m) * z) e
    linear_combination e2 - (H p t - (-1) ^ m * H p (1 - t)) * (hsq - 1) + 0
  · unfold H
    rw [← hm, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm (by omega), inv_pow]
    have : t ^ m = t ^ (m - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
