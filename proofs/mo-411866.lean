import OMAStatements.S_mo_411866
import Mathlib

namespace OMA.W225Q

open OMA.S_mo_411866

theorem w_nonneg (p : ℕ × ℕ) : 0 ≤ weight p := by
  unfold weight; positivity

theorem w_le (p : ℕ × ℕ) :
    weight p ≤ (1 / ((p.1 : ℝ) + 1) ^ 2) * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
  unfold weight
  have h1 : (0:ℝ) < ((p.1 : ℝ) + 1) := by positivity
  have h2 : (0:ℝ) < ((p.2 : ℝ) + 1) := by positivity
  have hm : (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) :=
    le_max_of_le_left (by linarith [(Nat.cast_nonneg p.1 : (0:ℝ) ≤ p.1)])
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_pos (pow_pos h1 2) (pow_pos h2 2)]

theorem w_le1 (p : ℕ × ℕ) : weight p ≤ 1 / ((p.1 : ℝ) + 1) ∧ weight p ≤ 1 / ((p.2 : ℝ) + 1) := by
  unfold weight
  have h1 : (1:ℝ) ≤ ((p.1 : ℝ) + 1) := by linarith [(Nat.cast_nonneg p.1 : (0:ℝ) ≤ p.1)]
  have h2 : (1:ℝ) ≤ ((p.2 : ℝ) + 1) := by linarith [(Nat.cast_nonneg p.2 : (0:ℝ) ≤ p.2)]
  have hm1 : ((p.1 : ℝ) + 1) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_max_left _ _
  have hm2 : ((p.2 : ℝ) + 1) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_max_right _ _
  have a1 : (1:ℝ) ≤ ((p.1 : ℝ) + 1) ^ 2 := by nlinarith
  have a2 : (1:ℝ) ≤ ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
  have a3 : (1:ℝ) ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith

theorem w_summable : Summable weight := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
    simpa using this
  have := hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)
  exact Summable.of_nonneg_of_le w_nonneg w_le this

theorem part1 (a : ℕ × ℕ → ℝ) (ha : ∀ p, |a p| ≤ 1) :
    Summable (fun p => a p * weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |tail U a| ≤ tail U (fun _ => 1) := by
  have hb : ∀ p, ‖a p * weight p‖ ≤ weight p := by
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg p)]
    exact mul_le_of_le_one_left (w_nonneg p) (ha p)
  have hs : Summable (fun p => a p * weight p) := Summable.of_norm_bounded w_summable hb
  refine ⟨hs, fun U => ?_⟩
  unfold tail
  have hs2 : Summable (fun p : {p // p ∉ U} => weight p) :=
    w_summable.subtype _
  have hs3 : Summable (fun p : {p // p ∉ U} => ‖a p * weight p‖) :=
    (hs.norm).subtype _
  calc |∑' p : {p // p ∉ U}, a p * weight p|
      = ‖∑' p : {p // p ∉ U}, a p * weight p‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' p : {p // p ∉ U}, ‖a p * weight p‖ := norm_tsum_le_tsum_norm hs3
    _ ≤ ∑' p : {p // p ∉ U}, weight p := hs3.tsum_le_tsum (fun p => hb p) hs2
    _ = ∑' p : {p // p ∉ U}, (fun _ => (1:ℝ)) p * weight p := by simp

theorem tail_one (U : Finset (ℕ × ℕ)) :
    tail U (fun _ => 1) = ∑' p, weight p - ∑ p ∈ U, weight p := by
  unfold tail
  rw [← w_summable.sum_add_tsum_compl (s := U)]
  simp only [one_mul]
  ring_nf
  rfl

theorem part2 (U : Finset (ℕ × ℕ)) (c : ℝ) (hc : 0 ≤ c) (hU : ∀ p, p ∈ U ↔ c ≤ weight p)
    (V : Finset (ℕ × ℕ)) (hV : V.card ≤ U.card) :
    tail U (fun _ => 1) ≤ tail V (fun _ => 1) := by
  rw [tail_one, tail_one]
  suffices h : ∑ p ∈ V, weight p ≤ ∑ p ∈ U, weight p by linarith
  rw [← Finset.sum_sdiff (Finset.inter_subset_left : V ∩ U ⊆ V),
    ← Finset.sum_sdiff (Finset.inter_subset_right : V ∩ U ⊆ U)]
  have hcard : (V \ (V ∩ U)).card ≤ (U \ (V ∩ U)).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset Finset.inter_subset_right]
    omega
  have h1 : ∑ p ∈ V \ (V ∩ U), weight p ≤ ∑ p ∈ V \ (V ∩ U), c := by
    apply Finset.sum_le_sum
    intro p hp
    have : p ∉ U := by
      intro h; simp [h] at hp
    rw [hU] at this; linarith
  have h2 : ∑ p ∈ U \ (V ∩ U), c ≤ ∑ p ∈ U \ (V ∩ U), weight p := by
    apply Finset.sum_le_sum
    intro p hp
    exact (hU p).1 (Finset.mem_sdiff.1 hp).1
  have h3 : ∑ p ∈ V \ (V ∩ U), c ≤ ∑ p ∈ U \ (V ∩ U), c := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
  linarith

theorem part3 (c : ℝ) (hc : 0 < c) : ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ weight p := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine ⟨(Finset.range N ×ˢ Finset.range N).filter (fun p => c ≤ weight p), fun p => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · by_contra hn
      rw [not_lt] at hn
      have h1 := (w_le1 p).1
      have : (N : ℝ) ≤ p.1 := by exact_mod_cast hn
      have : 1 / ((p.1 : ℝ) + 1) < c := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hc] at hN
        nlinarith
      linarith
    · by_contra hn
      rw [not_lt] at hn
      have h1 := (w_le1 p).2
      have : (N : ℝ) ≤ p.2 := by exact_mod_cast hn
      have : 1 / ((p.2 : ℝ) + 1) < c := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hc] at hN
        nlinarith
      linarith

end OMA.W225Q

theorem OMA.solution : type_of% @OMA.S_mo_411866.main :=
  ⟨OMA.W225Q.part1, OMA.W225Q.part2, OMA.W225Q.part3⟩
