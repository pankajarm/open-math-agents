import OMAStatements.S_mo_255704_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_255704_c2

open Finset

private theorem bound (r : ℕ) (a : ℕ → ℝ) (h : atom a) :
    (r : ℝ) * (∑ i ∈ range (r^2), (a (2*i) - a (2*i+1))) ≤ 2 * (r:ℝ)^2 := by
  obtain ⟨b,v,hb,hv,ha⟩ := h
  let S := (range (r^2)).filter (fun i => b (2*i) < b (2*i+1))
  have e : ∑ i ∈ range (r^2), (a (2*i) - a (2*i+1)) =
      ∑ i ∈ S, (a (2*i) - a (2*i+1)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have he : b (2*i) = b (2*i+1) := by
      have hle := hb (show 2*i ≤ 2*i+1 by omega)
      by_contra hne
      exact hn (mem_filter.mpr ⟨hi, lt_of_le_of_ne hle hne⟩)
    rw [ha, ha, he, sub_self]
  have side (t : ℕ) (ht : t ≤ 1) : ∑ i ∈ S, a (2*i+t)^2 ≤ 1 := by
    have strict (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
        b (2*i+t) < b (2*j+t) := by
      have hl := (mem_filter.mp hi).2
      have hr := (mem_filter.mp hj).2
      have hmid := hb (show 2*i+1 ≤ 2*j by omega)
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact lt_of_lt_of_le hl hmid
      · exact lt_of_le_of_lt hmid hr
    have hs := hv (S.image (fun i => b (2*i+t)))
    rw [sum_image] at hs
    · simpa only [ha] using hs
    · intro i hi j hj hij
      rcases lt_trichotomy i j with h | h | h
      · exact ((strict i j hi hj h).ne hij).elim
      · exact h
      · exact ((strict j i hj hi h).ne hij.symm).elim
  have hx := side 0 (by decide)
  have hy := side 1 (by decide)
  have hc : (S.card:ℝ) ≤ (r:ℝ)^2 := by
    have hh : S.card ≤ r^2 := (card_le_card (filter_subset _ _)).trans (card_range _).le
    exact_mod_cast hh
  have hd := sum_le_sum (s := S) (fun i _ => show
      2 * (r:ℝ) * (a (2*i) - a (2*i+1)) ≤
      2 + (r:ℝ)^2 * (a (2*i)^2 + a (2*i+1)^2) by
        nlinarith [sq_nonneg ((r:ℝ) * a (2*i) - 1),
          sq_nonneg ((r:ℝ) * a (2*i+1) + 1)])
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib] at hd
  rw [e]
  have hs := mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg (r:ℝ))
  simp only [Nat.add_zero] at hs
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_255704_c2.main := by
  constructor
  · refine ⟨fun _ => 0, fun i => if i = 0 then 1 else 0, monotone_const, ?_, ?_⟩
    · intro s
      by_cases h : 0 ∈ s <;> simp [ite_pow, h]
    · intro i
      simp
  intro r m hr c a hc hp hn
  have h := sum_le_sum (s := range m) (fun j hj =>
    mul_le_mul_of_nonneg_left (bound r (a j) (hc j (mem_range.mp hj)).2)
      (hc j (mem_range.mp hj)).1)
  have he : ∑ j ∈ range m, c j * ((r:ℝ) *
      ∑ i ∈ range (r^2), (a j (2*i) - a j (2*i+1))) = (r:ℝ) * (r:ℝ)^2 := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range (r^2), (r:ℝ) := by
        apply sum_congr rfl
        intro i hi
        simp only [mul_left_comm (c _ ) (r:ℝ), ← mul_sum, mul_sub, sum_sub_distrib]
        rw [hp i (mem_range.mp hi), hn i (mem_range.mp hi)]
        norm_num [rectified]
      _ = _ := by simp [mul_comm]
  rw [he, ← sum_mul] at h
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
  linarith
