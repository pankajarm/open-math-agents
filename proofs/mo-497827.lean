import OMAStatements.S_mo_497827
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214w4H

open Finset

lemma mink {ι κ : Type} [Fintype κ] [DecidableEq ι] (S : Finset ι) (r : ℝ) (hr : 1 ≤ r)
    (a : ι → κ → ℝ) (ha : ∀ i k, 0 ≤ a i k) :
    (∑ k, (∑ i ∈ S, a i k) ^ r) ^ (1 / r) ≤ ∑ i ∈ S, (∑ k, (a i k) ^ r) ^ (1 / r) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [Real.zero_rpow (by linarith), sum_const_zero, Real.zero_rpow (by positivity)]
  | insert j S hj ih =>
    simp only [sum_insert hj]
    calc (∑ k, (a j k + ∑ i ∈ S, a i k) ^ r) ^ (1 / r)
        ≤ (∑ k, (a j k) ^ r) ^ (1 / r) + (∑ k, (∑ i ∈ S, a i k) ^ r) ^ (1 / r) :=
          Real.Lp_add_le_of_nonneg univ hr (fun k _ => ha j k)
            (fun k _ => sum_nonneg (fun i _ => ha i k))
      _ ≤ _ := by linarith

lemma transfer {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (α β : ℝ) (hα : 0 < α)
    (hαβ : α ≤ β) (g : ι → κ → ℝ) (hg : ∀ i k, 0 ≤ g i k) :
    (∑ k, (∑ i, (g i k) ^ α) ^ (β / α)) ^ (1 / β) ≤
      (∑ i, (∑ k, (g i k) ^ β) ^ (α / β)) ^ (1 / α) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set r := β / α with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hα]; linarith
  have hrpos : 0 < r := by linarith
  set a : ι → κ → ℝ := fun i k => (g i k) ^ α with ha
  have ha0 : ∀ i k, 0 ≤ a i k := fun i k => Real.rpow_nonneg (hg i k) _
  have har : ∀ i k, (a i k) ^ r = (g i k) ^ β := by
    intro i k
    rw [ha]; simp only
    rw [← Real.rpow_mul (hg i k), hr, mul_div_cancel₀ _ hα.ne']
  have h1 := mink (Finset.univ : Finset ι) r hr1 a ha0
  have hab : α / β = 1 / r := by rw [hr]; field_simp
  have hL : (∑ k, (∑ i, (g i k) ^ α) ^ (β / α)) ^ (1 / β) =
      ((∑ k, (∑ i, a i k) ^ r) ^ (1 / r)) ^ (1 / α) := by
    rw [← Real.rpow_mul (sum_nonneg fun k _ => Real.rpow_nonneg (sum_nonneg fun i _ => ha0 i k) _)]
    congr 1
    rw [hr]; field_simp
  have hR : (∑ i, (∑ k, (g i k) ^ β) ^ (α / β)) ^ (1 / α) =
      (∑ i, (∑ k, (a i k) ^ r) ^ (1 / r)) ^ (1 / α) := by
    rw [hab]; simp only [har]
  rw [hL, hR]
  exact Real.rpow_le_rpow
    (Real.rpow_nonneg (sum_nonneg fun k _ => Real.rpow_nonneg (sum_nonneg fun i _ => ha0 i k) _) _)
    h1 (by positivity)

end OMA.X214w4H

open OMA.X214w4H in
theorem OMA.solution : type_of% @OMA.S_mo_497827.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n p q f hp hq hqp hf
    exact transfer q p hq hqp f hf
  · intro m n p f hp hf
    unfold OMA.S_mo_497827.tlNorm OMA.S_mo_497827.besovNorm
    rw [div_self hp.ne']
    simp only [Real.rpow_one]
    rw [Finset.sum_comm]
  · intro m n p q f hp hq hpq hf
    exact transfer p q hp hpq (fun x j => f j x) (fun x j => hf j x)
  · intro p q hp hq
    intro diag
    have hd : ∀ (r : ℝ), 0 < r → ∀ x : Fin 2, (∑ j : Fin 2, (diag j x) ^ r) = 1 := by
      intro r hr x
      fin_cases x <;> simp [diag, Real.zero_rpow hr.ne']
    have hd' : ∀ (r : ℝ), 0 < r → ∀ j : Fin 2, (∑ x : Fin 2, (diag j x) ^ r) = 1 := by
      intro r hr j
      fin_cases j <;> simp [diag, Real.zero_rpow hr.ne']
    have htl : OMA.S_mo_497827.tlNorm p q diag = (2 : ℝ) ^ (1 / p) := by
      unfold OMA.S_mo_497827.tlNorm
      simp only [hd q hq, Real.one_rpow, Fin.sum_univ_two]
      norm_num
    have hbe : OMA.S_mo_497827.besovNorm p q diag = (2 : ℝ) ^ (1 / q) := by
      unfold OMA.S_mo_497827.besovNorm
      simp only [hd' p hp, Real.one_rpow, Fin.sum_univ_two]
      norm_num
    refine ⟨htl, hbe, ?_, ?_⟩
    · intro h
      rw [htl, hbe]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      exact one_div_lt_one_div_of_lt hq h
    · intro h
      rw [htl, hbe]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      exact one_div_lt_one_div_of_lt hp h
