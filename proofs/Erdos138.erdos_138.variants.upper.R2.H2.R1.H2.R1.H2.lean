/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1
import Mathlib

/-! Positive discrepancy on a long progression survives the short complementary cells of a complete partition. -/
open Finset
open scoped BigOperators

namespace E138SignedCompletePartition

theorem positive_long_partition_cell {ι : Type*} [Fintype ι]
    (m : ι→ℕ) (v : ι→ℝ) {H L γ : ℝ} (positive : 0<H) (gpos : 0<γ)
    (zero : ∑ i,v i=0) (total : ∑ i,(m i:ℝ)≤H)
    (cap : ∀ i,v i≤(m i:ℝ))
    (short : ∑ i,(if (m i:ℝ)<L then (m i:ℝ) else 0) ≤ γ*H)
    (absolute : 6*γ*H≤∑ i,|v i|) :
    ∃ i, L≤(m i:ℝ) ∧ γ*(m i:ℝ)≤v i := by
  classical
  by_contra no
  push Not at no
  have identity (i : ι) : |v i|=2*max (v i) 0-v i := by
    rcases le_total (v i) 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]
      ring
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
  have sumabs : (∑ i,|v i|)=2*∑ i,max (v i) 0 := by
    simp_rw [identity]
    rw [sum_sub_distrib,←mul_sum,zero,sub_zero]
  have each (i : ι) : max (v i) 0 ≤
      (if (m i:ℝ)<L then (m i:ℝ) else 0)+γ*(m i:ℝ) := by
    have g : 0≤γ*(m i:ℝ) := by positivity
    by_cases h : (m i:ℝ)<L
    · rw [if_pos h]
      exact (max_le (cap i) (Nat.cast_nonneg _)).trans (by linarith)
    · rw [if_neg h,zero_add]
      exact max_le (no i (le_of_not_gt h)).le g
  have upper := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_add_distrib,←mul_sum] at upper
  have sized := mul_le_mul_of_nonneg_left total gpos.le
  have strict := mul_pos gpos positive
  rw [sumabs] at absolute
  linarith only [absolute,upper,short,sized,strict]

end E138SignedCompletePartition

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1.H2 := by
  intro c m v H L γ Hpos gpos zero total cap short absolute
  exact E138SignedCompletePartition.positive_long_partition_cell
    m v Hpos gpos zero total cap short absolute
