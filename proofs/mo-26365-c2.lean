import OMAStatements.S_mo_26365_c2
import Mathlib

namespace MO26365D

open OMA.S_mo_26365_c2 NNReal

lemma step_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) (x y : Fin n → ℝ) (i : Fin n) :
    dist (projection (jacobi A b x) i) (projection (jacobi A b y) i) ≤
      ((∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i|) * dist x y := by
  have hpos : 0 < |A i i| := lt_of_le_of_lt (Finset.sum_nonneg fun j _ => abs_nonneg _) (hA i)
  have ha : A i i ≠ 0 := abs_pos.mp hpos
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simp only [jacobi]
  have e : (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i
      - (b i - ∑ j ∈ Finset.univ.erase i, A i j * y j) / A i i
      = (∑ j ∈ Finset.univ.erase i, A i j * (y j - x j)) / A i i := by
    rw [div_sub_div_same]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, abs_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := dist_le_pi_dist x y j
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this

end MO26365D

open Filter Topology NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_26365_c2.main := by
  intro n A b hA
  set P := OMA.S_mo_26365_c2.projection ∘ OMA.S_mo_26365_c2.jacobi A b with hP
  let q : Fin n → ℝ := fun i => (∑ j ∈ Finset.univ.erase i, |A i j|) / |A i i|
  have hq : ∀ i, q i < 1 := by
    intro i
    have hpos : 0 < |A i i| :=
      lt_of_le_of_lt (Finset.sum_nonneg fun j _ => abs_nonneg _) (hA i)
    exact (div_lt_one hpos).2 (hA i)
  let K : ℝ≥0 := Finset.univ.sup fun i => (q i).toNNReal
  have hK1 : K < 1 := by
    refine (Finset.sup_lt_iff (by simp)).2 fun i _ => ?_
    simpa using hq i
  have hqK : ∀ i, q i ≤ (K : ℝ) := by
    intro i
    have : (q i).toNNReal ≤ K := Finset.le_sup (f := fun i => (q i).toNNReal) (Finset.mem_univ i)
    exact (Real.le_coe_toNNReal (q i)).trans (NNReal.coe_le_coe.2 this)
  have hC : ContractingWith K P := by
    refine ⟨hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    refine (MO26365D.step_le A b hA x y i).trans ?_
    exact mul_le_mul_of_nonneg_right (hqK i) dist_nonneg
  refine ⟨ContractingWith.fixedPoint P hC, ⟨?_, fun x => ?_⟩, ?_⟩
  · exact ContractingWith.fixedPoint_isFixedPt (f := P) hC
  · exact ContractingWith.tendsto_iterate_fixedPoint (f := P) hC x
  · rintro y ⟨hy, -⟩
    exact ContractingWith.fixedPoint_unique (f := P) hC hy
