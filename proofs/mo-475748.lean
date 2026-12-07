import OMAStatements.S_mo_475748
import Mathlib

namespace W236G

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Matrix.Norms.L2Operator

lemma norm_vecMulVec_self {K : ℕ} (a : Fin K → ℝ) :
    ‖vecMulVec a a‖ = ∑ j, a j ^ 2 := by
  let B : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ j => a j
  have h1 : Bᴴ * B = vecMulVec a a := by
    ext i j
    simp [B, Matrix.mul_apply, vecMulVec_apply]
  have h2 : B * Bᴴ = diagonal (fun _ => ∑ j, a j ^ 2) := by
    ext i j
    fin_cases i; fin_cases j
    simp [B, Matrix.mul_apply, sq]
  have h3 : ‖Bᴴ * B‖ = ‖B * Bᴴ‖ := by
    rw [l2_opNorm_conjTranspose_mul_self]
    have := l2_opNorm_conjTranspose_mul_self Bᴴ
    rw [conjTranspose_conjTranspose] at this
    rw [this, l2_opNorm_conjTranspose]
  rw [← h1, h3, h2, l2_opNorm_diagonal]
  have hS : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg hS]

lemma norm_gram {K : ℕ} (a : Fin 1 → Fin K → ℝ) :
    ‖OMA.S_mo_475748.weightedGram a‖ = (∑ j, a 0 j ^ 2) ^ 2 := by
  unfold OMA.S_mo_475748.weightedGram
  rw [Fin.sum_univ_one, norm_smul, norm_vecMulVec_self, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (a 0 j)), sq]

end W236G

open Matrix MeasureTheory ProbabilityTheory Filter Topology in
open scoped NNReal ENNReal Matrix.Norms.L2Operator in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475748.main) := by
  rintro ⟨⟨C, p, hC, hp, hb⟩, -⟩
  let s : Set ℝ := {x | x ^ 2 * x ^ 2 ≤ C}
  have hsm : MeasurableSet s := measurableSet_le (by fun_prop) (by fun_prop)
  have hq : gaussianReal 0 1 s < 1 := by
    have hc : gaussianReal 0 1 sᶜ ≠ 0 := by
      intro h0
      have hv : volume sᶜ = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      have hsub : Set.Ioi (C + 1) ⊆ sᶜ := by
        intro x hx
        simp only [Set.mem_Ioi] at hx
        simp only [s, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        have h1 : 1 < x := by linarith
        have h3 : x ≤ x ^ 2 := by nlinarith
        have h4 : 1 ≤ x ^ 2 := by nlinarith
        have h2 : x ≤ x ^ 2 * x ^ 2 := by nlinarith
        linarith
      have := measure_mono_null hsub hv
      rw [Real.volume_Ioi] at this
      exact ENNReal.top_ne_zero this
    rw [prob_compl_eq_one_sub hsm] at hc
    have hle : gaussianReal 0 1 s ≤ 1 := prob_le_one
    by_contra hge
    have : gaussianReal 0 1 s = 1 := le_antisymm hle (not_lt.mp hge)
    rw [this, tsub_self] at hc
    exact hc rfl
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
  have hk' := hk (k + 1) (Nat.le_succ k)
  have hB := hb 0 k (fun _ => 1) antitone_const
  have hsub : {z : Fin (0 + 1) × Fin (k + 1) → ℝ |
      ‖OMA.S_mo_475748.weightedGram (OMA.S_mo_475748.samples (fun _ => (1 : ℝ≥0)) z)‖ ≤
        C * ((0 : ℕ) + 1 : ℝ) * (((fun _ => (1 : ℝ≥0)) : Fin (k + 1) → ℝ≥0) 0 : ℝ)} ⊆
      Set.pi Set.univ (fun _ => s) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, W236G.norm_gram, OMA.S_mo_475748.samples, NNReal.coe_one,
      Real.sqrt_one, one_mul, Nat.cast_zero, zero_add, mul_one] at hz
    intro ij _
    obtain ⟨i, j⟩ := ij
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have hS : z (0, j) ^ 2 ≤ ∑ j, z (0, j) ^ 2 :=
      Finset.single_le_sum (f := fun j => z (0, j) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)
    show z (0, j) ^ 2 * z (0, j) ^ 2 ≤ C
    have h0 : 0 ≤ z (0, j) ^ 2 := sq_nonneg _
    nlinarith
  have hmeas := measure_mono (μ := OMA.S_mo_475748.standard (0 + 1) (k + 1)) hsub
  unfold OMA.S_mo_475748.standard at hmeas
  rw [Measure.pi_pi] at hmeas
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    zero_add, one_mul] at hmeas
  have := hB.trans hmeas
  exact absurd (this.trans_lt hk') (lt_irrefl _)
