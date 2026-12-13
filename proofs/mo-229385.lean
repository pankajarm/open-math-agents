import OMAStatements.S_mo_229385
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_229385 MeasureTheory

lemma x214d_rpow (j s : ℝ) :
    (2 : ℝ) ^ (2 * j * s) * (2 : ℝ) ^ (-(j * s)) * (2 : ℝ) ^ (-(j * s)) = 1 := by
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  have : 2 * j * s + -(j * s) + -(j * s) = 0 := by ring
  rw [this, Real.rpow_zero]

lemma x214d_part1 (ι : Type) [DecidableEq ι] (s : ℝ) (scale : ι → ℕ) (i k : ι) :
    sobolevInner s scale (waveletBasis i) (waveletBasis k) =
        (if i = k then (2 : ℝ) ^ (2 * (scale i : ℝ) * s) else 0) ∧
      sobolevInner s scale (rescaledWavelet s scale i) (rescaledWavelet s scale k) =
        (if i = k then 1 else 0) := by
  constructor
  · unfold sobolevInner waveletBasis
    have : (fun j => (2 : ℝ) ^ (2 * (scale j : ℝ) * s) * Pi.single (M := fun _ => ℝ) i 1 j *
        Pi.single (M := fun _ => ℝ) k 1 j) =
        fun j => if j = i then (if i = k then (2 : ℝ) ^ (2 * (scale i : ℝ) * s) else 0) else 0 := by
      funext j
      by_cases hj : j = i
      · subst hj; by_cases hk : j = k
        · subst hk; simp
        · simp [hk, Pi.single_apply, Ne.symm hk]
      · simp [hj, Pi.single_apply]
    rw [this, tsum_ite_eq]
  · unfold sobolevInner rescaledWavelet waveletBasis
    have : (fun j => (2 : ℝ) ^ (2 * (scale j : ℝ) * s) *
        ((2 : ℝ) ^ (-((scale i : ℝ) * s)) • Pi.single (M := fun _ => ℝ) i (1 : ℝ)) j *
        ((2 : ℝ) ^ (-((scale k : ℝ) * s)) • Pi.single (M := fun _ => ℝ) k (1 : ℝ)) j) =
        fun j => if j = i then (if i = k then (1 : ℝ) else 0) else 0 := by
      funext j
      by_cases hj : j = i
      · subst hj; by_cases hk : j = k
        · subst hk; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            if_true]
          exact x214d_rpow _ _
        · simp [hk, Pi.single_apply, Ne.symm hk]
      · simp [hj, Pi.single_apply]
    rw [this, tsum_ite_eq]

theorem OMA.solution : type_of% @OMA.S_mo_229385.main := by
  refine ⟨x214d_part1, ?_, ?_⟩
  · intro X ι _ μ s scale c Ψ F hint hone
    have hnn : ∀ x, 0 ≤ ∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2 :=
      fun x => Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))
    simp only [Real.sq_sqrt (hnn _)]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have : (fun x => (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2) =
          fun x => ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * c i ^ 2) * (Ψ i x) ^ 2 := by
        funext x; ring
      rw [this, integral_const_mul, hone i hi, mul_one]
    · intro i hi
      have : (fun x => (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2) =
          fun x => ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * c i ^ 2) * (Ψ i x) ^ 2 := by
        funext x; ring
      rw [this]
      exact (hint i hi).const_mul _
  · intro X ι _ _ μ s scale c Ψ hmeas hone
    rw [lintegral_tsum]
    · congr 1
      funext i
      have hw : 0 ≤ (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * c i ^ 2 := by positivity
      have : (fun x => ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2)) =
          fun x => ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * c i ^ 2) *
            ENNReal.ofReal ((Ψ i x) ^ 2) := by
        funext x
        rw [← ENNReal.ofReal_mul hw]; ring_nf
      rw [this, lintegral_const_mul, hone i, mul_one]
      exact ((hmeas i).pow_const 2).ennreal_ofReal
    · intro i
      exact (((measurable_const.mul (((hmeas i).const_mul (c i)).pow_const 2))).ennreal_ofReal).aemeasurable
