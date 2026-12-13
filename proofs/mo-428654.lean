import OMAStatements.S_mo_428654
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213g

open OMA.S_mo_428654

theorem dist_sq_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y ^ 2 = ∑ j, (x j - y j) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  simp [Real.dist_eq, sq_abs]

theorem dist_std_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dist x (stdBasis i) ^ 2 = dist x 0 ^ 2 - 2 * x i + 1 := by
  rw [dist_sq_eq, dist_sq_eq]
  have e : ∀ j, (x j - (stdBasis i : EuclideanSpace ℝ (Fin n)) j) ^ 2 =
      (x j - (0 : EuclideanSpace ℝ (Fin n)) j) ^ 2 - (if j = i then 2 * x i - 1 else 0) := by
    intro j
    by_cases h : j = i
    · subst h; simp [stdBasis]; ring
    · simp [stdBasis, h]
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem coord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i = (dist x 0 ^ 2 + 1 - dist x (stdBasis i) ^ 2) / 2 := by
  rw [dist_std_sq]; ring

theorem norm_std {n : ℕ} (i : Fin n) : dist (0 : EuclideanSpace ℝ (Fin n)) (stdBasis i) = 1 := by
  rw [dist_comm, dist_zero_right]
  simp [stdBasis]

theorem key (R A B Ai Bi : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (hAR : A ≤ R) (hBR : B ≤ R) (hAi1 : Ai ≤ R + 1) (hBi1 : Bi ≤ R + 1) :
    (((A ^ 2 + 1 - Ai ^ 2) / 2) - ((B ^ 2 + 1 - Bi ^ 2) / 2)) ^ 2 ≤
      2 * (R + 1) ^ 2 * ((A - B) ^ 2 + (Ai - Bi) ^ 2) := by
  set u := (A - B) * (A + B)
  set v := (Ai - Bi) * (Ai + Bi)
  have e : ((A ^ 2 + 1 - Ai ^ 2) / 2) - ((B ^ 2 + 1 - Bi ^ 2) / 2) = (u - v) / 2 := by
    simp only [u, v]; ring
  rw [e]
  have h1 : (u - v) ^ 2 / 4 ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u + v)]
  have s1 : (A + B) ^ 2 ≤ 4 * (R + 1) ^ 2 := by nlinarith
  have s2 : (Ai + Bi) ^ 2 ≤ 4 * (R + 1) ^ 2 := by nlinarith
  have hu : u ^ 2 ≤ (A - B) ^ 2 * (4 * (R + 1) ^ 2) := by
    simp only [u]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
  have hv : v ^ 2 ≤ (Ai - Bi) ^ 2 * (4 * (R + 1) ^ 2) := by
    simp only [v]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left s2 (sq_nonneg _)
  calc ((u - v) / 2) ^ 2 = (u - v) ^ 2 / 4 := by ring
    _ ≤ (u ^ 2 + v ^ 2) / 2 := h1
    _ ≤ ((A - B) ^ 2 * (4 * (R + 1) ^ 2) + (Ai - Bi) ^ 2 * (4 * (R + 1) ^ 2)) / 2 := by linarith
    _ = 2 * (R + 1) ^ 2 * ((A - B) ^ 2 + (Ai - Bi) ^ 2) := by ring

end OMA.X213g

theorem OMA.solution : type_of% @OMA.S_mo_428654.main := by
  intro n
  refine ⟨OMA.X213g.coord, ?_, ?_⟩
  · intro x y h0 hi
    ext i
    rw [OMA.X213g.coord x i, OMA.X213g.coord y i, h0, hi i]
  · intro R hR
    refine ⟨(2 * (R + 1) ^ 2 * (n + 1))⁻¹, by positivity, ?_⟩
    intro x y hx hy
    set S := (dist x 0 - dist y 0) ^ 2 +
      ∑ i : Fin n, (dist x (OMA.S_mo_428654.stdBasis i) - dist y (OMA.S_mo_428654.stdBasis i)) ^ 2
    have hS1 : ∀ i : Fin n, (x i - y i) ^ 2 ≤ 2 * (R + 1) ^ 2 * S := by
      intro i
      have hb : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ R →
          dist z (OMA.S_mo_428654.stdBasis i) ≤ R + 1 := by
        intro z hz
        have := dist_triangle z 0 (OMA.S_mo_428654.stdBasis i)
        rw [OMA.X213g.norm_std, dist_zero_right] at this
        linarith
      rw [OMA.X213g.coord x i, OMA.X213g.coord y i]
      refine (OMA.X213g.key R _ _ _ _ dist_nonneg dist_nonneg dist_nonneg dist_nonneg
        (by rw [dist_zero_right]; exact hx) (by rw [dist_zero_right]; exact hy)
        (hb x hx) (hb y hy)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (dist x (OMA.S_mo_428654.stdBasis i) - dist y (OMA.S_mo_428654.stdBasis i)) ^ 2 ≤
          ∑ j : Fin n, (dist x (OMA.S_mo_428654.stdBasis j) -
            dist y (OMA.S_mo_428654.stdBasis j)) ^ 2 :=
        Finset.single_le_sum (f := fun j => (dist x (OMA.S_mo_428654.stdBasis j) -
            dist y (OMA.S_mo_428654.stdBasis j)) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simp only [S]; linarith
    have hS0 : 0 ≤ S := by positivity
    have hsum : dist x y ^ 2 ≤ n * (2 * (R + 1) ^ 2 * S) := by
      rw [OMA.X213g.dist_sq_eq]
      calc ∑ j, (x j - y j) ^ 2 ≤ ∑ _j : Fin n, 2 * (R + 1) ^ 2 * S :=
            Finset.sum_le_sum (fun j _ => hS1 j)
        _ = n * (2 * (R + 1) ^ 2 * S) := by simp
    have hpos : 0 < 2 * (R + 1) ^ 2 * (n + 1) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    have : (n : ℝ) * (2 * (R + 1) ^ 2 * S) ≤ 2 * (R + 1) ^ 2 * (n + 1) * S := by
      have h2 : 0 ≤ 2 * (R + 1) ^ 2 * S := by positivity
      nlinarith
    linarith
