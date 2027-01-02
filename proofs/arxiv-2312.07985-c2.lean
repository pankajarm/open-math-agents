import OMAStatements.S_arxiv_2312_07985_c2
import Mathlib

open MeasureTheory

namespace W2312_07985

theorem integ {n : ℕ} (g : (Fin n → ℝ) → ℂ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (x ξ : Fin n → ℝ) (hξ : ξ ≠ 0) (j : ℕ) :
    Integrable (fun t : ℝ => t ^ j • g (x + t • ξ)) := by
  have he : Topology.IsClosedEmbedding (fun t : ℝ => x + t • ξ) :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hξ)
  have hc : HasCompactSupport (fun t : ℝ => g (x + t • ξ)) := hgs.comp_isClosedEmbedding he
  have hc2 : HasCompactSupport (fun t : ℝ => t ^ j • g (x + t • ξ)) := by
    have := hc.smul_left (f := fun t : ℝ => t ^ j)
    exact this
  refine Continuous.integrable_of_hasCompactSupport ?_ hc2
  exact (continuous_pow j).smul (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))

theorem shift {n : ℕ} (g : (Fin n → ℝ) → ℂ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (x ξ : Fin n → ℝ) (hξ : ξ ≠ 0) (k : ℕ) (s : ℝ) :
    (∫ t : ℝ, t ^ k • g (x + s • ξ + t • ξ)) =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-s) ^ (k - j)) •
        ∫ t : ℝ, t ^ j • g (x + t • ξ) := by
  have h1 : (∫ t : ℝ, t ^ k • g (x + s • ξ + t • ξ)) =
      ∫ u : ℝ, (u + -s) ^ k • g (x + u • ξ) := by
    rw [← integral_add_right_eq_self (fun u : ℝ => (u + -s) ^ k • g (x + u • ξ)) s]
    congr 1; funext t
    congr 1
    · ring
    · congr 1; rw [add_smul]; abel
  rw [h1]
  have h2 : (fun u : ℝ => (u + -s) ^ k • g (x + u • ξ)) =
      fun u => ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-s) ^ (k - j)) • (u ^ j • g (x + u • ξ)) := by
    funext u
    rw [add_pow, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]; congr 1; ring
  rw [h2, integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul]
  · intro j _
    exact (integ g hg hgs x ξ hξ j).smul ((k.choose j : ℝ) * (-s) ^ (k - j))

end W2312_07985

open W2312_07985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_07985_c2.main := by
  intro n m f k x ξ hξ s
  simp only [OMA.S_arxiv_2312_07985_c2.momentumRay]
  have hcont : ∀ i, Continuous (fun y => f.coeff y i) := fun i =>
    (continuous_apply i).comp f.continuous_coeff
  have hsupp : ∀ i, HasCompactSupport (fun y => f.coeff y i) := fun i =>
    f.compact_support.comp_left (g := fun h : (Fin m → Fin n) → ℂ => h i) rfl
  have key : ∀ i, (∫ t : ℝ, t ^ k • f.coeff (x + s • ξ + t • ξ) i) =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-s) ^ (k - j)) •
        ∫ t : ℝ, t ^ j • f.coeff (x + t • ξ) i :=
    fun i => shift (fun y => f.coeff y i) (hcont i) (hsupp i) x ξ hξ k s
  simp_rw [key, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]
