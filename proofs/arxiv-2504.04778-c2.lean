import OMAStatements.S_arxiv_2504_04778_c2
import Mathlib

namespace KD1PwlCycle

open Filter OMA.S_arxiv_2504_04778_c2
open scoped Topology

variable {n m : ℕ} (L : Fin m → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : EuclideanSpace ℝ (Fin n) → Fin m)

theorem iter_eq (k : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    (pwl L σ)^[k] p = itin L σ k p p := by
  induction k with
  | zero => simp [itin]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [itin, LinearMap.comp_apply, pwl]
    rw [← ih]

theorem local_eq (p : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (h : ∀ i < k, ∀ᶠ q in 𝓝 ((pwl L σ)^[i] p), σ q = σ ((pwl L σ)^[i] p)) :
    ∀ᶠ q in 𝓝 p, (pwl L σ)^[k] q = itin L σ k p q := by
  induction k with
  | zero => exact Eventually.of_forall fun q => by simp [itin]
  | succ k ih =>
    have IH := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have cont : Tendsto (itin L σ k p) (𝓝 p) (𝓝 ((pwl L σ)^[k] p)) := by
      rw [iter_eq L σ k p]
      exact (LinearMap.continuous_of_finiteDimensional _).tendsto p
    have hσ := cont.eventually (h k (Nat.lt_succ_self k))
    filter_upwards [IH, hσ] with q h1 h2
    rw [Function.iterate_succ_apply', h1]
    simp only [pwl, itin, LinearMap.comp_apply]
    rw [h2]

end KD1PwlCycle

open KD1PwlCycle in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04778_c2.main := by
  intro n m L σ p k _ hp hcyc hloc
  refine ⟨?_, ?_⟩
  · have hd := (LinearMap.toContinuousLinearMap (OMA.S_arxiv_2504_04778_c2.itin L σ k p)).hasFDerivAt
      (x := p)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [local_eq L σ p k hloc] with q hq
    rw [hq]; rfl
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := p)
    refine ⟨?_, hp⟩
    rw [Module.End.mem_eigenspace_iff, one_smul, ← iter_eq L σ k p, hcyc]
