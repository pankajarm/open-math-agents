import OMAStatements.S_mo_99466_c2
import Mathlib

namespace K67w7_99466
open OMA.S_mo_99466_c2

private lemma inner_eq {n : ℕ} (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) = Real.cos (roundDist x y) := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  rw [roundDist, InnerProductGeometry.cos_angle, hx, hy]
  simp

private lemma image_ball {n : ℕ} (F : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  rw [LinearIsometryEquiv.image_closedBall, map_zero]

end K67w7_99466

open OMA.S_mo_99466_c2 K67w7_99466 in
theorem OMA.solution : type_of% @OMA.S_mo_99466_c2.main := by
  intro n f hf
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb : ∀ i, b i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun i => by
    simpa using b.orthonormal.1 i
  let s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun i => ⟨b i, hb i⟩
  have hin : ∀ x y, inner ℝ (f x : EuclideanSpace ℝ (Fin n)) (f y : EuclideanSpace ℝ (Fin n))
      = inner ℝ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) := fun x y => by
    rw [inner_eq, inner_eq, hf]
  have hv : Orthonormal ℝ (fun i => (f (s i) : EuclideanSpace ℝ (Fin n))) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hin]
    exact (orthonormal_iff_ite.1 b.orthonormal) i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (fun i => (f (s i) : EuclideanSpace ℝ (Fin n)))) := by
    rw [hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  let c := OrthonormalBasis.mk hv hspan
  have hc : ∀ i, c i = f (s i) := fun i => by simp [c]
  let F := b.equiv c (Equiv.refl _)
  have hFb : ∀ i, F (b i) = f (s i) := fun i => by simp [F, hc]
  have hF : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, F x = f x := by
    intro x
    apply c.repr.injective
    ext i
    rw [c.repr_apply_apply, c.repr_apply_apply, hc, hin, ← hFb, F.inner_map_map]
  refine ⟨F, hF, ?_, F.contDiff, F.symm.contDiff, image_ball F, image_ball F.symm⟩
  intro G hG
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply b.toBasis.ext'
  intro i
  have h1 := hG (s i)
  have h2 := hF (s i)
  simpa [s] using h1.trans h2.symm
