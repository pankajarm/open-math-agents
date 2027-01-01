import OMAStatements.S_mo_495937_c2
import Mathlib

namespace Aux495937

open OMA.S_mo_495937_c2

lemma cube_to_euclid {n : ℕ} (x y : CubeFamily n) (h : CubeEquivalent x y) :
    EuclideanEquivalent x y := by
  obtain ⟨p, q, fl, hy⟩ := h
  refine ⟨p, fun i j => ?_⟩
  unfold squareDistance
  rw [← Equiv.sum_comp q (fun k => if x (p i) k = x (p j) k then 0 else 1)]
  apply Finset.sum_congr rfl
  intro k _
  rw [hy i k, hy j k]
  cases fl k <;> simp

lemma euclid_trans {n : ℕ} {x y z : CubeFamily n} (h1 : EuclideanEquivalent x y)
    (h2 : EuclideanEquivalent y z) : EuclideanEquivalent x z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨p', hp'⟩ := h2
  refine ⟨p * p', fun i j => ?_⟩
  simp only [Equiv.Perm.mul_apply]
  rw [hp (p' i) (p' j), hp' i j]

lemma cube_refl {n : ℕ} (x : CubeFamily n) : CubeEquivalent x x :=
  ⟨1, 1, fun _ => false, fun i j => by simp⟩

end Aux495937

open Aux495937 OMA.S_mo_495937_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_495937_c2.main := by
  intro n
  refine ⟨fun x y h => cube_to_euclid x y h, ?_⟩
  classical
  let g : Set (CubeFamily n) → Set (CubeFamily n) :=
    fun O => {y | ∃ x ∈ O, EuclideanEquivalent x y}
  have hg : ∀ x : CubeFamily n, g {y | CubeEquivalent x y} = {y | EuclideanEquivalent x y} := by
    intro x
    ext y
    simp only [g, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x', hx', hy⟩
      exact euclid_trans (cube_to_euclid x x' hx') hy
    · intro hy
      exact ⟨x, cube_refl x, hy⟩
  have : euclideanTypes n = (cubeBasisOrbits n).image g := by
    unfold euclideanTypes cubeBasisOrbits
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp_apply]
    exact (hg x).symm
  rw [this]
  exact Finset.card_image_le
