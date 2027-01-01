import OMAStatements.S_arxiv_2303_07691_c2
import Mathlib

namespace IEnvProof

open OMA.S_arxiv_2303_07691_c2

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma subset_wstar (S : Set (StrongDual ℝ X)) : S ⊆ wstarClConv S := by
  intro x hx
  show StrongDual.toWeakDual x ∈ closure (StrongDual.toWeakDual '' convexHull ℝ S)
  exact subset_closure (Set.mem_image_of_mem _ (subset_convexHull ℝ S hx))

lemma wstar_convex (S : Set (StrongDual ℝ X)) : Convex ℝ (wstarClConv S) := by
  have h1 : Convex ℝ (StrongDual.toWeakDual '' convexHull ℝ S) :=
    (convex_convexHull ℝ S).linear_image StrongDual.toWeakDual.toLinearMap
  have h2 := h1.closure
  exact h2.linear_preimage StrongDual.toWeakDual.toLinearMap

lemma wstar_closed (S : Set (StrongDual ℝ X)) : IsClosed (wstarClConv S) :=
  (isClosed_closure (X := WeakDual ℝ X)
    (s := StrongDual.toWeakDual '' convexHull ℝ S)).preimage NormedSpace.Dual.toWeakDual_continuous

lemma part1 (A : Set (StrongDual ℝ X)) :
    closure (convexHull ℝ A) ⊆ IEnv A ∧ IEnv A ⊆ wstarClConv A := by
  constructor
  · intro x hx
    simp only [IEnv, Set.mem_iInter]
    intro An hAn
    refine closure_mono (convexHull_mono ?_) hx
    intro y hy
    rw [← hAn] at hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨n, subset_wstar _ hn⟩
  · intro x hx
    simp only [IEnv, Set.mem_iInter] at hx
    have := hx (fun _ => A) (Set.iUnion_const A)
    simp only [Set.iUnion_const] at this
    rwa [(wstar_convex A).convexHull_eq, (wstar_closed A).closure_eq] at this

lemma part2 [FiniteDimensional ℝ X] (A : Set (StrongDual ℝ X)) :
    IEnv A = closure (convexHull ℝ A) := by
  refine Set.Subset.antisymm ?_ (part1 A).1
  refine (part1 A).2.trans ?_
  intro x hx
  have hx' : StrongDual.toWeakDual x ∈ closure (StrongDual.toWeakDual '' convexHull ℝ A) := hx
  have hcont : Continuous (fun y : WeakDual ℝ X => WeakDual.toStrongDual y) := by
    have : FiniteDimensional ℝ (WeakDual ℝ X) :=
      inferInstanceAs (FiniteDimensional ℝ (StrongDual ℝ X))
    exact LinearMap.continuous_of_finiteDimensional
      (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)).toLinearMap
  have := map_mem_closure hcont hx' (t := convexHull ℝ A) (by
    rintro _ ⟨y, hy, rfl⟩
    exact hy)
  exact this

end IEnvProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_07691_c2.main :=
  ⟨fun _ _ _ A => IEnvProof.part1 A, fun _ _ _ _ A => IEnvProof.part2 A⟩
