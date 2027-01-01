import OMAStatements.S_mo_423920_c2
import Mathlib

open OMA.S_mo_423920_c2

namespace KBCone

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional bounded above on a cone is nonpositive there. -/
lemma nonpos_of_bdd (C : ProperCone ℝ E) (f : StrongDual ℝ E) (u : ℝ) (h : ∀ a ∈ C, f a ≤ u) :
    ∀ a ∈ C, f a ≤ 0 := by
  intro a ha
  by_contra hp
  push Not at hp
  obtain ⟨n, hn⟩ := exists_nat_gt (u / f a)
  have h1 := h ((n : ℝ) • a) (C.smul_mem ha (Nat.cast_nonneg n))
  rw [map_smul, smul_eq_mul] at h1
  rw [div_lt_iff₀ hp] at hn
  linarith

/-- Two cones with disjoint nonempty interiors lie on opposite sides of a hyperplane. -/
lemma separate (C D : ProperCone ℝ E) (hC : (interior (C : Set E)).Nonempty)
    (hD : (interior (D : Set E)).Nonempty)
    (hdis : Disjoint (interior (C : Set E)) (interior (D : Set E))) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ (∀ d ∈ C, 0 ≤ f d) ∧ ∀ d ∈ D, f d ≤ 0 := by
  have cC : Convex ℝ (C : Set E) := C.toPointedCone.convex
  have cD : Convex ℝ (D : Set E) := D.toPointedCone.convex
  obtain ⟨f, u, hf, h1, h2⟩ := geometric_hahn_banach_of_nonempty_interior cD cC.interior
    hdis.symm hD hC
  have hu : 0 ≤ u := by simpa using h1 0 D.zero_mem
  refine ⟨f, hf, fun d hd => ?_, nonpos_of_bdd D f u h1⟩
  have hsub : closure (interior (C : Set E)) ⊆ {x | u ≤ f x} :=
    closure_minimal h2 (isClosed_le continuous_const f.continuous)
  rw [cC.closure_interior_eq_closure_of_nonempty_interior hC] at hsub
  exact hu.trans (hsub (subset_closure hd))

/-- A functional vanishing on a cone with interior is zero. -/
lemma eq_zero_of_cone (C : ProperCone ℝ E) (hC : (interior (C : Set E)).Nonempty)
    (f : StrongDual ℝ E) (h : ∀ d ∈ C, f d = 0) : f = 0 := by
  obtain ⟨x, hx⟩ := hC
  have hev : ∀ᶠ y in nhds x, f y = 0 :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun y hy => h y (interior_subset hy)
  have h1 : HasFDerivAt f (0 : E →L[ℝ] ℝ) x := (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  exact f.hasFDerivAt.unique h1

end KBCone
open KBCone

theorem OMA.solution : type_of% @OMA.S_mo_423920_c2.main := by
  intro E I _ _ nef hint hdis
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · ext c
    simp only [NE, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun h d ⟨i, hi⟩ => h i d hi, fun h i d hd => h d ⟨i, hd⟩⟩
  · ext d
    refine ⟨fun hd c hc => hc d hd, fun h => ?_⟩
    by_contra hd
    obtain ⟨f, hf, hneg⟩ := (nef i).hyperplane_separation_point hd
    exact absurd (h f hf) (not_le.mpr hneg)
  · obtain ⟨c, hc, h1, h2⟩ := separate (nef i) (nef j) (hint i) (hint j) (hdis i j hij)
    refine ⟨⟨c, hc, h1, fun d hd => by simpa using h2 d hd⟩, fun hsub => hc ?_⟩
    exact eq_zero_of_cone (nef j) (hint j) c fun d hd => le_antisymm (h2 d hd) (hsub h1 d hd)
