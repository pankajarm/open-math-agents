import OMAStatements.S_mo_191073
import Mathlib
-- Credit: @pankajarm

namespace OMA.X290w2A

open OMA.S_mo_191073

theorem part1 (R : Type) [CommRing R] :
    (modelE R).Δ = 289 ∧
    (modelE R).toProjective.Equation (ptP R) ∧
    (modelE R).toProjective.Equation (ptQ R) ∧
    (modelE R).toProjective.neg (ptP R) = ptP R ∧
    (modelE R).toProjective.neg (ptQ R) = ptQ R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, modelE]
    norm_num
  · rw [WeierstrassCurve.Projective.equation_iff]
    simp [ptP, modelE, WeierstrassCurve.toProjective]
  · rw [WeierstrassCurve.Projective.equation_iff]
    simp [ptQ, modelE, WeierstrassCurve.toProjective]
    norm_num
  · ext i; fin_cases i <;>
      simp [ptP, modelE, WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
        WeierstrassCurve.toProjective]
  · ext i; fin_cases i <;>
      simp [ptQ, modelE, WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
        WeierstrassCurve.toProjective] <;> ring

theorem part2 (K : Type) [Field K] :
    (∀ c : K, ptP K ≠ c • neutral K) ∧
      ((2 : K) ≠ 0 → ∀ c : K, ptQ K ≠ c • neutral K) := by
  refine ⟨fun c h => ?_, fun h2 c h => ?_⟩
  · have := congrFun h 2
    simp [ptP, neutral] at this
  · have := congrFun h 0
    simp [ptQ, neutral] at this
    exact h2 this

theorem part3 : ptQ (ZMod 2) = neutral (ZMod 2) ∧ (modelE (ZMod 2)).Δ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [ptQ, neutral] <;> decide
  · rw [(part1 (ZMod 2)).1]; decide

theorem part4 (A : Type) [AddCommGroup A] (P Q : A) :
    (∀ x y : A, sameClass (P,Q) (x,0) (y,0) ↔ x = y ∨ (x = y+P ∧ Q = 0)) ∧
      (P ≠ 0 → ((∀ x y : A, sameClass (P,Q) (x,0) (y,0) → x = y) ↔ Q ≠ 0)) := by
  have key : ∀ x y : A, sameClass (P,Q) (x,0) (y,0) ↔ x = y ∨ (x = y+P ∧ Q = 0) := by
    intro x y
    simp only [sameClass, Prod.mk.injEq, Prod.mk_add_mk, zero_add, and_true]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2.symm⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2.symm⟩
  refine ⟨key, fun hP => ⟨fun h hQ => ?_, fun hQ x y hs => ?_⟩⟩
  · have := h P 0 ((key P 0).2 (Or.inr ⟨by simp, hQ⟩))
    exact hP this
  · rcases (key x y).1 hs with h | ⟨_, h⟩
    · exact h
    · exact absurd h hQ

theorem part5 (R A V : Type) [CommRing R] [AddCommGroup A] [AddCommGroup V] [Module R V]
    (P Q : A) :
    (∀ z : (A × A) × (V × V), sameClass (P,Q) z.1 0 →
        ∃! v : V × V, sameClass ((P,Q),(0 : V × V)) z (0,v)) ∧
      (∃ s : (V × V) →ₗ[R] V, ∀ v : V, ∀ w : V × V,
        sameClass ((P,Q),(0 : V × V)) (0,(v,0)) (0,w) → s w = v) := by
  refine ⟨fun z hz => ?_, ⟨LinearMap.fst R V V, fun v w hs => ?_⟩⟩
  · obtain ⟨z1, z2⟩ := z
    simp only [sameClass, zero_add] at hz
    refine ⟨z2, ?_, fun v hv => ?_⟩
    · rcases hz with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
    · simp only [sameClass, Prod.mk.injEq, Prod.mk_add_mk, zero_add, add_zero] at hv
      rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.symm
  · simp only [sameClass, Prod.mk.injEq, Prod.mk_add_mk, zero_add, add_zero] at hs
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [← h]

end OMA.X290w2A

theorem OMA.solution : type_of% @OMA.S_mo_191073.main :=
  ⟨OMA.X290w2A.part1, OMA.X290w2A.part2, OMA.X290w2A.part3, OMA.X290w2A.part4,
    OMA.X290w2A.part5⟩
