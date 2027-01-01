import OMAStatements.S_mo_309764_c2
import Mathlib

namespace X5_309764
open scoped ContDiff Manifold
open Set

variable {n : ℕ}

lemma smooth (A Z : Set (EuclideanSpace ℝ (Fin n))) (u : (EuclideanSpace ℝ (Fin n)) → ℝ) (hA : IsClosed A) (hZ : IsClosed Z) (hd : Disjoint A Z)
    (hu : ContDiff ℝ ∞ u) : ∃ v : (EuclideanSpace ℝ (Fin n)) → ℝ, ContDiff ℝ ∞ v ∧ EqOn v u A ∧ EqOn v 0 Z := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) hZ hA hd.symm (n := ⊤)
  have hf : ContDiff ℝ ∞ (f : (EuclideanSpace ℝ (Fin n)) → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  refine ⟨fun x => f x * u x, hf.mul hu, fun x hx => ?_, fun x hx => ?_⟩
  · simp [h1 hx]
  · simp [h0 hx]

lemma cont (A Z : Set (EuclideanSpace ℝ (Fin n))) (u : (EuclideanSpace ℝ (Fin n)) → ℝ) (hA : IsClosed A) (hZ : IsClosed Z) (hu : Continuous u) :
    (∃ v : (EuclideanSpace ℝ (Fin n)) → ℝ, Continuous v ∧ EqOn v u A ∧ EqOn v 0 Z) ↔ EqOn u 0 (A ∩ Z) := by
  classical
  constructor
  · rintro ⟨v, -, hvA, hvZ⟩ x ⟨hxA, hxZ⟩
    rw [← hvA hxA]; exact hvZ hxZ
  · intro h0
    let w : (EuclideanSpace ℝ (Fin n)) → ℝ := fun x => if x ∈ A then u x else 0
    have hwA : ContinuousOn w A := hu.continuousOn.congr fun x hx => if_pos hx
    have hwZ : ContinuousOn w Z := continuousOn_const.congr fun x hx => by
      by_cases hxA : x ∈ A
      · simp only [w, if_pos hxA]; exact h0 ⟨hxA, hx⟩
      · simp only [w, if_neg hxA]; rfl
    have hw : ContinuousOn w (A ∪ Z) := hwA.union_of_isClosed hwZ hA hZ
    let F : C(↥(A ∪ Z), ℝ) := ⟨(A ∪ Z).domRestrict w, hw.domRestrict⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hA.union hZ) F
    have hgw : ∀ x (hx : x ∈ A ∪ Z), g x = w x := fun x hx => by
      have := congrArg (fun h : C(↥(A ∪ Z), ℝ) => h ⟨x, hx⟩) hg
      exact this
    refine ⟨g, g.continuous, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hgw x (Or.inl hx)]; exact if_pos hx
    · rw [hgw x (Or.inr hx)]
      by_cases hxA : x ∈ A
      · simp only [w, if_pos hxA]; exact h0 ⟨hxA, hx⟩
      · simp only [w, if_neg hxA]; rfl

end X5_309764

theorem OMA.solution : type_of% @OMA.S_mo_309764_c2.main :=
  fun _ => ⟨X5_309764.smooth, X5_309764.cont⟩
