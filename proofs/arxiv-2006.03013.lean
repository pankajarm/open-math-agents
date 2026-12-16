import OMAStatements.S_arxiv_2006_03013
import Mathlib

open OMA.S_arxiv_2006_03013 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  have hmem : ∀ g : ((rightMul e).range →ₗ[H] M), g ⟨e, ⟨1, one_mul e⟩⟩ ∈ idemImage (M := M) e := by
    intro g
    refine ⟨g ⟨e, ⟨1, one_mul e⟩⟩, ?_⟩
    change e • g ⟨e, ⟨1, one_mul e⟩⟩ = _
    rw [← map_smul]
    congr 1
    ext
    simp [he]
  have hfix : ∀ m : idemImage (M := M) e, e • (m : M) = m := by
    rintro ⟨m, m', rfl⟩
    change e • e • m' = e • m'
    rw [← mul_smul, he]
  let inv : idemImage (M := M) e → ((rightMul e).range →ₗ[H] M) := fun m =>
    { toFun := fun y => (y : H) • (m : M)
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] }
  refine ⟨{ toFun := fun g => ⟨g ⟨e, ⟨1, one_mul e⟩⟩, hmem g⟩
            map_add' := by intros; rfl
            map_smul' := by intros; rfl
            invFun := inv
            left_inv := ?_
            right_inv := ?_ }, fun g => rfl⟩
  · intro g
    ext ⟨y, x, rfl⟩
    change (x * e) • g ⟨e, ⟨1, one_mul e⟩⟩ = g ⟨x * e, ⟨x, rfl⟩⟩
    rw [← map_smul]
    congr 1
    ext
    simp [mul_assoc, he]
  · intro m
    ext
    exact hfix m
