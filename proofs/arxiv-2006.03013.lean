import OMAStatements.S_arxiv_2006_03013
import Mathlib
-- Credit: @pankajarm

open OMA.S_arxiv_2006_03013 in
theorem OMA.S_arxiv_2006_03013.solAux {H M : Type*} [Ring H] [AddCommGroup M] [Module H M]
    (e : H) (he : e * e = e) :
    ∃ f : ((rightMul e).range →ₗ[H] M) ≃ₗ[ℤ] idemImage (M := M) e,
      ∀ g, (f g).val = g ⟨e, ⟨1, one_mul e⟩⟩ := by
  set E : (rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩ with hE
  have hxE : ∀ x : (rightMul e).range, (x : H) • E = x := by
    intro x
    obtain ⟨_, ⟨h, rfl⟩⟩ := x
    apply Subtype.ext
    show (h * e) * e = h * e
    rw [mul_assoc, he]
  have memI : ∀ m : M, m ∈ idemImage e ↔ e • m = m := by
    intro m
    constructor
    · rintro ⟨m', rfl⟩
      show e • e • m' = e • m'
      rw [smul_smul, he]
    · intro h
      exact ⟨m, h⟩
  have gE : ∀ g : (rightMul e).range →ₗ[H] M, e • g E = g E := by
    intro g
    rw [← g.map_smul]
    congr 1
    exact hxE E
  refine ⟨{ toFun := fun g => ⟨g E, (memI _).2 (gE g)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun m => (LinearMap.toSpanSingleton H M (m : M)).comp
              (rightMul e).range.subtype
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl⟩
  · intro g
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.toSpanSingleton_apply]
    rw [← g.map_smul, hxE]
  · intro m
    apply Subtype.ext
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.toSpanSingleton_apply, hE]
    exact (memI _).1 m.2

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  exact OMA.S_arxiv_2006_03013.solAux e he
