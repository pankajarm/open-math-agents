import OMAStatements.S_mo_467791_c2
import Mathlib.LinearAlgebra.Dimension.RankNullity

open OMA.S_mo_467791_c2

theorem OMA.solution : type_of% @OMA.S_mo_467791_c2.main := by
  intro G K V _ _ _ _ _ _ _ _ _ _ ρ N hc hn d s hd D
  let E : Z ρ N →ₗ[K] (Fin d → V) :=
    { toFun := fun c i => c.val (s i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective E := by
    intro c b h
    apply Subtype.ext
    have one : c.val 1 = b.val 1 :=
      (c.property.2.2 _ N.one_mem).trans (b.property.2.2 _ N.one_mem).symm
    have sub : (Subgroup.closure ((N : Set G) ∪ Set.range s) : Set G) ⊆
        {x | c.val x = b.val x} := by
      intro x hx
      refine Subgroup.closure_induction
        (p := fun t _ => c.val t = b.val t) ?_ one ?_ ?_ hx
      · rintro z (hz | ⟨i,rfl⟩)
        · exact (c.property.2.2 z hz).trans (b.property.2.2 z hz).symm
        · exact congrFun h i
      · intro y z _ _ hy hz
        rw [c.property.2.1, b.property.2.1, hy, hz]
      · intro y _ hy
        have e : c.val (y⁻¹ * y) = b.val (y⁻¹ * y) := by rw [inv_mul_cancel]; exact one
        rw [c.property.2.1, b.property.2.1, hy] at e
        exact add_right_cancel e
    exact funext fun x => closure_minimal sub
      (isClosed_eq c.property.1 b.property.1) (hd x)
  letI : FiniteDimensional K (Z ρ N) := Module.Finite.of_injective E inj
  have he := LinearMap.finrank_le_finrank_of_injective inj
  have hs : Module.finrank K (Fin d → V) = d * Module.finrank K V := by
    simp [Module.finrank_pi_fintype]
  rw [hs] at he
  have hr := D.finrank_range_add_finrank_ker
  have hq := D.range.finrank_quotient_add_finrank
  exact ⟨inferInstance, by omega⟩
