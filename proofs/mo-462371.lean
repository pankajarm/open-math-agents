import OMAStatements.S_mo_462371
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π hπ
  refine ⟨{ toFun := fun S => ⟨S.comap π, fun x hx => by
              simp only [LinearMap.mem_ker] at hx
              simp [Submodule.mem_comap, hx]⟩
            invFun := fun L => L.1.map π
            left_inv := fun S => Submodule.map_comap_eq_of_surjective hπ S
            right_inv := fun L => Subtype.ext (Submodule.comap_map_eq_self L.2)
            map_rel_iff' := ?_ }, fun S => rfl, fun L => rfl⟩
  intro S T
  simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk]
  constructor
  · intro h
    have := Submodule.map_mono (f := π) h
    rwa [Submodule.map_comap_eq_of_surjective hπ, Submodule.map_comap_eq_of_surjective hπ] at this
  · exact fun h => Submodule.comap_mono h
