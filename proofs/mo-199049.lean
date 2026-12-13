import OMAStatements.S_mo_199049
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_199049 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := by
  intro h
  let g0 : HolomorphicGermAtZero := ⟨((fun _ : ℂ => (0 : ℂ)) : Filter.Germ (nhds (0 : ℂ)) ℂ),
    ⟨_, differentiable_const _, rfl⟩⟩
  let g1 : HolomorphicGermAtZero := ⟨((fun z : ℂ => z) : Filter.Germ (nhds (0 : ℂ)) ℂ),
    ⟨_, differentiable_id, rfl⟩⟩
  have he : evalAtZero g0 = evalAtZero g1 := rfl
  have := congrArg Subtype.val (h.1 he)
  simp only [g0, g1, Filter.Germ.coe_eq] at this
  -- this : (fun _ => 0) =ᶠ[nhds 0] id
  have hne : ∃ᶠ z in nhds (0 : ℂ), z ≠ 0 := by
    have : (nhdsWithin (0 : ℂ) {0}ᶜ).NeBot := inferInstance
    exact Filter.frequently_iff_neBot.mpr this
  obtain ⟨z, hz1, hz2⟩ := (this.and_frequently hne).exists
  exact hz2 hz1.symm
