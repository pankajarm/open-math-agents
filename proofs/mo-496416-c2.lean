import OMAStatements.S_mo_496416_c2
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

open OMA.S_mo_496416_c2

theorem OMA.solution : type_of% @OMA.S_mo_496416_c2.main := by
  intro R A cr aa ma extend B X Z ab mb ax mx az mz b d sq
  constructor
  · intro h hh
    obtain ⟨f,hf⟩ := extend (LinearMap.ker d) h
    refine ⟨f,?_,hf⟩
    intro y
    exact (hf ⟨b y,sq y⟩).trans (hh y)
  · intro Y ay my f g u
    constructor
    · rintro ⟨s,hs⟩ x hx
      apply sub_eq_zero.mp
      rw [hs,hx,map_zero]
    · intro h
      let a := f - g.comp u
      have desc (x y : X) (he : d x = d y) : a x = a y := by
        apply sub_eq_zero.mp
        rw [← map_sub]
        change f (x-y) - g (u (x-y)) = 0
        exact sub_eq_zero.mpr (h _ (by rw [map_sub,he,sub_self]))
      let r (z : LinearMap.range d) := Classical.choose z.property
      have right (z : LinearMap.range d) : d (r z) = z.val := Classical.choose_spec z.property
      let t : LinearMap.range d →ₗ[R] A :=
        { toFun := fun z => a (r z)
          map_add' := by
            intro z w
            rw [← map_add]
            apply desc
            rw [right,map_add,right,right]
            rfl
          map_smul' := by
            intro c z
            change a (r (c • z)) = c • a (r z)
            rw [← map_smul]
            apply desc
            rw [right,map_smul,right]
            rfl }
      obtain ⟨s,hs⟩ := extend (LinearMap.range d) t
      refine ⟨s,?_⟩
      intro x
      let z : LinearMap.range d := ⟨d x,x,rfl⟩
      exact (desc x (r z) (right z).symm).trans (hs z).symm
