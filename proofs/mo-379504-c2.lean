import OMAStatements.S_mo_379504_c2
import Mathlib.RepresentationTheory.Intertwining

open Representation

theorem OMA.solution : type_of% @OMA.S_mo_379504_c2.main := by
  intro G J A k V W _ _ _ _ _ _ _ _ n d i hi π ρ χ T hT
  constructor
  · let e : n.ker ≃* d.ker :=
      { toFun := fun g => ⟨i g, (hi g).trans g.property⟩
        invFun := fun j => ⟨i.symm j, by
          change n (i.symm j) = 1
          rw [← hi, i.apply_symm_apply]
          exact j.property⟩
        left_inv := fun g => Subtype.ext (i.symm_apply_apply g)
        right_inv := fun j => Subtype.ext (i.apply_symm_apply j)
        map_mul' := fun g h => Subtype.ext (i.map_mul g h) }
    exact ⟨e, fun _ => rfl⟩
  intro U _ _ τ
  let P : Representation k n.ker V := π.comp n.ker.subtype
  let R : Representation k n.ker W := ρ.comp (i.toMonoidHom.comp n.ker.subtype)
  have h (g : n.ker) (v : V) : T (P g v) = R g (T v) := by
    have hg : n g = 1 := g.property
    change T (π g v) = ρ (i g) (T v)
    rw [hT, hg, map_one, one_smul]
  have hinv (g : n.ker) (w : W) : T.symm (R g w) = P g (T.symm w) := by
    apply T.injective
    rw [T.apply_symm_apply, h, T.apply_symm_apply]
  let F : τ.IntertwiningMap P → τ.IntertwiningMap R := fun f =>
    ⟨T.toLinearMap.comp f.toLinearMap, fun g => by
      apply LinearMap.ext
      intro u
      change T (f (τ g u)) = R g (T (f u))
      rw [f.isIntertwining, h]⟩
  let B : τ.IntertwiningMap R → τ.IntertwiningMap P := fun f =>
    ⟨T.symm.toLinearMap.comp f.toLinearMap, fun g => by
      apply LinearMap.ext
      intro u
      change T.symm (f (τ g u)) = P g (T.symm (f u))
      rw [f.isIntertwining, hinv]⟩
  let E : τ.IntertwiningMap P ≃ₗ[k] τ.IntertwiningMap R :=
    { toFun := F
      invFun := B
      left_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun u => T.symm_apply_apply (f u))
      right_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun u => T.apply_symm_apply (f u))
      map_add' := fun f f' => IntertwiningMap.ext
        (LinearMap.ext fun u => T.map_add (f u) (f' u))
      map_smul' := fun c f => IntertwiningMap.ext
        (LinearMap.ext fun u => T.map_smul c (f u)) }
  refine ⟨E, fun _ _ => rfl, fun f => ⟨?_, ?_⟩⟩
  · intro hf x y hxy
    exact hf (congrArg T hxy)
  · intro hf x y hxy
    exact hf (T.injective hxy)
