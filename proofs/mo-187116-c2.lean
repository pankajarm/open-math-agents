import OMAStatements.S_mo_187116_c2
import Mathlib.Topology.KrullDimension

open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_187116_c2.main := by
  intro A H M _ _ _ _ _ p f S R cp dp cf ds hr fiber
  have cover : range f ⊆ closure R := by
    refine (cf.range_subset_closure_image_dense (dp.dense_image cp ds)).trans ?_
    exact closure_mono (by rw [image_image]; exact hr.image_subset)
  let F : H → closure R := fun x => ⟨f x, cover ⟨x, rfl⟩⟩
  have cF : Continuous F := cf.subtype_mk _
  have mono : StrictMono (IrreducibleCloseds.map F cF) := by
    intro X Y h
    refine lt_of_le_of_ne (IrreducibleCloseds.map_mono cF h.le) ?_
    intro eq
    obtain ⟨x,hx⟩ := QuasiSober.sober X.isIrreducible X.isClosed
    obtain ⟨y,hy⟩ := QuasiSober.sober Y.isIrreducible Y.isClosed
    have ηx : IsGenericPoint (F x) (IrreducibleCloseds.map F cF X : Set (closure R)) :=
      hx.image cF
    rw [eq] at ηx
    have same : F x = F y := ηx.eq (hy.image cF)
    have eyx := fiber y x (hy.specializes (h.le hx.mem)) (congrArg Subtype.val same.symm)
    subst y
    exact h.ne (SetLike.coe_injective (hx.def.symm.trans hy.def))
  have lower : topologicalKrullDim H ≤ topologicalKrullDim (closure R) :=
    Order.krullDim_le_of_strictMono _ mono
  exact ⟨cover, lower, fun _ e => e ▸ lower⟩
