import OMAStatements.S_mo_339838_c2
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_339838_c2

theorem OMA.solution : type_of% @OMA.S_mo_339838_c2.main := by
  intro R M N _ _ _ _ _ _ d a ha hm hk hc U V
  let f : (M ⧸ U) → (N ⧸ V) := Quotient.lift (s := U.quotientRel)
    (fun x => V.mkQ (d x)) (by
      intro x y h
      obtain ⟨z, hz⟩ := (U.quotientRel_def).mp h
      change a • z = x - y at hz
      apply (Submodule.Quotient.eq V).mpr
      exact ⟨z, by rw [hz, map_sub]⟩)
  let D : (M ⧸ U) →ₗ[R] (N ⧸ V) :=
    { toFun := f
      map_add' := by
        intro X Y
        obtain ⟨x,rfl⟩ := U.mkQ_surjective X
        obtain ⟨y,rfl⟩ := U.mkQ_surjective Y
        rw [← map_add]
        change V.mkQ (d (x+y)) = V.mkQ (d x) + V.mkQ (d y)
        rw [map_add, map_add]
      map_smul' := by
        intro b X
        obtain ⟨x,rfl⟩ := U.mkQ_surjective X
        rw [← map_smul]
        change V.mkQ (d (b • x)) = b • V.mkQ (d x)
        rw [map_smul, map_smul] }
  have eqD (x) : D (U.mkQ x) = V.mkQ (d x) := rfl
  refine ⟨D, eqD, ?_, ?_, ?_, V.mkQ_surjective, ?_⟩
  · intro X
    obtain ⟨x,rfl⟩ := U.mkQ_surjective X
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero U).mpr ⟨x, rfl⟩
  · intro Y
    obtain ⟨y,rfl⟩ := V.mkQ_surjective Y
    obtain ⟨b,hb,x,hx⟩ := hc y
    refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero V).mpr ⟨x, by rw [map_smul,hx,mul_smul]⟩
  · intro X h
    obtain ⟨u,rfl⟩ := U.mkQ_surjective X
    rw [eqD] at h
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero V).mp h
    have hd : d (u - a • z) = 0 := by rw [map_sub,hz,sub_self]
    have he : U.mkQ (u - a • z) = U.mkQ u := by
      have hzero : U.mkQ (a • z) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ⟨z,rfl⟩
      rw [map_sub,hzero,sub_zero]
    refine ⟨_, ⟨hd,he⟩, ?_⟩
    rintro v ⟨hv,hv'⟩
    obtain ⟨w,hw⟩ := (Submodule.Quotient.eq U).mp (hv'.trans he.symm)
    change a • w = v - (u - a • z) at hw
    obtain ⟨b,hb,hbw⟩ := hk (a • w) (by rw [hw,map_sub,hv,hd,sub_self])
    apply sub_eq_zero.mp
    rw [← hw]
    exact hm w ⟨b*a,mul_ne_zero hb ha,by rw [mul_smul,hbw]⟩
  · intro y
    constructor
    · rintro ⟨X,hX⟩
      obtain ⟨x,rfl⟩ := U.mkQ_surjective X
      rw [eqD] at hX
      obtain ⟨z,hz⟩ := (Submodule.Quotient.eq V).mp hX
      exact ⟨x - a • z, by rw [map_sub,hz,sub_sub_cancel]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,eqD x⟩
