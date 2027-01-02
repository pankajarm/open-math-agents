import OMAStatements.S_mo_119320_c2
open OMA.S_mo_119320_c2 LinearMap Module

theorem OMA.solution : type_of% @OMA.S_mo_119320_c2.main := by
  intro K V I G _ _ _ _ H ρ e s dim dh ee ss ses stable comm
  have fix (u : e.range) : e u = u := by
    obtain ⟨x,hx⟩ := u.property
    rw [← hx, ee]
  have kill (u : e.range) : e (s u) = 0 := by
    have h := ses u
    rw [fix, sub_self] at h
    exact (show Function.Involutive s from ss).injective (h.trans (map_zero s).symm)
  let f : V ≃ₗ[K] e.range × e.range :=
    { toFun := fun x => (e.rangeRestrict x, e.rangeRestrict (s x))
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      invFun := fun p => p.1.val + s p.2.val
      left_inv := by
        intro x
        change e x + s (e (s x)) = x
        rw [ses, add_comm, sub_add_cancel]
      right_inv := by
        rintro ⟨u,v⟩
        apply Prod.ext
        · apply Subtype.ext
          change e (u.val + s v.val) = u.val
          rw [map_add, fix, kill, add_zero]
        · apply Subtype.ext
          change e (s (u.val + s v.val)) = v.val
          rw [map_add s, ss, map_add, kill, fix, zero_add] }
  refine ⟨?_,f,?_,?_⟩
  · have h := f.finrank_eq
    rw [finrank_prod, dim] at h
    omega
  · intro i
    let L := (H i).comap e.range.subtype
    have hmap : (H i).map f.toLinearMap = L.prod L := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(stable i x hx).1, (stable i _ (stable i x hx).2).1⟩
      · intro hp
        refine ⟨f.symm p, ?_, f.apply_symm_apply p⟩
        exact (H i).add_mem hp.1 (stable i p.2.val hp.2).2
    refine ⟨L, ?_, hmap⟩
    have h := (f.ofSubmodules (H i) (L.prod L) hmap).finrank_eq
    have iso : (L.prod L) ≃ₗ[K] (L × L) :=
      { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
        invFun := fun x => ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [dh, iso.finrank_eq, finrank_prod] at h
    omega
  · intro g
    refine ⟨e.rangeRestrict.comp ((ρ g).comp e.range.subtype), ?_⟩
    intro x
    apply Prod.ext
    · apply Subtype.ext
      change e (ρ g x) = e (ρ g (e x))
      rw [(comm g x).1, (comm g (e x)).1, ee]
    · apply Subtype.ext
      change e (s (ρ g x)) = e (ρ g (e (s x)))
      rw [(comm g x).2, (comm g (s x)).1, (comm g (e (s x))).1, ee]
