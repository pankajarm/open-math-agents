import OMAStatements.S_mo_448009_c2

theorem OMA.solution : type_of% @OMA.S_mo_448009_c2.main := by
  intro S P V M _ _ _ _ r t d surj ht
  let e := (QuotientAddGroup.quotientAddEquivOfEq ht).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective r surj)
  have sec (x) : e (QuotientAddGroup.mk' t.range x) = r x := rfl
  have vert (v) : r (t v) = 0 :=
    AddMonoidHom.mem_ker.mp (ht ▸ (show t v ∈ t.range from ⟨v,rfl⟩))
  let q := QuotientAddGroup.mk' (d.comp t).range
  have hk : t.range ≤ (q.comp d).ker := by
    rintro _ ⟨v,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨v,rfl⟩
  let f := QuotientAddGroup.lift t.range (q.comp d) hk
  let ob := f.comp e.symm.toAddMonoidHom
  have val (x) : ob (r x) = q (d x) := by
    change f (e.symm (r x)) = _
    rw [← sec,e.symm_apply_apply]
    rfl
  refine ⟨⟨e,sec⟩,⟨ob,⟨val,?_⟩,?_⟩,⟨?_,?_⟩⟩
  · intro s
    constructor
    · obtain ⟨x,rfl⟩ := surj s
      rw [val]
      intro h
      obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
      change d (t v) = d x at hv
      exact ⟨x-t v,by rw [map_sub,vert,sub_zero],by rw [map_sub,hv,sub_self]⟩
    · rintro ⟨x,rfl,hx⟩
      rw [val,hx,map_zero]
  · intro g hg
    apply AddMonoidHom.ext
    intro s
    obtain ⟨x,rfl⟩ := surj s
    exact (hg.1 x).trans (val x).symm
  · intro uniq v hv
    exact uniq (t v) 0 ((vert v).trans (map_zero r).symm) hv (map_zero d)
  · intro h x y hxy hx hy
    have mem : x-y ∈ t.range := by
      rw [ht,AddMonoidHom.mem_ker,map_sub,hxy,sub_self]
    obtain ⟨v,hv⟩ := mem
    have hn : v ∈ (d.comp t).ker := by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,hv,map_sub,hx,hy,sub_self]
    exact sub_eq_zero.mp (hv.symm.trans (h hn))
