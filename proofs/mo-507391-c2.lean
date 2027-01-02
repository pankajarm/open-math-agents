import OMAStatements.S_mo_507391_c2
open OMA.S_mo_507391_c2 FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_507391_c2.main := by
  intro V E D b c
  let h := FreeAbelianGroup.map D.liftCut
  have square (t : FreeAbelianGroup E) : c (b t) = b (h t) := by
    induction t using FreeAbelianGroup.induction_on with
    | zero => simp
    | of e => simp [b, c, h, boundary, D.top, D.left, D.right]
    | neg e ih => simp only [map_neg, ih]
    | add x y hx hy => simp only [map_add, hx, hy]
  have stable : b.range ≤ AddSubgroup.comap c b.range := by
    rintro _ ⟨t,rfl⟩
    exact ⟨h t, (square t).symm⟩
  let L := QuotientAddGroup.map b.range b.range c stable
  refine ⟨L, fun x => rfl, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective b.range z
      obtain ⟨r,hr⟩ := (QuotientAddGroup.eq_zero_iff (N := b.range) (c x)).mp hz
      exact ⟨x,r,rfl,hr.symm⟩
    · rintro ⟨x,r,rfl,hr⟩
      exact (QuotientAddGroup.eq_zero_iff (N := b.range) (c x)).mpr ⟨r,hr.symm⟩
  · intro x y r s hx hy
    constructor
    · intro he
      obtain ⟨t,ht⟩ := (QuotientAddGroup.eq_iff_sub_mem
        (N := b.range) (x := x) (y := y)).mp he
      refine ⟨t,r-s-h t,ht.symm,?_,(add_sub_cancel _ _).symm⟩
      rw [map_sub, map_sub, ← hx, ← hy, ← square, ht, map_sub, sub_self]
    · rintro ⟨t,u,ht,_,_⟩
      exact (QuotientAddGroup.eq_iff_sub_mem (N := b.range)
        (x := x) (y := y)).mpr ⟨t,ht.symm⟩
