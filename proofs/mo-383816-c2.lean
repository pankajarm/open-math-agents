import OMAStatements.S_mo_383816_c2

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_383816_c2.main := by
  intro C B D _ _ _ _ _ _ _ _ _ F _ _ _ L _ _ _ X S s inj geo α dies lifts
  let Y := F.obj X
  let i := (Ext.mk₀ (F.map S.f)).postcomp Y (add_zero 1)
  let q := (Ext.mk₀ (F.map S.g)).postcomp Y (add_zero 1)
  let loc := L.mapExtAddHom Y (F.obj S.X₂) 1
  have ambient := s.map_of_exact F
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass] at dies
  obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₃ Y ambient (α.mapExactFunctor F)
    (rfl : 1 + 1 = 2) dies
  have lift : lifts b := hb
  have criterion (u) (hu : lifts u) : α.comp s.extClass (rfl : 1 + 1 = 2) = 0 ↔
      ∃ c : Ext (F.obj X) (F.obj S.X₁) 1, loc (i c) = loc u := by
    change q u = α.mapExactFunctor F at hu
    constructor
    · intro h
      obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ X s α (rfl : 1 + 1 = 2) h
      have ha' : q (a.mapExactFunctor F) = α.mapExactFunctor F := by
        rw [← ha, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        rfl
      have diff : q (u - a.mapExactFunctor F) = 0 := by rw [map_sub,hu,ha',sub_self]
      obtain ⟨c,hc⟩ := Ext.covariant_sequence_exact₂ Y ambient (u - a.mapExactFunctor F) diff
      change i c = u - a.mapExactFunctor F at hc
      have zero : loc (a.mapExactFunctor F) = 0 := (geo _).mpr ⟨a,rfl⟩
      exact ⟨c, by rw [hc,map_sub,zero,sub_zero]⟩
    · rintro ⟨c,hc⟩
      have hz : loc (u - i c) = 0 := by rw [map_sub,hc,sub_self]
      obtain ⟨a,ha⟩ := (geo _).mp hz
      have qi : q (i c) = 0 := by
        change (c.comp (Ext.mk₀ (F.map S.f)) (add_zero 1)).comp
          (Ext.mk₀ (F.map S.g)) (add_zero 1) = 0
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← F.map_comp, S.zero,
          F.map_zero, Ext.mk₀_zero, Ext.comp_zero]
      have liftA : a.comp (Ext.mk₀ S.g) (add_zero 1) = α := by
        apply inj
        rw [Functor.mapExtAddHom_apply, Functor.mapExtAddHom_apply,
          Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ha]
        change q (u - i c) = _
        rw [map_sub,hu,qi,sub_zero]
      rw [← liftA, Ext.comp_assoc_of_second_deg_zero, s.comp_extClass, Ext.comp_zero]
  refine ⟨⟨b,lift⟩, criterion, ?_⟩
  intro hlocal onto
  apply (criterion b lift).mpr
  have localLift : (b.mapExactFunctor L).comp (Ext.mk₀ (L.map (F.map S.g))) (add_zero 1) = 0 := by
    change b.comp (Ext.mk₀ (F.map S.g)) (add_zero 1) = _ at lift
    erw [← Ext.mapExactFunctor_mk₀ L (F.map S.g), ← Ext.mapExactFunctor_comp, lift, hlocal]
  obtain ⟨d,hd⟩ := Ext.covariant_sequence_exact₂ (L.obj Y) (ambient.map_of_exact L)
    (b.mapExactFunctor L) localLift
  obtain ⟨c,hc⟩ := onto d
  refine ⟨c, ?_⟩
  change c.mapExactFunctor L = d at hc
  change (c.comp (Ext.mk₀ (F.map S.f)) (add_zero 1)).mapExactFunctor L = b.mapExactFunctor L
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,hc]
  exact hd
