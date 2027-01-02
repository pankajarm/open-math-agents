import OMAStatements.S_mo_354103_c2
open OMA.S_mo_354103_c2 LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_354103_c2.main := by
  intro K V W _ _ _ _ _ f
  constructor
  · obtain ⟨r, hr⟩ := f.ker.subtype.exists_leftInverse_of_injective f.ker.ker_subtype
    obtain ⟨s, hs⟩ := f.range.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    intro u
    refine ⟨s.comp (u.comp r), ?_⟩
    change f.range.mkQ.comp ((s.comp (u.comp r)).comp f.ker.subtype) = u
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hr, LinearMap.comp_id,
        ← LinearMap.comp_assoc, hs, LinearMap.id_comp]
  intro h
  constructor
  · intro hh
    obtain ⟨r, hr⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
    obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    let g := s.comp r
    have fg (w : W) (hw : w ∈ f.range) : f (g w) = w := by
      let u : f.range := ⟨w,hw⟩
      have hu : r w = u := LinearMap.congr_fun hr u
      change f (s (r w)) = w
      rw [hu]
      exact congrArg Subtype.val (LinearMap.congr_fun hs u)
    let B := h.comp g
    refine ⟨g.comp (B.comp f - h), B, ?_⟩
    ext x
    have hx : g (f x) - x ∈ f.ker := by
      rw [mem_ker, map_sub, fg _ (mem_range_self f x), sub_self]
    have hz : B (f x) - h x ∈ f.range := by
      change h (g (f x)) - h x ∈ _
      rw [← map_sub, ← Submodule.Quotient.mk_eq_zero]
      exact LinearMap.congr_fun hh ⟨_, hx⟩
    change h x = B (f x) - f (g (B (f x) - h x))
    rw [fg _ hz, sub_sub_cancel]
  · rintro ⟨A,B,rfl⟩
    ext x
    have hx : f x = 0 := x.property
    change f.range.mkQ (B (f x) - f (A x)) = 0
    rw [hx, map_zero, zero_sub, map_neg, neg_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self _ _)
