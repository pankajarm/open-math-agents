import OMAStatements.S_mo_130144

namespace OMA.S_mo_130144.Sol4

open OMA.S_mo_130144

universe u

theorem sec_le (k K L ι : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (v : ι → Valuation L (WithZero (Multiplicative ℤ))) (D : ι → ℤ) (m : ℕ) :
    ∀ f ∈ sections k v D m, f ∈ sections K v D m := by
  intro f hf i hi
  apply hf i
  intro a
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hi _

theorem img_le (k K L ι : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (v : ι → Valuation L (WithZero (Multiplicative ℤ))) (D : ι → ℤ) (m : ℕ) :
    ∀ x ∈ imageField k (sections k v D m), x ∈ imageField K (sections K v D m) := by
  intro x hx
  have : imageField k (sections k v D m) ≤ (imageField K (sections K v D m)).restrictScalars k := by
    unfold imageField
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨s, hs, t, ht, htz, rfl⟩
    exact IntermediateField.subset_adjoin K _
      ⟨s, sec_le k K L ι v D m s hs, t, sec_le k K L ι v D m t ht, htz, rfl⟩
  exact this hx

theorem part1 (k K L ι : Type u) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (v : ι → Valuation L (WithZero (Multiplicative ℤ))) (D : ι → ℤ) (m : ℕ) :
    imageDim k (sections k v D m) ≤ Algebra.trdeg k K + imageDim K (sections K v D m) := by
  unfold imageDim
  set E := imageField K (sections K v D m)
  set F := imageField k (sections k v D m)
  rw [trdeg_add_eq (A := E) k K]
  let f : F →ₐ[k] E :=
    { toFun := fun x => ⟨x.1, img_le k K L ι v D m x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => rfl }
  exact trdeg_le_of_injective f (fun a b h => by
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this)

end OMA.S_mo_130144.Sol4

open OMA.S_mo_130144.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_130144.main := by
  intro k K L ι _ _ _ _ _ _ _ v D hfin
  refine ⟨fun m => part1 k K L ι v D m, ?_, ?_⟩
  · rintro ⟨m, hm0, hne, hdim⟩
    refine ⟨m, hm0, ?_, ?_⟩
    · intro h
      apply hne
      rw [Submodule.eq_bot_iff] at h ⊢
      intro x hx
      exact h x (sec_le k K L ι v D m x hx)
    · have h1 := part1 k K L ι v D m
      have h2 := trdeg_add_eq (A := L) k K
      have h3 : OMA.S_mo_130144.imageDim K (OMA.S_mo_130144.sections K v D m) ≤ Algebra.trdeg K L :=
        trdeg_le_of_injective (IsScalarTower.toAlgHom K _ L) Subtype.val_injective
      rw [hdim] at h1
      have hK : Algebra.trdeg k K < Cardinal.aleph0 := lt_of_le_of_lt (le_self_add) (h2 ▸ hfin)
      have hL : Algebra.trdeg K L < Cardinal.aleph0 := lt_of_le_of_lt (le_add_self) (h2 ▸ hfin)
      obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hK
      obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 hL
      obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt h3 hL)
      rw [← h2, ha, hb, hc] at h1
      rw [hc, hb] at h3 ⊢
      norm_cast at h1 h3 ⊢
      omega
  · intro m h
    rw [eq_top_iff] at h ⊢
    intro x _
    exact img_le k K L ι v D m x (h trivial)
