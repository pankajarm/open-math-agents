import OMAStatements.S_mo_230380
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.S_mo_230380.ess_surj (C D : Type) [Category.{0} C] [Category.{0} D]
    [IsIdempotentComplete C] (F : C ⥤ D) [F.Full] [F.Faithful]
    (hY : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) : F.EssSurj := by
  refine ⟨fun Y => ?_⟩
  obtain ⟨X, ⟨r⟩⟩ := hY Y
  have hr : r.i ≫ r.r = 𝟙 Y := r.retract
  let e : X ⟶ X := F.preimage (r.r ≫ r.i)
  have hFe : F.map e = r.r ≫ r.i := F.map_preimage _
  have he : e ≫ e = e := by
    apply F.map_injective
    rw [F.map_comp, hFe, Category.assoc, ← Category.assoc r.i, hr, Category.id_comp]
  obtain ⟨Z, i', r', h1, h2⟩ := IsIdempotentComplete.idempotents_split X e he
  refine ⟨Z, ⟨Iso.mk (F.map i' ≫ r.r) (r.i ≫ F.map r') ?_ ?_⟩⟩
  · calc (F.map i' ≫ r.r) ≫ r.i ≫ F.map r' = F.map i' ≫ (r.r ≫ r.i) ≫ F.map r' := by
          simp only [Category.assoc]
      _ = F.map (i' ≫ e ≫ r') := by rw [← hFe, F.map_comp, F.map_comp]
      _ = 𝟙 _ := by rw [← h2, ← Category.assoc, ← Category.assoc, h1, Category.id_comp,
          h1, F.map_id]
  · calc (r.i ≫ F.map r') ≫ F.map i' ≫ r.r = r.i ≫ F.map (r' ≫ i') ≫ r.r := by
          simp only [Category.assoc, F.map_comp]
      _ = (r.i ≫ r.r) ≫ (r.i ≫ r.r) := by rw [h2, hFe]; simp only [Category.assoc]
      _ = 𝟙 Y := by rw [hr, Category.id_comp]

theorem OMA.solution : type_of% @OMA.S_mo_230380.main := by
  intro C D _ _ _ F _ _ hY
  have h := OMA.S_mo_230380.ess_surj C D F hY
  exact ⟨h, { }⟩
