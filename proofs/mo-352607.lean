import OMAStatements.S_mo_352607
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.W296_352607_move {J : Type*} [Category J] (F : Jᵒᵖ ⥤ J ⥤ AddCommGrpCat) [HasCoend F]
    {i k : J} (s : i ⟶ k) (r : k ⟶ i) (hsr : s ≫ r = 𝟙 i) (y : (F.obj (op i)).obj i) :
    ∃ z : (F.obj (op k)).obj k, coend.ι F k z = coend.ι F i y := by
  refine ⟨(F.obj (op k)).map s ((F.map r.op).app i y), ?_⟩
  have h := ConcreteCategory.congr_hom (coend.condition F s) ((F.map r.op).app i y)
  simp only [ConcreteCategory.comp_apply] at h
  rw [← h]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, hsr]
  simp

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ _ hJ F _ x
  let H : AddSubgroup ↥(coend F) :=
    AddSubgroup.closure (⋃ j, Set.range (fun y : (F.obj (op j)).obj j => coend.ι F j y))
  have hall : ∀ x : ↥(coend F), x ∈ H := by
    let π : coend F ⟶ AddCommGrpCat.of (↥(coend F) ⧸ H) :=
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
    have hπ : π = 0 := by
      apply coend.hom_ext
      intro j
      ext y
      simp only [ConcreteCategory.comp_apply, Limits.comp_zero]
      show (QuotientAddGroup.mk' H) (coend.ι F j y) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      apply AddSubgroup.subset_closure
      exact Set.mem_iUnion.mpr ⟨j, y, rfl⟩
    intro x
    have := ConcreteCategory.congr_hom hπ x
    change (QuotientAddGroup.mk' H) x = 0 at this
    rwa [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at this
  have hx := hall x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨j, y, rfl⟩
  | zero =>
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact ⟨j, 0, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨i, y1, rfl⟩ := ha
    obtain ⟨j, y2, rfl⟩ := hb
    obtain ⟨k, ⟨s1, r1, h1⟩, ⟨s2, r2, h2⟩⟩ := hJ i j
    obtain ⟨z1, hz1⟩ := OMA.W296_352607_move F s1 r1 h1 y1
    obtain ⟨z2, hz2⟩ := OMA.W296_352607_move F s2 r2 h2 y2
    exact ⟨k, z1 + z2, by rw [map_add, hz1, hz2]⟩
  | neg a _ ha =>
    obtain ⟨i, y1, rfl⟩ := ha
    exact ⟨i, -y1, map_neg _ _⟩
