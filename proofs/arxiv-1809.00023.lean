import OMAStatements.S_arxiv_1809_00023
import Mathlib

theorem OMA.W286.aux.{u} : type_of% @OMA.S_arxiv_1809_00023.main.{u} := by
  intro G _ f
  refine ⟨⟨fun a b h => Subtype.ext h, ?_⟩, ?_⟩
  · intro a
    refine ⟨⟨a, ?_⟩, rfl⟩
    refine ⟨⟨fun i => Subgroup.zpowers (a.val i), fun i => ?_, fun i g hg => ?_⟩, fun i => ?_⟩
    · exact ⟨{a.val i}, by simp [Subgroup.zpowers_eq_closure]⟩
    · obtain ⟨z, rfl⟩ := hg
      exact ⟨z, by simp [a.property i]⟩
    · exact Subgroup.mem_zpowers _
  · intro H J a b ha hb ⟨x, hx⟩
    refine ⟨⟨fun i => H.sub i ⊔ J.sub i ⊔ Subgroup.zpowers (x i), fun i => ?_,
      fun i g hg => ?_⟩, fun i => le_sup_left.trans le_sup_left,
      fun i => le_sup_right.trans le_sup_left, x, fun i => ?_, hx⟩
    · exact ((H.fg i).sup (J.fg i)).sup ⟨{x i}, by simp [Subgroup.zpowers_eq_closure]⟩
    · have key : f i (x (i + 1)) = (b i)⁻¹ * x i * a i := by
        rw [hx i]; group
      have h1 : Subgroup.map (f i) (H.sub (i + 1) ⊔ J.sub (i + 1) ⊔ Subgroup.zpowers (x (i + 1)))
          ≤ H.sub i ⊔ J.sub i ⊔ Subgroup.zpowers (x i) := by
        rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers]
        refine sup_le (sup_le ?_ ?_) ?_
        · rintro _ ⟨g, hg, rfl⟩
          exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (H.map_mem i hg))
        · rintro _ ⟨g, hg, rfl⟩
          exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (J.map_mem i hg))
        · rw [Subgroup.zpowers_le, key]
          refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) ?_) ?_
          · exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (hb i))
          · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
          · exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (ha i))
      exact h1 ⟨g, hg, rfl⟩
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_00023.main := OMA.W286.aux
