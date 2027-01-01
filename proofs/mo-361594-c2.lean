import OMAStatements.S_mo_361594_c2
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.ByContra

open OMA.S_mo_361594_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_361594_c2.main := by
  intro n A ha
  constructor
  · rintro ⟨B,hb,hr,_⟩
    constructor
    · have hs : separated B univ := by
        intro b h
        obtain ⟨i,hi,_⟩ := hb b h
        exact ⟨i,hi,mem_univ _⟩
      obtain ⟨a,h,_⟩ := (hr _).mp hs
      exact ⟨a,h⟩
    · intro i
      have hs : separated B (univ.erase i) := by
        intro b h
        obtain ⟨x,hx,y,hy,he⟩ := hb b h
        by_cases e : x = i
        · subst x
          exact ⟨y,hy,mem_erase.mpr ⟨he.symm,mem_univ _⟩⟩
        · exact ⟨x,hx,mem_erase.mpr ⟨e,mem_univ _⟩⟩
      obtain ⟨a,h,hsu⟩ := (hr _).mp hs
      exact ⟨a,h,fun hi => (mem_erase.mp (hsu hi)).1 rfl⟩
  · rintro ⟨⟨a₀,ha₀⟩,hmiss⟩
    let B : Family n := fun b => ∀ a, A a → ∃ i ∈ b, i ∈ a
    have hb : blocks B := by
      intro b h
      obtain ⟨i,hi,_⟩ := h a₀ ha₀
      obtain ⟨a,ha',he⟩ := hmiss i
      obtain ⟨j,hj,hja⟩ := h a ha'
      exact ⟨i,hi,j,hj,fun e => he (e.symm ▸ hja)⟩
    have hr (D : Finset (Fin n)) : separated B D ↔ ∃ a, A a ∧ a ⊆ D := by
      constructor
      · intro hs
        by_contra hn
        have hc : B Dᶜ := by
          intro a h
          by_contra hf
          apply hn
          refine ⟨a,h,?_⟩
          intro i hi
          by_contra he
          exact hf ⟨i,mem_compl.mpr he,hi⟩
        obtain ⟨i,hi,he⟩ := hs _ hc
        exact mem_compl.mp hi he
      · rintro ⟨a,h,hsub⟩ b hb'
        obtain ⟨i,hi,h'⟩ := hb' a h
        exact ⟨i,hi,hsub h'⟩
    refine ⟨B,hb,hr,?_⟩
    intro D
    constructor
    · rintro ⟨hs,hmin⟩
      obtain ⟨a,h,hsub⟩ := (hr _).mp hs
      have he := hmin a ((hr _).mpr ⟨a,h,Subset.rfl⟩) hsub
      exact he ▸ h
    · intro hd
      refine ⟨(hr _).mpr ⟨D,hd,Subset.rfl⟩,?_⟩
      intro C hc hsub
      obtain ⟨a,h,hac⟩ := (hr _).mp hc
      have he := ha a D h hd (Subset.trans hac hsub)
      subst a
      exact Subset.antisymm hsub hac
