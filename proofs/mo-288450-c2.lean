import OMAStatements.S_mo_288450_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_288450_c2

theorem OMA.solution : type_of% @OMA.S_mo_288450_c2.main := by
  classical
  intro V C _ _ hc E hl bad
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨c⟩ := hc
    exact False.elim (bad ⟨fun _ => c,by simp [proper]⟩)
  | @insert z E hz ih =>
    by_cases ok : ∃ f : V → C, proper E f
    · obtain ⟨f,hf⟩ := ok
      have forced (g : V → C) (hg : proper E g) : g z.1 = g z.2 := by
        by_contra hne
        apply bad
        refine ⟨g,?_⟩
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hne
        · exact hg e he
      have pin (a b : C) :
          a = b ↔ ∃ g : V → C, proper E g ∧ g z.1 = a ∧ g z.2 = b := by
        constructor
        · rintro rfl
          let σ := Equiv.swap (f z.1) a
          refine ⟨σ ∘ f,fun e he h => hf e he (σ.injective h),?_,?_⟩
          · exact Equiv.swap_apply_left _ _
          · simp only [Function.comp_apply,← forced f hf]
            exact Equiv.swap_apply_left _ _
        · rintro ⟨g,hg,rfl,rfl⟩
          exact forced g hg
      refine ⟨E,Finset.subset_insert _ _,z,Finset.mem_insert_self _ _,hz,
        hl z (Finset.mem_insert_self _ _),pin,?_⟩
      intro X I H x y
      constructor
      · rintro ⟨c,hc,h⟩
        have packs := fun i => (pin _ _).mp (h i)
        exact ⟨c,fun i => Classical.choose (packs i),hc,
          fun i => Classical.choose_spec (packs i)⟩
      · rintro ⟨c,g,hc,hg⟩
        exact ⟨c,hc,fun i => (pin _ _).mpr ⟨g i,hg i⟩⟩
    · obtain ⟨F,hF,q,hq,h⟩ := ih (fun e he => hl e (Finset.mem_insert_of_mem he)) ok
      exact ⟨F,hF.trans (Finset.subset_insert _ _),q,Finset.mem_insert_of_mem hq,h⟩
