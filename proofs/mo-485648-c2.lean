import OMAStatements.S_mo_485648_c2
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

open OMA.S_mo_485648_c2

open Filter

private theorem selectNode {I B : Type} (U : Ultrafilter I)
    (P : I → B → Prop) (L : List B)
    (h : ∀ᶠ j in U, ∃ g ∈ L, P j g) :
    ∃ g ∈ L, ∀ᶠ j in U, P j g := by
  induction L with
  | nil =>
    obtain ⟨j,g,hg,_⟩ := h.exists
    simp at hg
  | cons a L ih =>
    have hh : ∀ᶠ j in U, P j a ∨ ∃ g ∈ L, P j g := by
      apply h.mono
      rintro j ⟨g, hg, hp⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inl hp
      · exact Or.inr ⟨g, hg, hp⟩
    rcases Ultrafilter.eventually_or.mp hh with ha | ht
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨g, hg, hP⟩ := ih ht
      exact ⟨g, List.mem_cons_of_mem _ hg, hP⟩

theorem OMA.solution : type_of% @OMA.S_mo_485648_c2.main := by
  classical
  intro I X order nonempty dom level _mono h restrict
  let w (j : I) := Classical.choose (h j)
  let U := Ultrafilter.of (atTop : Filter I)
  refine ⟨fun x => if (∀ᶠ j in U, w j x = true) then true else false, ?_⟩
  intro i
  have tail : ∀ᶠ j in U, i ≤ j :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨g, hg, ht⟩ := selectNode U
    (fun j g => ∀ x ∈ dom i, w j x = g x) (level i)
    (tail.mono fun j hj => restrict i j hj (w j) (Classical.choose_spec (h j)))
  refine ⟨g, hg, ?_⟩
  intro x hx
  dsimp only
  split
  · next he =>
      obtain ⟨j, he', hj⟩ := (he.and ht).exists
      exact he'.symm.trans (hj x hx)
  · next hn =>
      cases hgx : g x with
      | false => rfl
      | true => exact False.elim (hn (ht.mono fun j hj => (hj x hx).trans hgx))
