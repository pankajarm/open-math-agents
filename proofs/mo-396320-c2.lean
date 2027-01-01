import OMAStatements.S_mo_396320_c2
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_396320_c2
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_396320_c2.main := by
  classical
  intro D K I _ _ S χ B _ _ normal proper inner cover bound
  let fixed := fun r => univ.filter (fun i => fixes S (χ i) r)
  have hex : ∃ i, i ∉ B.biUnion fixed := by
    by_contra hn
    have inc : (univ : Finset I) ⊆ B.biUnion fixed := by
      intro i _
      by_contra hi
      exact hn ⟨i,hi⟩
    have hcard := card_le_card inc
    rw [card_univ] at hcard
    exact bound.not_ge (hcard.trans card_biUnion_le)
  obtain ⟨i,hi⟩ := hex
  have inertia (g : D) (hg : fixes S (χ i) g) : S g := by
    by_contra hout
    obtain ⟨r,hr,h,hh,rfl⟩ := cover g hout
    apply hi
    apply mem_biUnion.mpr
    refine ⟨r,hr,mem_filter.mpr ⟨mem_univ i,?_⟩⟩
    intro x hx
    have e := hg x hx
    rw [show h*r*x*(h*r)⁻¹ = h*(r*x*r⁻¹)*h⁻¹ by simp [mul_assoc,mul_inv_rev],
      inner i h hh _ (normal r x hx)] at e
    exact e
  refine ⟨i,fun g => ⟨inertia g,inner i g⟩,?_⟩
  rintro ⟨V,hV,hext⟩
  obtain ⟨g,hg⟩ := proper
  apply hg
  apply inertia
  intro x hx
  rw [← hext _ (normal g x hx),hV,hext x hx]
