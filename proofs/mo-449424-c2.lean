import OMAStatements.S_mo_449424_c2
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group

open OMA.S_mo_449424_c2

private theorem common {G : Type} [Group G] [TopologicalSpace G]
    (W : G → Set G) (ho : ∀ x, IsOpen (W x)) (he : ∀ x, 1 ∈ W x)
    (S : Finset G) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ x ∈ S, U ⊆ W x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨U,hu,h1,hsub⟩ := ih
    refine ⟨W a ∩ U, (ho a).inter hu, ⟨he a,h1⟩, ?_⟩
    intro x hx u h
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h.1
    · exact hsub x hx h.2

theorem OMA.solution : type_of% @OMA.S_mo_449424_c2.main := by
  intro G _ _ Γ hcont hd p hp hne hcon hcomp
  obtain ⟨D,hD,h1,hdisc⟩ := hd
  choose V W ho hx hw he hc using fun x => hcont x D hD h1
  obtain ⟨S,hS⟩ := hcomp V fun x => ⟨ho x,hx x⟩
  obtain ⟨U,hU,hu,hsub⟩ := common W hw he S
  obtain ⟨g,hg⟩ := hcon U hU hu
  obtain ⟨x,hxs,γ,hγ,hy⟩ := hS g
  have h := hc x _ hy _ (hsub x hxs hg)
  rw [show (g * γ)⁻¹ * (g * p * g⁻¹) * (g * γ) = γ⁻¹ * p * γ by group] at h
  have hz := hdisc _ (Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hp) hγ) h
  apply hne
  calc
    p = γ * (γ⁻¹ * p * γ) * γ⁻¹ := by group
    _ = 1 := by rw [hz]; group
