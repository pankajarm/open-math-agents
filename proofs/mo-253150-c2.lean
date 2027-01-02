import OMAStatements.S_mo_253150_c2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.Subgroup.Map

open OMA.S_mo_253150_c2


open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [TopologicalSpace G]

omit [Group G] in
private theorem extendTwo {A D : Set G} {x y : G}
    (f : G → G → G) (l : ∀ a, Continuous (f a)) (r : ∀ b, Continuous (fun a => f a b))
    (m : ∀ a ∈ A, ∀ b ∈ A, f a b ∈ D)
    (hx : x ∈ _root_.closure A) (hy : y ∈ _root_.closure A) :
    f x y ∈ _root_.closure D := by
  rw [← closure_closure (s := D)]
  apply map_mem_closure (l x) hy
  intro b hb
  exact map_mem_closure (f := fun a => f a b) (r b) hx (fun {a} ha => m a ha b hb)

private def cl (c : WordContinuous G) (H : Subgroup G) : Subgroup G where
  carrier := _root_.closure (H : Set G)
  one_mem' := subset_closure H.one_mem
  inv_mem' hx := map_mem_closure c.inv hx (fun {_} hy => H.inv_mem hy)
  mul_mem' hx hy := extendTwo (· * ·) c.left c.right (fun _ ha _ hb => H.mul_mem ha hb) hx hy

private theorem series (c : WordContinuous G) (H : Subgroup G) (n : ℕ) :
    (derivedSeries (cl c H) n).map (cl c H).subtype ≤
      cl c ((derivedSeries H n).map H.subtype) := by
  induction n with
  | zero =>
    simp only [derivedSeries_zero,← MonoidHom.range_eq_map,range_subtype]
    exact le_rfl
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ,map_commutator,map_commutator]
    apply commutator_le.mpr
    intro x hx y hy
    exact extendTwo (A := ((derivedSeries H n).map H.subtype : Set G)) (D := (↑⁅(derivedSeries H n).map H.subtype,
      (derivedSeries H n).map H.subtype⁆ : Set G)) (fun a b => ⁅a,b⁆)
      c.commL c.commR (fun _ ha _ hb => commutator_mem_commutator ha hb) (ih hx) (ih hy)

private theorem lengthBound [T1Space G] (c : WordContinuous G) (H : Subgroup G)
    (n : ℕ) (hn : derivedSeries H n = ⊥) : derivedSeries (cl c H) n = ⊥ := by
  have incl := series c H n
  rw [hn, Subgroup.map_bot] at incl
  apply eq_bot_iff.mpr
  intro x hx
  have t : (x : G) ∈ _root_.closure ({1} : Set G) := incl ⟨x,hx,rfl⟩
  rw [isClosed_singleton.closure_eq] at t
  exact mem_bot.mpr (Subtype.ext t)

private theorem preserve [T1Space G] (c : WordContinuous G) {H : Subgroup G}
    (h : ConnectedSolvable H) : ConnectedSolvable (cl c H) := by
  obtain ⟨n,hn⟩ := h.2.solvable
  exact ⟨h.1.closure, ⟨n,lengthBound c H n hn⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_253150_c2.main := by
  intro G _ _ _ c H
  refine ⟨⟨cl c H,rfl,fun h => h.closure,lengthBound c H⟩,?_⟩
  intro h
  constructor
  · intro maximal
    have e := maximal (cl c H) subset_closure (preserve c h)
    have closed : IsClosed (cl c H : Set G) := isClosed_closure
    rw [e] at closed
    exact ⟨closed, fun K hk _ => maximal K hk⟩
  · rintro ⟨_,maximal⟩ K hk ck
    have incl : K ≤ cl c K := subset_closure
    have e := maximal (cl c K) (hk.trans incl) isClosed_closure (preserve c ck)
    exact le_antisymm (incl.trans e.le) hk

