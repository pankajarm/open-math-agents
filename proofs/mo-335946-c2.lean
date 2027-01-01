import OMAStatements.S_mo_335946_c2
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_335946_c2

private theorem graph_mem {I J R : Type} [CommRing R] [Fintype J] [DecidableEq J]
    (A : I → J → R) (U : Submodule R (I ⊕ J → R))
    (h : ∀ j, Sum.elim (fun i => A i j) (fun k => if j=k then 1 else 0) ∈ U)
    (y : J → R) : Sum.elim (cut A y) y ∈ U := by
  let col := fun j => Sum.elim (fun i => A i j) (fun k => if j=k then (1:R) else 0)
  have decom : Sum.elim (cut A y) y = ∑ j, y j • col j := by
    funext p
    cases p with
    | inl i => simp [Finset.sum_apply,col,cut,mul_comm]
    | inr k => simp [Finset.sum_apply,col]
  rw [decom]
  exact U.sum_mem (fun j _ => U.smul_mem _ (h j))

theorem OMA.solution : type_of% @OMA.S_mo_335946_c2.main := by
  classical
  intro I J R _ _ U
  let e : J → J → R := fun j k => if j=k then 1 else 0
  constructor
  · constructor
    · intro h
      let A := fun i j => (h (e j)).exists.choose i
      have cols (j : J) : Sum.elim (fun i => A i j) (e j) ∈ U :=
        (h (e j)).exists.choose_spec
      refine ⟨A,?_,?_⟩
      · intro x y
        have hg := graph_mem A U cols y
        exact ⟨fun hx => (h y).unique hx hg,fun ex => ex.symm ▸ hg⟩
      · intro B hb
        funext i j
        have he := congrFun ((hb _ _).mp (cols j)) i
        simpa [cut,e] using he.symm
    · rintro ⟨A,ha,_⟩ y
      exact ⟨cut A y,(ha _ _).2 rfl,fun x hx => (ha _ _).1 hx⟩
  · intro A h S _ f W
    let B := fun i j => f (A i j)
    constructor
    · intro contains y
      refine graph_mem B W ?_ y
      intro j
      have hu : Sum.elim (fun i => A i j) (e j) ∈ U := by
        apply (h _ _).mpr
        funext i
        simp [cut,e]
      have eq : (fun i => f (Sum.elim (fun i => A i j) (e j) i)) =
          Sum.elim (fun i => B i j) (fun k => if j=k then 1 else 0) := by
        funext t
        cases t with
        | inl i => rfl
        | inr k => by_cases hj : j=k <;> simp [e,hj]
      rw [← eq]
      exact contains _ hu
    · intro contains v hv
      let x := fun i => v (Sum.inl i)
      let y := fun j => v (Sum.inr j)
      have hv' : Sum.elim x y ∈ U := by
        have e' : Sum.elim x y = v := by funext t; cases t <;> rfl
        rw [e']
        exact hv
      have hx := (h x y).mp hv'
      have eq : (fun i => f (v i)) =
          Sum.elim (cut B (fun j => f (y j))) (fun j => f (y j)) := by
        funext t
        cases t with
        | inr j => rfl
        | inl i =>
          change f (x i) = cut B (fun j => f (y j)) i
          rw [hx]
          simp [cut,B,map_sum]
      rw [eq]
      exact contains _
