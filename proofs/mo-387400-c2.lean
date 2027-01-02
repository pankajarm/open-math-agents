import OMAStatements.S_mo_387400_c2
import Mathlib

namespace P387400
open ContinuousMap OMA.S_mo_387400_c2

noncomputable def prodEquiv (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    ContinuousMap.HomotopyEquiv (Y × EuclideanSpace ℝ (Fin n)) Y where
  toFun := ContinuousMap.fst
  invFun := ⟨fun y => (y, 0), by fun_prop⟩
  left_inv := ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) • p.2.2)
                 continuous_toFun := by fun_prop
                 map_zero_left := by intro x; simp
                 map_one_left := by intro x; simp }⟩
  right_inv := by
    have : (ContinuousMap.fst.comp ⟨fun y => (y, 0), by fun_prop⟩ : C(Y, Y)) = ContinuousMap.id Y := by
      ext y; rfl
    exact this ▸ Homotopic.refl _

/-- the graph embedding -/
noncomputable def graph {Y : Type} [TopologicalSpace Y] (f : C(Sph 6, Y)) :
    C(Sph 6, Y × EuclideanSpace ℝ (Fin 7)) := ⟨fun x => (f x, x.1), by fun_prop⟩

lemma graph_closed {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : C(Sph 6, Y)) :
    Topology.IsClosedEmbedding (graph f) := by
  haveI : CompactSpace (Sph 6) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine (graph f).continuous.isClosedEmbedding ?_
  intro x y h
  exact Subtype.ext (congrArg Prod.snd h)

lemma graph_null {Y : Type} [TopologicalSpace Y] (f : C(Sph 6, Y)) (h : (graph f).Nullhomotopic) :
    f.Nullhomotopic := by
  have := h.comp_right (ContinuousMap.fst : C(Y × EuclideanSpace ℝ (Fin 7), Y))
  have e : (ContinuousMap.fst : C(Y × EuclideanSpace ℝ (Fin 7), Y)).comp (graph f) = f := by ext x; rfl
  rwa [e] at this

lemma null_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (hg : g.Nullhomotopic) : f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, h.trans hy⟩

lemma transfer {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
    [TopologicalSpace B] (e : ContinuousMap.HomotopyEquiv X A) (h : ContinuousMap.HomotopyEquiv Y B)
    (i : C(X, Y)) (H : ∀ f : C(A, B), f.Nullhomotopic) : i.Nullhomotopic := by
  have h1 := ((H ((h.toFun.comp i).comp e.invFun)).comp_left e.toFun).comp_right h.invFun
  refine null_congr ?_ h1
  have a1 : (h.invFun.comp h.toFun).Homotopic (ContinuousMap.id Y) := h.left_inv
  have a2 : (e.invFun.comp e.toFun).Homotopic (ContinuousMap.id X) := e.left_inv
  have a3 := (a1.comp (Homotopic.refl i)).comp a2
  exact a3.symm

end P387400

open P387400 OMA.S_mo_387400_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_387400_c2.main := by
  intro a b
  refine ⟨⟨fun H f => ?_, fun H X Y _ _ i ⟨e⟩ ⟨h⟩ _ => transfer e h i H⟩, ?_⟩
  · exact graph_null f (H _ _ (graph f) ⟨.refl _⟩ ⟨prodEquiv _ 7⟩ (graph_closed f))
  · rintro ⟨g, hg⟩
    refine ⟨⟨prodEquiv _ 7⟩, ?_⟩
    let j : C(Sph 4, Wedge a b) := ⟨fun x => ⟨(x, b), Or.inr rfl⟩, by fun_prop⟩
    let r : C(Wedge a b, Sph 4) := ⟨fun p => p.1.1, by fun_prop⟩
    refine ⟨graph (j.comp g), graph_closed _, fun h => hg ?_⟩
    have := (graph_null _ h).comp_right r
    have e : r.comp (j.comp g) = g := by ext x; rfl
    rwa [e] at this
