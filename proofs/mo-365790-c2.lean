import OMAStatements.S_mo_365790_c2
import Mathlib

open Topology Metric OMA.S_mo_365790_c2

namespace TorsionCW

/-- carry a CW structure along a homeomorphism -/
private def carry {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : FinCW X) (h : X ≃ₜ Y) : FinCW Y where
  t2 := have := A.t2; h.symm.isEmbedding.t2Space
  fin := A.fin
  cw :=
    { cell := A.cw.cell
      map := fun n i => (A.cw.map n i).transEquiv h.toEquiv
      source_eq := A.cw.source_eq
      continuousOn := fun n i => h.continuous.comp_continuousOn (A.cw.continuousOn n i)
      continuousOn_symm := fun n i =>
        (A.cw.continuousOn_symm n i).comp h.symm.continuous.continuousOn (fun _ hx => hx)
      pairwiseDisjoint' := by
        intro p hp q hq hpq
        have d := A.cw.pairwiseDisjoint' hp hq hpq
        have e := (Set.disjoint_image_iff h.injective).mpr d
        simp only [Set.image_image] at e
        exact e
      mapsTo' := fun n i => by
        obtain ⟨I, hI⟩ := A.cw.mapsTo' n i
        refine ⟨I, fun x hx => ?_⟩
        have := hI hx
        simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨m, hm, j, hj, y, hy, e⟩ := this
        exact ⟨m, hm, j, hj, y, hy, congrArg h e⟩
      closed' := fun S _ hS => by
        rw [← h.isClosed_preimage]
        refine A.cw.closed' _ (Set.subset_univ _) fun n j => ?_
        have := (h.isClosed_preimage).mpr (hS n j)
        convert this using 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        refine and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
        exact h.injective.eq_iff.symm
      union' := by
        refine Set.eq_univ_of_forall fun y => ?_
        have : h.symm y ∈ ⋃ (n : ℕ) (j : A.cw.cell n), A.cw.map n j '' closedBall 0 1 := by
          rw [A.cw.union']; trivial
        simp only [Set.mem_iUnion] at this ⊢
        obtain ⟨n, j, x, hx, e⟩ := this
        exact ⟨n, j, x, hx, (congrArg h e).trans (h.apply_symm_apply y)⟩ }

private lemma carry_iso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : FinCW X) (h : X ≃ₜ Y) :
    IsCellIso A (carry A h) h :=
  ⟨fun _ => Equiv.refl _, fun _ _ _ _ => rfl⟩

variable (T : Torsion)

private lemma change {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A A' : FinCW X) (B B' : FinCW Y)
    (f : ContinuousMap.HomotopyEquiv X Y) :
    T.τ A' B' f = T.τ A B f + T.τ B B' (.refl Y) + T.push f.toFun (T.τ A' A (.refl X)) := by
  have h1 : T.τ A' B' f = T.τ A' B' (f.trans (.refl Y)) := T.homotopic _ _ _ _ (.refl _)
  have h2 : T.τ A' B f = T.τ A' B ((ContinuousMap.HomotopyEquiv.refl X).trans f) := T.homotopic _ _ _ _ (.refl _)
  have h3 : T.push (ContinuousMap.HomotopyEquiv.refl Y).toFun (T.τ A' B f) = T.τ A' B f := T.push_id _
  rw [h1, T.comp A' B B', h3, h2, T.comp A' A B]
  abel

private lemma self_zero {X : Type} [TopologicalSpace X] (A : FinCW X) : T.τ A A (.refl X) = 0 := by
  have h := change T A A A A (.refl X)
  have h3 : T.push (ContinuousMap.HomotopyEquiv.refl X).toFun (T.τ A A (.refl X)) = T.τ A A (.refl X) := T.push_id _
  rw [h3, add_assoc] at h
  have h4 : T.τ A A (.refl X) + T.τ A A (.refl X) = 0 := left_eq_add.mp h
  rw [h4, add_zero] at h
  have h5 := T.comp A A A (.refl X) (.refl X)
  rw [h3, h4] at h5
  rw [← h5]
  exact T.homotopic _ _ _ _ (.refl _)

end TorsionCW

open TorsionCW in
theorem OMA.solution : type_of% @OMA.S_mo_365790_c2.main := by
  intro T
  refine ⟨fun X Y _ _ A A' B B' f => change T A A' B B' f, ?_⟩
  tfae_have 1 → 2 := fun h X Y _ _ A A' B B' f e => by rw [← h X Y A A' B B' f, e]
  tfae_have 2 → 3 := fun h X _ A A' => h X X A A A A' (.refl X) (self_zero T A)
  tfae_have 3 → 1 := fun h X Y _ _ A A' B B' f => by
    rw [change T A A' B B' f, h Y B B', h X A' A, map_zero, add_zero, add_zero]
  tfae_have 1 → 4 := fun h X Y _ _ A B e => by
    rw [h X Y A A B (carry A e)]
    exact T.cellIso _ _ _ (carry_iso A e)
  tfae_have 4 → 3 := fun h X _ A A' => by
    rw [← h X X A A' (Homeomorph.refl X)]
    exact T.homotopic _ _ _ _ (.refl _)
  tfae_finish
