import OMAStatements.S_mo_296700
import Mathlib

namespace OMA.P210B

open OMA.S_mo_296700

theorem clopen_triv {X : Type} [TopologicalSpace X] (h : FixedPointProperty X)
    (s : Set X) (hs : IsClopen s) (a b : X) (ha : a ∈ s) (hb : b ∉ s) : False := by
  classical
  have hc : Continuous (s.piecewise (fun _ => b) (fun _ => a)) :=
    continuous_const.piecewise (by simp [hs.frontier_eq]) continuous_const
  obtain ⟨x, hx⟩ := h _ hc
  by_cases hxs : x ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ hxs] at hx
    exact hb (hx ▸ hxs)
  · rw [Set.piecewise_eq_of_notMem _ _ _ hxs] at hx
    exact hxs (hx ▸ ha)

theorem part1 (A : Type) [TopologicalSpace A] (h : FixedPointProperty A) : ConnectedSpace A := by
  rw [connectedSpace_iff_clopen]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, _⟩ := h id continuous_id
    exact ⟨x⟩
  · intro s hs
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne.1
    obtain ⟨b, hb⟩ : ∃ b, b ∉ s := by
      by_contra hh
      push Not at hh
      exact hne.2 (Set.eq_univ_of_forall hh)
    exact clopen_triv h s hs a b ha hb

theorem part2 (A : Type) [TopologicalSpace A]
    (H : ∀ C : Set A, IsClosed C → C.Nonempty → FixedPointProperty C)
    (C D : Set A) (hC : IsClosed C) (hD : IsClosed D) (hCn : C.Nonempty) (hDn : D.Nonempty) :
    (C ∩ D).Nonempty := by
  by_contra hcd
  rw [Set.not_nonempty_iff_eq_empty] at hcd
  have hE := H (C ∪ D) (hC.union hD) (hCn.mono Set.subset_union_left)
  obtain ⟨c, hc⟩ := hCn
  obtain ⟨d, hd⟩ := hDn
  let s : Set (C ∪ D : Set A) := Subtype.val ⁻¹' C
  have hsc : sᶜ = Subtype.val ⁻¹' D := by
    ext ⟨x, hx⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, s]
    constructor
    · intro hxc
      rcases hx with h1 | h1
      · exact absurd h1 hxc
      · exact h1
    · intro hxd hxc
      have : x ∈ C ∩ D := ⟨hxc, hxd⟩
      rw [hcd] at this
      exact this
  have hs : IsClopen s := by
    refine ⟨hC.preimage continuous_subtype_val, ?_⟩
    rw [← isClosed_compl_iff, hsc]
    exact hD.preimage continuous_subtype_val
  refine clopen_triv hE s hs ⟨c, Or.inl hc⟩ ⟨d, Or.inr hd⟩ hc ?_
  intro hdc
  have : d ∈ C ∩ D := ⟨hdc, hd⟩
  rw [hcd] at this
  exact this

end OMA.P210B

theorem OMA.solution : type_of% @OMA.S_mo_296700.main := by
  refine ⟨OMA.P210B.part1, OMA.P210B.part2, ?_⟩
  intro A _ _ _ H
  have key := (isCompact_univ (X := A)).inter_iInter_nonempty
    (fun C : {C : Set A // IsClosed C ∧ C.Nonempty} => (C : Set A)) (fun C => C.2.1) ?_
  · rw [Set.univ_inter] at key
    exact key
  intro u
  rw [Set.univ_inter]
  have : ∀ u : Finset {C : Set A // IsClosed C ∧ C.Nonempty},
      IsClosed (⋂ i ∈ u, (i : Set A)) ∧ (⋂ i ∈ u, (i : Set A)).Nonempty := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u _ ih =>
      rw [Finset.set_biInter_insert]
      refine ⟨a.2.1.inter ih.1, ?_⟩
      exact OMA.P210B.part2 A H _ _ a.2.1 ih.1 a.2.2 ih.2
  exact (this u).2
