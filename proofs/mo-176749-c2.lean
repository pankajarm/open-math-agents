import OMAStatements.S_mo_176749_c2
import Mathlib

namespace OMA.W4

theorem closed_refine (X : Type) [TopologicalSpace X] [NormalSpace X] (ι : Type) [Finite ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (d : ℕ)
    (hd : ∀ x : X, d ≤ Set.ncard {i | x ∈ U i}) :
    ∃ F : ι → Set X, (∀ i, IsClosed (F i)) ∧ (∀ i, F i ⊆ U i) ∧
      ∀ x : X, d ≤ Set.ncard {i | x ∈ F i} := by
  classical
  have := Fintype.ofFinite ι
  let S := {s : Finset ι // s.card = d}
  let W : S → Set X := fun s => ⋂ i ∈ s.1, U i
  have hWo : ∀ s, IsOpen (W s) := fun s =>
    Set.Finite.isOpen_biInter s.1.finite_toSet (fun i _ => hU i)
  have hWf : ∀ x, {s | x ∈ W s}.Finite := fun x => Set.toFinite _
  have hWU : ⋃ s, W s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx := hd x
    have hfin : ({i | x ∈ U i} : Set ι) = ↑(Finset.univ.filter (fun i => x ∈ U i)) := by
      ext i; simp
    rw [hfin, Set.ncard_coe_finset] at hx
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hx
    refine Set.mem_iUnion.2 ⟨⟨t, htc⟩, ?_⟩
    refine Set.mem_iInter₂.2 fun i hi => ?_
    have := ht hi
    simpa using this
  obtain ⟨C, hCU, hCc, hCW⟩ := exists_iUnion_eq_closed_subset hWo hWf hWU
  refine ⟨fun i => ⋃ s : {s : S // i ∈ s.1.1}, C s.1, ?_, ?_, ?_⟩
  · intro i
    exact isClosed_iUnion_of_finite (fun s => hCc s.1)
  · intro i
    refine Set.iUnion_subset fun s => ?_
    intro y hy
    have := hCW s.1 hy
    exact Set.mem_iInter₂.1 this i s.2
  · intro x
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 (hCU.symm ▸ Set.mem_univ x : x ∈ ⋃ s, C s)
    have hsub : (↑s.1 : Set ι) ⊆ {i | x ∈ ⋃ s : {s : S // i ∈ s.1.1}, C s.1} := by
      intro i hi
      exact Set.mem_iUnion.2 ⟨⟨s, hi⟩, hs⟩
    calc d = s.1.card := s.2.symm
      _ = Set.ncard (↑s.1 : Set ι) := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end OMA.W4

theorem OMA.solution : type_of% @OMA.S_mo_176749_c2.main := by
  intro X _ _ ι _ U hU d hd1
  constructor
  · intro hd
    obtain ⟨F, hFc, hFU, hFd⟩ := OMA.W4.closed_refine X ι U hU d hd
    have hOG : ∀ i, ∃ O : Set X, IsOpen O ∧ F i ⊆ O ∧ closure O ⊆ U i := fun i =>
      normal_exists_closure_subset (hFc i) (hU i) (hFU i)
    choose O hOo hFO hOU using hOG
    refine ⟨F, O, fun i => closure (O i), fun i => ⟨hFc i, hOo i, isClosed_closure, hFO i,
      subset_closure, hOU i⟩, ?_, hFd⟩
    apply Set.eq_univ_of_forall
    intro x
    have h := hFd x
    have hne : ({i | x ∈ F i} : Set ι).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Set.ncard_empty] at h
      omega
    obtain ⟨i, hi⟩ := hne
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · rintro ⟨F, O, G, hFOG, -, hFd⟩ x
    refine (hFd x).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro i hi
    obtain ⟨-, -, -, h1, h2, h3⟩ := hFOG i
    exact h3 (h2 (h1 hi))
