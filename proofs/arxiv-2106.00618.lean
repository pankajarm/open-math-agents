import OMAStatements.S_arxiv_2106_00618
import Mathlib

theorem OMA.aux_2106_00618 (S : Set OMA.S_arxiv_2106_00618.FreeUltrafilter)
    [DiscreteTopology S] (u : S) :
    ∃ s : Set ℕ, s ∈ u.val.val ∧ ∀ v : S, s ∈ v.val.val → v = u := by
  have ho : IsOpen ({u} : Set S) := isOpen_discrete _
  obtain ⟨t, ht, htu⟩ := isOpen_induced_iff.mp ho
  obtain ⟨t', ht', ht'u⟩ := isOpen_induced_iff.mp ht
  have hu : u.val.val ∈ t' := by
    have : u ∈ (Subtype.val ⁻¹' t : Set S) := by rw [htu]; rfl
    have h2 : u.val ∈ (Subtype.val ⁻¹' t' : Set OMA.S_arxiv_2106_00618.FreeUltrafilter) := by
      rw [ht'u]; exact this
    exact h2
  obtain ⟨w, ⟨s, rfl⟩, hsu, hsub⟩ := ultrafilterBasis_is_basis.exists_subset_of_mem_open hu ht'
  refine ⟨s, hsu, fun v hv => ?_⟩
  have h1 : v.val.val ∈ t' := hsub hv
  have h2 : v.val ∈ t := by rw [← ht'u]; exact h1
  have h3 : v ∈ (Subtype.val ⁻¹' t : Set S) := h2
  rw [htu] at h3
  exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  intro S hS
  constructor
  · rintro ⟨A, hA, hdisj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    have hopen : IsOpen ((fun v : S => v.val.val) ⁻¹' {w : Ultrafilter ℕ | A u ∈ w}) :=
      (continuous_subtype_val.comp continuous_subtype_val).isOpen_preimage _
        (ultrafilter_isOpen_basic _)
    convert hopen using 1
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact hA v
    · intro hv
      by_contra hne
      have hd := hdisj hne
      have hmem : A v ∩ A u ∈ v.val.val := Filter.inter_mem (hA v) hv
      rw [Set.disjoint_iff_inter_eq_empty.mp hd] at hmem
      exact Ultrafilter.empty_notMem hmem
  · intro hD
    choose B hBu hBv using OMA.aux_2106_00618 S
    have : Countable S := hS.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
    refine ⟨fun u => B u ∩ ⋂ v ∈ {v : S | f v < f u}, (B v)ᶜ, fun u => ?_, ?_⟩
    · refine Filter.inter_mem (hBu u) ?_
      have hfin : {v : S | f v < f u}.Finite :=
        (Set.finite_lt_nat (f u)).preimage hf.injOn
      refine (Filter.biInter_mem hfin).mpr ?_
      intro v hv
      rw [Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem]
      intro hB
      have := hBv v u hB
      subst this
      exact lt_irrefl _ (show f u < f u from hv)
    · intro u v huv
      rw [Set.disjoint_left]
      intro x hxu hxv
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff] at hxu hxv
      rcases lt_trichotomy (f u) (f v) with h | h | h
      · exact hxv.2 u h hxu.1
      · exact huv (hf h)
      · exact hxu.2 v h hxv.1

