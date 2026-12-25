import OMAStatements.S_mo_254631
import Mathlib

universe u v w

namespace OMA_H_S

open TopologicalSpace in
lemma local_proper {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z)
    {ι : Type*} (U : ι → Set Z) (hg : Continuous g) (hU : ∀ i, IsOpen (U i))
    (hc : (⋃ i, U i) = Set.univ) (h : ∀ i, IsProperMap ((U i).restrictPreimage g)) :
    IsProperMap g := by
  let V : ι → Opens Z := fun i => ⟨U i, hU i⟩
  have hV : IsOpenCover V := by
    show (⨆ i, V i) = ⊤
    apply SetLike.coe_injective
    simp only [Opens.coe_iSup, Opens.coe_top]
    exact hc
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hg, ?_, fun z => ?_⟩
  · rw [hV.isClosedMap_iff_restrictPreimage]
    intro i
    exact (h i).isClosedMap
  · have : z ∈ ⋃ i, U i := by rw [hc]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    have h1 := (h i).isCompact_preimage (isCompact_singleton (x := (⟨z, hi⟩ : U i)))
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff] at h1
    have : Subtype.val '' ((U i).restrictPreimage g ⁻¹' {⟨z, hi⟩}) = g ⁻¹' {z} := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨a, ha⟩, h2, rfl⟩
        have := congrArg Subtype.val h2
        simpa [Set.restrictPreimage] using this
      · intro hy
        refine ⟨⟨y, by simp [hy, hi]⟩, ?_, rfl⟩
        apply Subtype.ext
        simpa [Set.restrictPreimage] using hy
    rwa [this] at h1

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_254631.main := by
  refine ⟨fun X Y Z _ _ _ f g => ⟨fun hf hg => hg.comp hf, fun hg S => hg.restrictPreimage S, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro hg ι U hU hc h
    exact OMA_H_S.local_proper g U hg hU hc h
  · intro hf U U' V V' hU hV
    have h1 : closure (f ⁻¹' U) ⊆ interior (f ⁻¹' U') := by
      calc closure (f ⁻¹' U) ⊆ f ⁻¹' (closure U) := hf.closure_preimage_subset U
        _ ⊆ f ⁻¹' (interior U') := Set.preimage_mono hU
        _ ⊆ interior (f ⁻¹' U') :=
          interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage hf)
    refine ⟨h1, ?_⟩
    calc closure (f ⁻¹' U ∩ V) ⊆ closure (f ⁻¹' U) ∩ closure V := closure_inter_subset_inter_closure _ _
      _ ⊆ interior (f ⁻¹' U') ∩ interior V' := Set.inter_subset_inter h1 hV
      _ = interior (f ⁻¹' U' ∩ V') := (interior_inter).symm
  · intro Z _ Q hQ ⟨ι, U, hUo, hUc, hUQ⟩ κ W hWo hWc
    refine ⟨fun S => IsOpen S ∧ Q S, fun S hS => hS, ?_, ?_⟩
    · ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have h1 : z ∈ ⋃ i, U i := by rw [hUc]; trivial
      have h2 : z ∈ ⋃ j, W j := by rw [hWc]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h2
      exact ⟨(⟨U i, hUo i, hUQ i⟩, j), hi, hj⟩
    · intro p
      exact ⟨p.1.2.1.inter (hWo _), hQ _ _ Set.inter_subset_left p.1.2.2⟩
  · refine ⟨⟨fun n : ℤ => Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1), fun n => isOpen_Ioo, ?_, ?_⟩, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_univ, iff_true]
      refine ⟨⌊x⌋, ?_, ?_⟩
      · have := Int.lt_floor_add_one x; linarith [Int.floor_le x]
      · have := Int.lt_floor_add_one x; linarith
    · intro n
      rw [closure_Ioo (by linarith)]
      exact isCompact_Icc
    · rw [closure_univ]
      intro h
      have : CompactSpace ℝ := isCompact_univ_iff.mp h
      exact not_compactSpace_iff.mpr inferInstance this
  · intro C D _ _ ψ hψ ι c hc i
    exact lt_of_le_of_lt (hψ _) (hc i)
