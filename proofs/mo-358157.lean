import OMAStatements.S_mo_358157
import Mathlib

theorem OMA.W254.aux.{u, v} : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (i : X → Y), Continuous i → Function.Injective i →
      MeasurableEmbedding i ∧ ∃ e : X ≃ᵐ Set.range i, ∀ x, (e x : Y) = i x := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have hK : ∀ n, MeasurableEmbedding (i ∘ (Subtype.val : compactCovering X n → X)) := by
    intro n
    have : CompactSpace (compactCovering X n) :=
      isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
    exact (Continuous.isClosedEmbedding (hi.comp continuous_subtype_val)
      (hinj.comp Subtype.val_injective)).measurableEmbedding
  have hm : MeasurableEmbedding i := by
    refine ⟨hinj, hi.measurable, ?_⟩
    intro s hs
    have : i '' s = ⋃ n, (i ∘ (Subtype.val : compactCovering X n → X)) ''
        ((Subtype.val : compactCovering X n → X) ⁻¹' s) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Function.comp_apply, Set.mem_preimage,
        Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((iUnion_compactCovering X).symm ▸ Set.mem_univ x)
        exact ⟨n, x, hn, hx, rfl⟩
      · rintro ⟨n, x, _, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [this]
    exact MeasurableSet.iUnion fun n =>
      (hK n).measurableSet_image' (measurable_subtype_coe hs)
  exact ⟨hm, hm.equivRange, fun x => by rw [hm.equivRange_apply]⟩

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := OMA.W254.aux
