import OMAStatements.S_mo_460020
import Mathlib

open OMA.S_mo_460020 Set in

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f inst
  have tin : ∀ x (hx : x ∈ D), totalize D f x = some (f ⟨x, hx⟩) := by
    intro x hx; simp [totalize, hx]
  have tout : ∀ x, x ∉ D → totalize D f x = none := by
    intro x hx; simp [totalize, hx]
  -- preimage of a set avoiding none
  have pre : ∀ U : Set (Option Y), none ∉ U →
      totalize D f ⁻¹' U = Subtype.val '' (f ⁻¹' (Option.some ⁻¹' U)) := by
    intro U hU
    ext x
    constructor
    · intro hx
      by_cases hD : x ∈ D
      · refine ⟨⟨x, hD⟩, ?_, rfl⟩
        simp only [mem_preimage] at hx ⊢
        rwa [tin x hD] at hx
      · exfalso; simp only [mem_preimage] at hx; rw [tout x hD] at hx; exact hU hx
    · rintro ⟨⟨y, hy⟩, h, rfl⟩
      simp only [mem_preimage] at h ⊢
      rw [tin y hy]; exact h
  refine ⟨⟨fun hc => ?_, fun ⟨hD, hf⟩ => ?_⟩, ?_⟩
  · have hD : IsOpen D := by
      have ho : IsOpen (range (Option.some : Y → Option Y)) := by
        refine ⟨?_, ?_⟩
        · have : Option.some ⁻¹' range (Option.some : Y → Option Y) = univ := by
            ext y; simp
          show IsOpen (Option.some ⁻¹' range (Option.some : Y → Option Y))
          rw [this]; exact isOpen_univ
        · intro h; simp at h
      have := ho.preimage hc
      convert this using 1
      ext x
      by_cases hx : x ∈ D
      · simp [tin x hx, hx]
      · simp [tout x hx, hx]
    refine ⟨hD, ?_⟩
    rw [continuous_def]
    intro V hV
    have hU : IsOpen (Option.some '' V : Set (Option Y)) := by
      refine ⟨?_, ?_⟩
      · show IsOpen (Option.some ⁻¹' (Option.some '' V))
        rw [preimage_image_eq _ (Option.some_injective _)]; exact hV
      · intro h; simp at h
    have h1 := hU.preimage hc
    rw [pre _ (by simp)] at h1
    rw [preimage_image_eq _ (Option.some_injective _)] at h1
    rw [← preimage_image_eq (f ⁻¹' V) Subtype.val_injective]
    exact h1.preimage continuous_subtype_val
  · rw [continuous_def]
    intro U hU
    by_cases hn : none ∈ U
    · rw [hU.2 hn]; simp
    · rw [pre U hn]
      exact hD.isOpenMap_subtype_val _ (hU.1.preimage hf)
  · intro K _ U hU
    constructor
    · intro h
      by_cases hn : none ∈ U
      · exact Or.inl (hU.2 hn)
      · right
        intro x hx
        by_cases hD : x ∈ D
        · refine ⟨hD, ?_⟩
          have := h ⟨x, hx, rfl⟩
          rw [tin x hD] at this; exact this
        · exfalso; have := h ⟨x, hx, rfl⟩; rw [tout x hD] at this; exact hn this
    · rintro (h | h)
      · rw [h]; exact subset_univ _
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hD, hf⟩ := h x hx
        rw [tin x hD]; exact hf
