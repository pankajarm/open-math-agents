import OMAStatements.S_mo_133310
import Mathlib

open OMA.S_mo_133310 in
theorem OMA.solution : type_of% @OMA.S_mo_133310.main := by
  intro p _ A r
  constructor
  · rintro ⟨B, C, hB, hC, hd⟩
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hCne
    set T := sums B C with hT
    have memT : ∀ b ∈ B, ∀ c ∈ C, b + c ∈ T := by
      intro b hb c hc
      exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_product.mpr ⟨hb, hc⟩, rfl⟩
    set E := T \ A with hE
    set B' := B.image (fun x => x + c0) with hB'
    set C' := C.image (fun x => x - c0) with hC'
    have hTS : T ⊆ A ∪ E := by
      intro x hx
      by_cases h : x ∈ A
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hcardB' : B'.card = B.card :=
      Finset.card_image_of_injective _ (add_left_injective c0)
    have hcardC' : C'.card = C.card :=
      Finset.card_image_of_injective _ (sub_left_injective)
    have hC'sub : C' ⊆ centers B' (A ∪ E) := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      simp only [centers, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b' hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      apply hTS
      have : b + c0 + (c - c0) = b + c := by ring
      rw [this]
      exact memT b hb c hc
    have hTsub : T ⊆ sums B' (centers B' (A ∪ E)) := by
      intro x hx
      obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
      refine Finset.mem_image.mpr ⟨(b + c0, c - c0), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      · exact hC'sub (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
      · show b + c0 + (c - c0) = b + c
        ring
    have hd' : E.card + (A \ T).card ≤ r := hd
    refine ⟨E, ?_, ?_, B', ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      have := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, this.2⟩
    · omega
    · rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      apply hTS
      exact memT b hb c0 hc0
    · omega
    · have := Finset.card_le_card hC'sub
      omega
    · have : (A \ sums B' (centers B' (A ∪ E))).card ≤ (A \ T).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_refl _) hTsub)
      omega
  · rintro ⟨E, hE, hEr, B, hBS, hB, hcent, hle⟩
    refine ⟨B, centers B (A ∪ E), hB, hcent, ?_⟩
    have hsub : sums B (centers B (A ∪ E)) \ A ⊆ E := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
      simp only [centers, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have := hc b hb
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hx2
      · exact h
    have := Finset.card_le_card hsub
    unfold distance
    omega
