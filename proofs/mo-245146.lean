import OMAStatements.S_mo_245146
import Mathlib
-- Credit: @pankajarm

namespace OMA.X234W1.P245146

theorem cover {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (L : AddSubgroup V) (hL : IsOpen (L : Set V)) (C : Set V) (hC : IsCompact C) :
    ∃ T : Finset V, (∀ c ∈ T, c ∈ C) ∧ ∀ y ∈ C, ∃ c ∈ T, y - c ∈ L := by
  obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover (fun c => (fun y => y - c) ⁻¹' (L : Set V))
    (by
      intro c _
      apply (hL.preimage (continuous_id.sub continuous_const)).mem_nhds
      simp [L.zero_mem])
  refine ⟨t, ht, fun y hy => ?_⟩
  have := hcov hy
  simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at this
  obtain ⟨c, hc, h⟩ := this
  exact ⟨c, hc, h⟩

end OMA.X234W1.P245146

theorem OMA.solution : type_of% @OMA.S_mo_245146.main := by
  intro G R V _ _ _ _ _ _ _ _ ρ h1 hmul hcont L hLfg hLo
  classical
  obtain ⟨S, hS⟩ := hLfg
  have hcov : ∀ s : V, ∃ T : Finset V, (∀ c ∈ T, ∃ g, ρ g s = c) ∧
      ∀ g, ∃ c ∈ T, ρ g s - c ∈ L := by
    intro s
    obtain ⟨T, hT, hTc⟩ := OMA.X234W1.P245146.cover L.toAddSubgroup hLo
      (Set.range fun g => ρ g s) (isCompact_range (hcont s))
    exact ⟨T, fun c hc => hT c hc, fun g => hTc _ ⟨g, rfl⟩⟩
  choose T hT hTc using hcov
  let K : Finset V := S.biUnion T
  let O : Set V := {y | ∃ g, ∃ x ∈ L, ρ g x = y}
  let M : Submodule R V := Submodule.span R O
  have hLM : L ≤ M := fun x hx => Submodule.subset_span ⟨1, x, hx, h1 x⟩
  have hKM : Submodule.span R (K : Set V) ≤ M := by
    rw [Submodule.span_le]
    intro c hc
    simp only [K, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hc
    obtain ⟨s, hs, hc⟩ := hc
    obtain ⟨g, hg⟩ := hT s c hc
    have hsL : s ∈ L := hS ▸ Submodule.subset_span hs
    exact Submodule.subset_span ⟨g, s, hsL, hg⟩
  have hML : M ≤ L ⊔ Submodule.span R (K : Set V) := by
    rw [Submodule.span_le]
    rintro y ⟨g, x, hx, rfl⟩
    have : Submodule.span R (S : Set V) ≤
        (L ⊔ Submodule.span R (K : Set V)).comap (ρ g) := by
      rw [Submodule.span_le]
      intro s hs
      obtain ⟨c, hc, hcL⟩ := hTc s g
      have hcK : c ∈ Submodule.span R (K : Set V) := by
        apply Submodule.subset_span
        simp only [K, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
        exact ⟨s, hs, hc⟩
      show ρ g s ∈ L ⊔ Submodule.span R (K : Set V)
      have : ρ g s = (ρ g s - c) + c := by abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hcL) (Submodule.mem_sup_right hcK)
    exact this (hS ▸ hx)
  have hMeq : M = L ⊔ Submodule.span R (K : Set V) := le_antisymm hML (sup_le hLM hKM)
  have hinv : ∀ h, ∀ x ∈ M, ρ h x ∈ M := by
    intro h
    have : M ≤ M.comap (ρ h) := by
      rw [Submodule.span_le]
      rintro y ⟨g, x, hx, rfl⟩
      show ρ h (ρ g x) ∈ M
      rw [← hmul]
      exact Submodule.subset_span ⟨h * g, x, hx, rfl⟩
    exact fun x hx => this hx
  refine ⟨M, hLM, ?_, Submodule.isOpen_mono hLM hLo, ?_⟩
  · rw [hMeq]
    exact Submodule.FG.sup ⟨S, hS⟩ (Submodule.fg_span (K.finite_toSet))
  · intro g x
    constructor
    · intro hx
      have := hinv g⁻¹ _ hx
      rwa [← hmul, inv_mul_cancel, h1] at this
    · exact hinv g x
