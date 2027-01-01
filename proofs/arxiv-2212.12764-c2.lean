import OMAStatements.S_arxiv_2212_12764_c2
import Mathlib

namespace SQK
open OMA.S_arxiv_2212_12764_c2 Classical

theorem small {V : Type} [Fintype V] (D : V → V → Prop) (hs : SourceFree D)
    (K : Finset V) (hK : IsKernel D K) :
    ∃ Q : Finset V, Q ⊆ K ∧ IsQuasiKernel D Q ∧ Q.card ≤ K.card ∧
      Q.card ≤ Fintype.card V - K.card ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨hi, hd⟩ := hK
  have hg : ∀ v, ∃ k, v ∉ K → k ∈ K ∧ D k v := by
    intro v
    rcases hd v with h | ⟨k, hk, hkv⟩
    · exact ⟨v, fun h' => absurd h h'⟩
    · exact ⟨k, fun _ => ⟨hk, hkv⟩⟩
  choose g hg using hg
  have hsub : Kᶜ.image g ⊆ K := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact (hg v (Finset.mem_compl.1 hv)).1
  have h1 : (Kᶜ.image g).card ≤ K.card := Finset.card_le_card hsub
  have h2 : (Kᶜ.image g).card ≤ Fintype.card V - K.card := by
    rw [← Finset.card_compl]; exact Finset.card_image_le
  have h3 : K.card ≤ Fintype.card V := Finset.card_le_univ K
  refine ⟨Kᶜ.image g, hsub, ⟨fun u hu v hv => hi u (hsub hu) v (hsub hv), ?_⟩, h1, h2, by omega⟩
  have hout : ∀ v, v ∉ K → ∃ q ∈ Kᶜ.image g, D q v := fun v hv =>
    ⟨g v, Finset.mem_image_of_mem g (Finset.mem_compl.2 hv), (hg v hv).2⟩
  intro v
  by_cases hv : v ∈ K
  · obtain ⟨w, hw⟩ := hs v
    have hwK : w ∉ K := fun h => hi w h v hv hw
    obtain ⟨q, hq, hqw⟩ := hout w hwK
    exact Or.inr (Or.inr ⟨q, hq, w, hqw, hw⟩)
  · exact Or.inr (Or.inl (hout v hv))

/-- Kernel of the subgraph induced on `S`. -/
theorem bip {V : Type} (D : V → V → Prop) (hl : ∀ v, ¬ D v v)
    (f : V → Bool) (hf : ∀ u v, D u v → f u ≠ f v) (n : ℕ) :
    ∀ S : Finset V, S.card = n → ∃ K ⊆ S, Independent D K ∧ ∀ v ∈ S, v ∈ K ∨ ∃ k ∈ K, D k v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    by_cases h : ∃ v ∈ S, ∀ u ∈ S, ¬ D u v
    · obtain ⟨v, hv, hsrc⟩ := h
      set T := S.filter (fun u => u ≠ v ∧ ¬ D v u) with hT
      have hlt : T.card < n := by
        rw [← hS]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : v ∈ T := by rw [h]; exact hv
        simp [hT] at this
      obtain ⟨K, hKT, hi, hd⟩ := ih _ hlt T rfl
      have hKT' : ∀ u ∈ K, u ∈ S ∧ u ≠ v ∧ ¬ D v u := fun u hu => by
        simpa [hT] using hKT hu
      refine ⟨insert v K, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hv
        · exact (hKT' u hu).1
      · intro a ha b hb
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact hl _
        · exact (hKT' b hb').2.2
        · exact hsrc a (hKT' a ha').1
        · exact hi a ha' b hb'
      · intro u hu
        by_cases huv : u = v
        · exact Or.inl (by simp [huv])
        by_cases hD : D v u
        · exact Or.inr ⟨v, by simp, hD⟩
        rcases hd u (by simp [hT, hu, huv, hD]) with h | ⟨k, hk, hku⟩
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr ⟨k, Finset.mem_insert_of_mem hk, hku⟩
    · push Not at h
      refine ⟨S.filter (fun v => f v = true), Finset.filter_subset _ _, ?_, ?_⟩
      · intro a ha b hb hab
        exact hf a b hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
      · intro v hv
        by_cases hfv : f v = true
        · exact Or.inl (Finset.mem_filter.2 ⟨hv, hfv⟩)
        · obtain ⟨u, hu, huv⟩ := h v hv
          refine Or.inr ⟨u, Finset.mem_filter.2 ⟨hu, ?_⟩, huv⟩
          have := hf u v huv
          cases h1 : f u <;> cases h2 : f v <;> simp_all

end SQK

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12764_c2.main := by
  intro V _ D hl hs
  refine ⟨fun K hK => SQK.small D hs K hK, fun f hf => ?_⟩
  obtain ⟨K, -, hi, hd⟩ := SQK.bip D hl f hf _ Finset.univ rfl
  have hK : OMA.S_arxiv_2212_12764_c2.IsKernel D K := ⟨hi, fun v => hd v (Finset.mem_univ v)⟩
  obtain ⟨Q, -, hQ, -, -, h⟩ := SQK.small D hs K hK
  exact ⟨⟨K, hK⟩, Q, hQ, h⟩
