import OMAStatements.S_mo_356597
import Mathlib

namespace OMA_H_S

open Cardinal OMA.S_mo_356597

universe u

variable {X : Type u}

lemma maxanti (I S : Set (Set X)) : ∃ M ⊆ S, (∀ A ∈ M, ∀ C ∈ M, A ≠ C → A ∩ C ∈ I) ∧
    ∀ E ∈ S, (∀ A ∈ M, E ∩ A ∈ I ∧ A ∩ E ∈ I) → E ∈ M := by
  obtain ⟨M, hM⟩ := zorn_subset {M : Set (Set X) | M ⊆ S ∧ ∀ A ∈ M, ∀ C ∈ M, A ≠ C → A ∩ C ∈ I} (by
    intro ch hch hc
    refine ⟨⋃₀ ch, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs => (hch hs).1
    · rintro A ⟨s, hs, hA⟩ C ⟨t, ht, hC⟩ hne
      rcases hc.total hs ht with h | h
      · exact (hch ht).2 A (h hA) C hC hne
      · exact (hch hs).2 A hA C (h hC) hne)
  refine ⟨M, hM.prop.1, hM.prop.2, fun E hE h => ?_⟩
  have h2 : insert E M ∈ {M : Set (Set X) | M ⊆ S ∧ ∀ A ∈ M, ∀ C ∈ M, A ≠ C → A ∩ C ∈ I} := by
    refine ⟨Set.insert_subset hE hM.prop.1, ?_⟩
    intro A hA C hC hne
    rcases hA with rfl | hA <;> rcases hC with rfl | hC
    · exact absurd rfl hne
    · exact (h C hC).1
    · exact (h A hA).2
    · exact hM.prop.2 A hA C hC hne
  exact hM.le_of_ge h2 (Set.subset_insert E M) (Set.mem_insert E M)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_356597.main := by
  intro X c l B hc hcl hB
  have hw : Cardinal.aleph0 < l := lt_of_le_of_lt hc.aleph0_le hcl
  have h0 : (∅ : Set X) ∈ B := by
    have := hB.union ∅ (Set.empty_subset _) (by
      rw [Cardinal.mk_emptyCollection]; exact lt_trans Cardinal.aleph0_pos hw)
    simpa using this
  have hun : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B := by
    intro A hA C hC
    have := hB.union {A, C} (by
      intro z hz; rcases hz with rfl | rfl <;> assumption)
      (lt_trans (Set.Finite.lt_aleph0 (by simp)) hw)
    simpa using this
  have hin : ∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B := by
    intro A hA C hC
    have := hB.compl _ (hun _ (hB.compl A hA) _ (hB.compl C hC))
    simpa [Set.compl_union] using this
  have P1 : ∀ I, OMA.S_mo_356597.IsIdeal l B I → OMA.S_mo_356597.ChainCond c B I →
      ∀ x, OMA.S_mo_356597.IsGeneric B I x ↔ ∀ A ∈ I, x ∉ A := by
    intro I hI hcc x
    constructor
    · intro h A hA hx
      exact h.1 A (hI.sub hA) hx hA
    · intro h
      refine ⟨fun A _ hx hAI => h A hAI hx, ?_, ?_, ?_⟩
      · intro A _ C _ hx hAC
        by_contra hxC
        exact h _ hAC ⟨hx, hxC⟩
      · intro A hA C hC hxA hxC
        exact ⟨hin A hA C hC, fun hi => h _ hi ⟨hxA, hxC⟩⟩
      · intro D hD
        obtain ⟨M, hMD, hMa, hMm⟩ := OMA_H_S.maxanti I D
        have hMB : M ⊆ B \ I := hMD.trans hD.1
        have hMc : Cardinal.mk M < c := hcc M hMB hMa
        have hU : ⋃₀ M ∈ B := hB.union M (fun z hz => (hMB hz).1) (hMc.trans hcl)
        have hUc : (⋃₀ M)ᶜ ∈ I := by
          by_contra hn
          obtain ⟨C, hCD, hCA⟩ := hD.2 _ ⟨hB.compl _ hU, hn⟩
          rw [Set.sdiff_eq, compl_compl] at hCA
          have hCB := (hD.1 hCD).1
          have hCM : C ∈ M := by
            refine hMm C hCD (fun A hA => ?_)
            have hAB := (hMB hA).1
            have h1 : C ∩ A ∈ I := hI.down _ hCA _ (hin C hCB A hAB)
              (Set.inter_subset_inter_right C (Set.subset_sUnion_of_mem hA))
            exact ⟨h1, by rwa [Set.inter_comm]⟩
          have : C ∩ ⋃₀ M = C := Set.inter_eq_left.2 (Set.subset_sUnion_of_mem hCM)
          rw [this] at hCA
          exact (hD.1 hCD).2 hCA
        have hx : x ∈ ⋃₀ M := by
          by_contra hx
          exact h _ hUc hx
        obtain ⟨A, hA, hxA⟩ := hx
        exact ⟨A, hMD hA, hxA⟩
  refine ⟨P1, fun Y => ⟨?_, ?_⟩⟩
  · rintro ⟨F, hF⟩
    let I : Set (Set X) := {A | A ∈ B ∧ ∀ y ∈ Y, y ∉ A}
    have hI : OMA.S_mo_356597.IsIdeal l B I := by
      refine ⟨fun A hA => hA.1, fun A hA C hC hCA => ⟨hC, fun y hy h => hA.2 y hy (hCA h)⟩, ?_⟩
      intro W hW hWl
      refine ⟨hB.union W (fun z hz => (hW hz).1) hWl, ?_⟩
      rintro y hy ⟨A, hA, hyA⟩
      exact (hW hA).2 y hy hyA
    have hcc : OMA.S_mo_356597.ChainCond c B I := by
      intro W hW ha
      by_contra hn
      obtain ⟨W', hW', hcard⟩ := Cardinal.le_mk_iff_exists_subset.1 (not_lt.1 hn)
      have hW'B : W' ⊆ B := fun z hz => (hW (hW' hz)).1
      obtain ⟨hFs, hFc, hFY⟩ := hF W' hW'B (hcard ▸ hcl)
      have : ¬ W' ⊆ F W' := by
        intro h
        have := Cardinal.mk_le_mk_of_subset h
        rw [hcard] at this
        exact absurd hFc (not_lt.2 this)
      obtain ⟨A, hA, hAF⟩ := Set.not_subset.1 this
      have hAI := (hW (hW' hA)).2
      have : ∃ y ∈ Y, y ∈ A := by
        by_contra h
        exact hAI ⟨hW'B hA, fun y hy hyA => h ⟨y, hy, hyA⟩⟩
      obtain ⟨y, hy, hyA⟩ := this
      obtain ⟨C, hC, hyC⟩ := hFY y hy ⟨A, hA, hyA⟩
      have hne : A ≠ C := fun h => hAF (h ▸ hC)
      exact (ha A (hW' hA) C (hW' (hFs hC)) hne).2 y hy ⟨hyA, hyC⟩
    refine ⟨I, hI, hcc, fun x hx => (P1 I hI hcc x).2 (fun A hA h => hA.2 x hx h)⟩
  · rintro ⟨I, hI, hcc, hgen⟩
    have he : (∅ : Set X) ∈ I := by
      have := hI.union ∅ (Set.empty_subset _) (by
        rw [Cardinal.mk_emptyCollection]; exact lt_trans Cardinal.aleph0_pos hw)
      simpa using this
    have key : ∀ W : Set (Set X), ∃ G : Set (Set X), W ⊆ B → G ⊆ W ∧ Cardinal.mk G < c ∧
        ∀ A ∈ W, A \ ⋃₀ G ∈ I := by
      intro W
      by_cases hW : W ⊆ B
      swap
      · exact ⟨∅, fun h => absurd h hW⟩
      obtain ⟨M, hMS, hMa, hMm⟩ := OMA_H_S.maxanti I {E | E ∈ B \ I ∧ ∃ A ∈ W, E ⊆ A}
      have hMc : Cardinal.mk M < c := hcc M (fun z hz => (hMS hz).1) hMa
      have hch : ∀ E : M, ∃ A ∈ W, (E : Set X) ⊆ A := fun E => (hMS E.2).2
      choose f hfW hfs using hch
      have hGc : Cardinal.mk (Set.range f) < c := lt_of_le_of_lt Cardinal.mk_range_le hMc
      have hGW : Set.range f ⊆ W := by
        rintro _ ⟨E, rfl⟩; exact hfW E
      refine ⟨Set.range f, fun _ => ⟨hGW, hGc, fun A hA => ?_⟩⟩
      have hU : ⋃₀ Set.range f ∈ B := hB.union _ (hGW.trans hW) (hGc.trans hcl)
      by_contra hn
      have hEB : A \ ⋃₀ Set.range f ∈ B := by
        rw [Set.sdiff_eq]; exact hin A (hW hA) _ (hB.compl _ hU)
      have hsub : ∀ C ∈ M, C ⊆ ⋃₀ Set.range f := fun C hC =>
        (hfs ⟨C, hC⟩).trans (Set.subset_sUnion_of_mem ⟨⟨C, hC⟩, rfl⟩)
      have hEM : A \ ⋃₀ Set.range f ∈ M := by
        refine hMm _ ⟨⟨hEB, hn⟩, A, hA, Set.sdiff_subset⟩ (fun C hC => ?_)
        have h1 : (A \ ⋃₀ Set.range f) ∩ C = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy => hy.1.2 (hsub C hC hy.2)
        exact ⟨h1 ▸ he, by rw [Set.inter_comm, h1]; exact he⟩
      have h2 : A \ ⋃₀ Set.range f = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hy.2 (hsub _ hEM hy)
      exact hn (h2 ▸ he)
    choose F hF using key
    refine ⟨F, fun W hW _ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hF W hW
    refine ⟨h1, h2, fun x hx => ?_⟩
    rintro ⟨A, hA, hxA⟩
    by_contra hn
    exact (P1 I hI hcc x).1 (hgen x hx) _ (h3 A hA) ⟨hxA, hn⟩
