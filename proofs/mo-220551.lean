import OMAStatements.S_mo_220551
import Mathlib

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_220551.main := by
  intro R κ lam U hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ δ h hγ hδ
    refine ⟨hδ, fun A β hβ hA => ?_⟩
    obtain ⟨g, hg, hA'⟩ := h.2 A β hβ hA
    exact ⟨g, lt_of_lt_of_le hg hγ, hA'⟩
  · intro η hη γ hγ
    constructor
    · intro h
      refine ⟨hγ.trans hη.1, fun A β hβ hA => ?_⟩
      obtain ⟨g, hg, hA'⟩ := hη.2 A β hβ hA
      exact h.2 A g hg hA'
    · intro h
      exact ⟨hγ, fun A β hβ hA => h.2 A β (hβ.trans hη.1) hA⟩
  · intro hc
    classical
    have h1 : (1 : Cardinal) ≤ #(Set R.S) := Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero _)
    have h2 : 1 < lam.cof := lt_of_le_of_lt h1 hc
    have hsucc : ∀ b < lam, Order.succ b < lam := by
      intro b hb
      refine lt_of_le_of_ne (Order.succ_le_of_lt hb) (fun h => ?_)
      rw [← h, Order.succ_eq_add_one, Ordinal.cof_add_one] at h2
      exact lt_irrefl _ h2
    let f : Set R.S → Ordinal.{0} := fun A =>
      if h : ∃ β, β < lam ∧ A ∈ U β then Order.succ (Classical.choose h) else 0
    have hpos : 0 < lam := by
      rcases eq_or_ne lam 0 with h | h
      · rw [h, Ordinal.cof_zero] at h2
        exact absurd h2 (by simp)
      · exact pos_iff_ne_zero.2 h
    have hf : ∀ A, f A < lam := by
      intro A
      simp only [f]
      split
      · rename_i h
        exact hsucc _ (Classical.choose_spec h).1
      · exact hpos
    have hs : iSup f < lam := Ordinal.iSup_lt_of_lt_cof hc hf
    refine ⟨iSup f, hs, fun δ hδ hδl => ⟨hδl, fun A β hβ hA => ?_⟩⟩
    have h : ∃ β, β < lam ∧ A ∈ U β := ⟨β, hβ, hA⟩
    refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).2⟩
    have : f A ≤ iSup f := Ordinal.le_iSup f A
    have e : f A = Order.succ (Classical.choose h) := dif_pos h
    rw [e] at this
    exact lt_of_lt_of_le (Order.lt_succ _) (this.trans hδ)
  · intro η hη
    have key : ∀ A, OMA.S_mo_220551.Meas U η A ↔ OMA.S_mo_220551.Meas U lam A := by
      intro A
      constructor
      · intro h β hβ
        by_contra hn
        obtain ⟨g, hg, hA⟩ := hη.2 Aᶜ β hβ (Ultrafilter.compl_mem_iff_notMem.2 hn)
        exact Ultrafilter.compl_mem_iff_notMem.1 hA (h g hg)
      · intro h β hβ
        exact h β (hβ.trans hη.1)
    exact ⟨{ toFun := fun p => ⟨p.lower, p.top, p.sorted, p.meas, (key _).1 p.meas_top⟩
             invFun := fun p => ⟨p.lower, p.top, p.sorted, p.meas, (key _).2 p.meas_top⟩
             left_inv := fun p => rfl
             right_inv := fun p => rfl }, fun p => ⟨rfl, rfl⟩, fun p q => Iff.rfl⟩
  · intro A hA p
    refine ⟨⟨p.lower, p.top ∩ A, p.sorted, p.meas,
      fun β hβ => Filter.inter_mem (p.meas_top β hβ) (hA β hβ)⟩, ?_, rfl, ?_⟩
    · refine ⟨fun b hb => ⟨b.2, subset_rfl, hb⟩, Set.inter_subset_left, fun a ha h => ?_⟩
      exact absurd rfl (h a ha)
    · intro r hr a ha hab
      rcases hr.2.2 a ha (fun b hb h => (hab b hb).ne (by rw [h])) with ⟨b, hb, h, _⟩ | ⟨_, h, _⟩
      · exact absurd h (not_lt_of_gt (hab b hb))
      · exact h.2
  · intro A hA p ξ hξ
    obtain ⟨β, hβ, hn⟩ : ∃ β < lam, A ∉ U β := by
      by_contra h
      exact hA (fun β hβ => by_contra fun hn => h ⟨β, hβ, hn⟩)
    have hM : ∀ l : List (R.S × Set R.S), ∃ M < κ, ξ ≤ M ∧ ∀ b ∈ l, R.ord b.1 ≤ M := by
      intro l
      induction l with
      | nil => exact ⟨ξ, hξ, le_rfl, by simp⟩
      | cons x l ih =>
        obtain ⟨M, h1, h2, h3⟩ := ih
        refine ⟨max (R.ord x.1) M, max_lt (hU.bdd _) h1, h2.trans (le_max_right _ _), ?_⟩
        intro b hb
        rcases List.mem_cons.1 hb with h | h
        · rw [h]; exact le_max_left _ _
        · exact (h3 b h).trans (le_max_right _ _)
    obtain ⟨M, hMκ, hξM, hb⟩ := hM p.lower
    have htop : OMA.S_mo_220551.Meas U β p.top := fun g hg => p.meas_top g (hg.trans hβ)
    have hbig := Filter.inter_mem (Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.2 hn)
      (hU.coh β hβ _ htop)) (Filter.inter_mem (p.meas_top β hβ) (hU.large β hβ M hMκ))
    obtain ⟨s, ⟨hsA, hsm⟩, hst, hsM⟩ := Ultrafilter.nonempty_of_mem hbig
    have hlt : ∀ b ∈ p.lower, R.ord b.1 < R.ord s := fun b h => lt_of_le_of_lt (hb b h) hsM
    refine ⟨⟨p.lower ++ [(s, p.top)], p.top, ?_, ?_, p.meas_top⟩, ?_, (s, p.top), by simp,
      lt_of_le_of_lt hξM hsM, hsA⟩
    · refine List.pairwise_append.2 ⟨p.sorted, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
      rw [List.mem_singleton.1 hb']
      exact hlt a ha
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact p.meas a h
      · rw [List.mem_singleton.1 h]; exact hsm
    · refine ⟨fun b h => ⟨b.2, subset_rfl, List.mem_append_left _ h⟩, subset_rfl, fun a ha h => ?_⟩
      rcases List.mem_append.1 ha with h' | h'
      · exact absurd rfl (h a h')
      · rw [List.mem_singleton.1 h']
        exact Or.inr ⟨fun c hc => not_lt_of_gt (hlt c hc), hst, subset_rfl⟩
