import OMAStatements.S_mo_201313
import Mathlib

namespace OMA_H_S
open OMA.S_mo_201313 TopologicalSpace

theorem og : OpenGraph Code Edge := by
  refine ⟨?_, fun x h => ?_, fun x y h => ?_⟩
  · have : {p : Code × Code | Edge p.1 p.2} = {p : Code × Code | p.1 ≠ p.2} ∩
        ⋃ n, ((fun p : Code × Code => (p.1 n, p.2 n)) ⁻¹'
          {q | (q.1.1 = true ∧ q.2.2.1 = true) ∨ (q.2.1 = true ∧ q.1.2.1 = true)}) := by
      ext p
      simp [Edge]
    rw [this]
    refine (isOpen_ne_fun continuous_fst continuous_snd).inter (isOpen_iUnion fun n => ?_)
    exact (isOpen_discrete _).preimage
      (((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd))
  · exact h.1 rfl
  · obtain ⟨hne, n, hn⟩ := h
    exact ⟨hne.symm, n, hn.symm⟩

theorem emb (X : Type) [TopologicalSpace X] [T1Space X] [SecondCountableTopology X]
    (R : X → X → Prop) (hR : OpenGraph X R) :
    ∃ f : X → Code, Function.Injective f ∧ ∀ x y, Edge (f x) (f y) ↔ R x y := by
  classical
  obtain ⟨ho, hirr, hsym⟩ := hR
  let s : Set (Set X) := insert ∅ (countableBasis X)
  have hs : s.Countable := (countable_countableBasis X).insert _
  have hne : (s ×ˢ s).Nonempty := ⟨(∅, ∅), Set.mem_insert _ _, Set.mem_insert _ _⟩
  obtain ⟨e, he⟩ := (hs.prod hs).exists_eq_range hne
  let P : ℕ → Prop := fun n => ∀ a ∈ (e n).1, ∀ b ∈ (e n).2, R a b
  let f : X → Code := fun x n =>
    (decide (x ∈ (e n).1 ∧ P n), decide (x ∈ (e n).2 ∧ P n), decide (x ∈ (e n).1))
  have inj : Function.Injective f := by
    intro x y h
    by_contra hxy
    obtain ⟨B, hB, hxB, hBy⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ ({y}ᶜ : Set X) from hxy) isOpen_compl_singleton
    have : (B, (∅ : Set X)) ∈ Set.range e := by
      rw [← he]; exact ⟨Set.mem_insert_of_mem _ hB, Set.mem_insert _ _⟩
    obtain ⟨n, hn⟩ := this
    have h3 := congrArg (fun c : Code => (c n).2.2) h
    simp only [f, hn, decide_eq_decide] at h3
    exact hBy (h3.1 hxB) rfl
  refine ⟨f, inj, fun x y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨_, n, h | h⟩
    · simp only [f, decide_eq_true_eq] at h
      exact h.1.2 x h.1.1 y h.2.1
    · simp only [f, decide_eq_true_eq] at h
      exact hsym _ _ (h.1.2 y h.1.1 x h.2.1)
  · have hxy : x ≠ y := fun h' => hirr y (h' ▸ h)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 ho x y h
    obtain ⟨U, hU, hxU, hUu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxu hu
    obtain ⟨V, hV, hyV, hVv⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hyv hv
    have : (U, V) ∈ Set.range e := by
      rw [← he]; exact ⟨Set.mem_insert_of_mem _ hU, Set.mem_insert_of_mem _ hV⟩
    obtain ⟨n, hn⟩ := this
    have hP : P n := by
      intro a ha b hb
      rw [hn] at ha hb
      exact huv (Set.mk_mem_prod (hUu ha) (hVv hb))
    refine ⟨fun h' => hxy (inj h'), n, Or.inl ?_⟩
    simp only [f, decide_eq_true_eq]
    rw [hn]
    exact ⟨⟨hxU, hP⟩, hyV, hP⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_201313.main := by
  refine ⟨OMA_H_S.og, fun X _ _ _ R hR => OMA_H_S.emb X R hR, fun I => ⟨?_, ?_⟩⟩
  · intro h X _ _ _ R hR g hg
    obtain ⟨f, hf, hfR⟩ := OMA_H_S.emb X R hR
    obtain ⟨k, hk, c, hc⟩ := h (f ∘ g) (hf.comp hg)
    exact ⟨k, hk, c, fun i j hij => (hfR _ _).symm.trans (hc i j hij)⟩
  · intro h
    exact h OMA.S_mo_201313.Code OMA.S_mo_201313.Edge OMA_H_S.og
