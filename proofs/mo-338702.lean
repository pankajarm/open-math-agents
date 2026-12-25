import OMAStatements.S_mo_338702
import Mathlib
namespace OMA_H_O
open OMA.S_mo_338702

theorem resp_short {Φ : Type} (bad : Φ → List ℕ → Set ℕ) (F : Finset Φ) (s s' : List ℕ)
    (h : s' <+: s) : Respects bad F s s' := by
  intro f _ t n h1 h2
  have a := h.length_le
  have b := h1.length_le
  have c := h2.length_le
  simp at c
  omega

theorem resp_trans {Φ : Type} (bad : Φ → List ℕ → Set ℕ) (F G : Finset Φ) (a b c : List ℕ)
    (hFG : F ⊆ G) (hbc : b <+: c)
    (h1 : Respects bad F a b) (h2 : Respects bad G b c) : Respects bad F a c := by
  intro f hf t n h3 h4
  rcases List.prefix_or_prefix_of_prefix h4 hbc with h | h
  · exact h1 f hf t n h3 h
  · rcases List.prefix_concat_iff.1 h with h | h
    · exact h1 f hf t n h3 (h ▸ List.prefix_refl _)
    · exact h2 f (hFG hf) t n h h4

theorem small {U I : Set (Set ℕ)} (hS : Sizes U I) {Φ : Type} (bad : Φ → List ℕ → Set ℕ)
    (hb : ∀ f t, bad f t ∈ I) (F : Finset Φ) (t : List ℕ) : {n | ∃ f ∈ F, n ∈ bad f t} ∈ I := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hS.empty_small
  | insert a s ha ih =>
    have h := hS.union_small _ (hb a t) _ ih
    convert h using 1
    ext n
    simp

def cut {U I : Set (Set ℕ)} (hS : Sizes U I) {Φ : Type} (bad : Φ → List ℕ → Set ℕ)
    (hb : ∀ f t, bad f t ∈ I) (F : Finset Φ) (p : STree U) : STree U where
  nodes := {t | t ∈ p.nodes ∧ Respects bad F p.stem t}
  stem := p.stem
  stem_mem := ⟨p.stem_mem, resp_short _ _ _ _ (List.prefix_refl _)⟩
  closed := fun t ht s hs => ⟨p.closed t ht.1 s hs,
    fun f hf u n h1 h2 => ht.2 f hf u n h1 (h2.trans hs)⟩
  comparable := fun t ht => p.comparable t ht.1
  large := by
    intro t ht hst
    have h := hS.diff_large _ (p.large t ht.1 hst) _ (small hS bad hb F t)
    convert h using 1
    ext n
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨f, hf, hn⟩
      exact h2 f hf t n hst (List.prefix_refl _) hn
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro f hf u m h3 h4 h5
      rcases List.prefix_concat_iff.1 h4 with h | h
      · obtain ⟨rfl, h7⟩ := List.append_inj' h rfl
        simp at h7
        subst h7
        exact h2 ⟨f, hf, h5⟩
      · exact ht.2 f hf u m h3 h h5

theorem part1 (U I : Set (Set ℕ)) (hS : Sizes U I) (Φ : Type) (bad : Φ → List ℕ → Set ℕ)
    (hb : ∀ f t, bad f t ∈ I) (p : STree U) (F : Finset Φ) : ∃ q : STree U, q.le p ∧ q.stem = p.stem ∧
        SepLe (pairLe bad) (q, ∅) (p, F) ∧
        ∀ x, Branch q x → ∀ f ∈ F, ∀ k, p.stem.length ≤ k →
          x k ∉ bad f (List.ofFn fun i : Fin k => x i) := by
  classical
  refine ⟨cut hS bad hb F p, ⟨fun t ht => ht.1, List.prefix_refl _⟩, rfl, ?_, ?_⟩
  · rintro ⟨r, H⟩ ⟨⟨h1, h2⟩, -, -⟩
    refine ⟨(r, H ∪ F), ⟨⟨subset_rfl, List.prefix_refl _⟩, Finset.subset_union_left,
      resp_short _ _ _ _ (List.prefix_refl _)⟩,
      ⟨fun t ht => (h1 ht).1, h2⟩, Finset.subset_union_right, (h1 r.stem_mem).2⟩
  · intro x hx f hf k hk
    have h1 := (hx (k+1)).2
    have h2 : p.stem <+: List.ofFn (fun i : Fin k => x i) := by
      rcases p.comparable _ (hx k).1 with h | h
      · rw [h.eq_of_length_le (by simpa using hk)]
      · exact h
    refine h1 f hf _ (x k) h2 ?_
    rw [List.ofFn_succ']
    simp
end OMA_H_O

open OMA.S_mo_338702 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_338702.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U I hS Φ bad hb
    refine ⟨⟨?_, ?_⟩, ?_, ?_, part1 U I hS Φ bad hb⟩
    · intro c
      exact ⟨⟨subset_rfl, List.prefix_refl _⟩, subset_rfl, resp_short _ _ _ _ (List.prefix_refl _)⟩
    · rintro c d e ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩
      exact ⟨⟨a1.trans b1, b2.trans a2⟩, b3.trans a3, resp_trans bad _ _ _ _ _ b3 a2 b4 a4⟩
    · intro p q
      exact ⟨fun h => ⟨h, subset_rfl, fun f hf => by simp at hf⟩, fun h => h.1⟩
    · rintro p q ⟨c, h1, h2⟩
      exact ⟨c.1, h1.1, h2.1⟩
  · exact ⟨Set.finite_empty, fun A hA B hB => Set.Finite.union hA hB,
      fun A hA B hB => Set.Infinite.diff hA hB⟩
  · intro f t
    exact Set.finite_lt_nat _
  · intro f t
    exact Set.finite_singleton _
  · intro G
    refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
    · intro A hA B hB
      show (A ∪ B)ᶜ ∈ G
      rw [Set.compl_union]
      exact Filter.inter_mem hA hB
    · intro A hA B hB
      exact Filter.inter_mem hA hB
    · intro A hA
      simpa using hA
  · intro J a
    refine ⟨⟨∅, by simp⟩, ?_, ?_⟩
    · rintro A ⟨s, hs⟩ B ⟨t, ht⟩
      refine ⟨s ∪ t, (hs.union ht).subset ?_⟩
      intro n hn
      simp only [Set.mem_diff, Set.mem_union, Set.mem_iUnion, Finset.mem_union] at hn ⊢
      grind
    · rintro A hA B ⟨t, ht⟩ ⟨s, hs⟩
      refine hA ⟨s ∪ t, (hs.union ht).subset ?_⟩
      intro n hn
      simp only [Set.mem_diff, Set.mem_union, Set.mem_iUnion, Finset.mem_union] at hn ⊢
      grind
  · intro Φ bad f hne s s' h
    obtain ⟨d, h1, h2⟩ := h (s', ∅) ⟨List.prefix_refl _, subset_rfl, fun f hf => by simp at hf⟩
    obtain ⟨n, hn⟩ := hne d.1
    obtain ⟨e, h3, h4⟩ := h (d.1 ++ [n], ∅)
      ⟨h1.1.trans (List.prefix_append _ _), subset_rfl, fun f hf => by simp at hf⟩
    exact h4.2.2 f (by simp) d.1 n h2.1 h3.1 hn
