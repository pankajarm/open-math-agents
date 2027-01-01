import OMAStatements.S_mo_330895_c2
import Mathlib

namespace Sidon330895

open OMA.S_mo_330895_c2

theorem obstruct (S : Finset ℕ) (hS : IsSidon S) (a : ℕ) (_ha : a ∉ S) (p q r w : ℕ)
    (hp : p = a ∨ p ∈ S) (hq : q = a ∨ q ∈ S) (hr : r = a ∨ r ∈ S) (hw : w = a ∨ w ∈ S)
    (h : p + q = r + w) (hn : ¬ ((p = r ∧ q = w) ∨ (p = w ∧ q = r))) :
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, a + z = x + y) ∨ (∃ x ∈ S, ∃ y ∈ S, a + a = x + y) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr <;>
    rcases hw with hw | hw
  all_goals first
    | exact absurd (hS _ ‹p ∈ S› _ ‹q ∈ S› _ ‹r ∈ S› _ ‹w ∈ S› h) hn
    | (exfalso; apply hn; omega)
    | (refine Or.inl ⟨r, ‹r ∈ S›, w, ‹w ∈ S›, q, ‹q ∈ S›, ?_⟩; omega)
    | (refine Or.inl ⟨r, ‹r ∈ S›, w, ‹w ∈ S›, p, ‹p ∈ S›, ?_⟩; omega)
    | (refine Or.inl ⟨p, ‹p ∈ S›, q, ‹q ∈ S›, w, ‹w ∈ S›, ?_⟩; omega)
    | (refine Or.inl ⟨p, ‹p ∈ S›, q, ‹q ∈ S›, r, ‹r ∈ S›, ?_⟩; omega)
    | (refine Or.inr ⟨r, ‹r ∈ S›, w, ‹w ∈ S›, ?_⟩; omega)
    | (refine Or.inr ⟨p, ‹p ∈ S›, q, ‹q ∈ S›, ?_⟩; omega)

theorem big_sidon (A : Finset ℕ) : ∃ S ⊆ A, IsSidon S ∧
    A.card ≤ S.card + S.card ^ 2 + S.card ^ 3 := by
  classical
  obtain ⟨S, hSP, hmax⟩ := Finset.exists_max_image (A.powerset.filter IsSidon) Finset.card
    ⟨∅, by simp [IsSidon]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hSP
  obtain ⟨hSA, hS⟩ := hSP
  refine ⟨S, hSA, hS, ?_⟩
  set T3 := (S ×ˢ S ×ˢ S).image (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 - x.2.2)
  set T2 := (S ×ˢ S).image (fun x : ℕ × ℕ => (x.1 + x.2) / 2)
  have hsub : A ⊆ S ∪ T2 ∪ T3 := by
    intro a haA
    by_cases haS : a ∈ S
    · simp [haS]
    · have hns : ¬ IsSidon (insert a S) := by
        intro hI
        have := hmax (insert a S) (by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset haA hSA, hI⟩)
        rw [Finset.card_insert_of_notMem haS] at this
        omega
      unfold IsSidon at hns
      push Not at hns
      obtain ⟨p, hp, q, hq, r, hr, w, hw, h, hn1, hn2⟩ := hns
      rw [Finset.mem_insert] at hp hq hr hw
      have hn : ¬ ((p = r ∧ q = w) ∨ (p = w ∧ q = r)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hn1 h1 h2
        · exact hn2 h1 h2
      rcases obstruct S hS a haS p q r w hp hq hr hw h hn with
        ⟨x, hx, y, hy, z, hz, he⟩ | ⟨x, hx, y, hy, he⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(x, y, z), by simp [hx, hy, hz], by simp; omega⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(x, y), by simp [hx, hy], by simp; omega⟩
  calc A.card ≤ (S ∪ T2 ∪ T3).card := Finset.card_le_card hsub
    _ ≤ S.card + T2.card + T3.card := by
        refine (Finset.card_union_le _ _).trans ?_
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ S.card + (S ×ˢ S).card + (S ×ˢ S ×ˢ S).card := by
        gcongr
        · exact Finset.card_image_le
        · exact Finset.card_image_le
    _ = S.card + S.card ^ 2 + S.card ^ 3 := by
        simp only [Finset.card_product]
        ring

end Sidon330895

theorem OMA.solution : type_of% @OMA.S_mo_330895_c2.main := by
  intro n
  obtain ⟨S, hS, hSid, hcard⟩ := Sidon330895.big_sidon (OMA.S_mo_330895_c2.primalityRadii n)
  exact ⟨S, hS, hSid, hcard⟩
