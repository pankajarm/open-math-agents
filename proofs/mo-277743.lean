import OMAStatements.S_mo_277743
import Mathlib

namespace OMA.W2692

theorem steinitz_le {X : Type} [DecidableEq X] (cl : Set X → Set X)
    (hext : ∀ A : Set X, A ⊆ cl A)
    (hmono : ∀ A B : Set X, A ⊆ B → cl A ⊆ cl B)
    (hidem : ∀ A : Set X, cl (cl A) ⊆ cl A)
    (hexch : ∀ (A : Set X) (a b : X), b ∈ cl (insert a A) → b ∉ cl A → a ∈ cl (insert b A))
    (S : Finset X) (hS : ∀ x : X, x ∈ cl (S : Set X)) :
    ∀ n : ℕ, ∀ I : Finset X, (I \ S).card = n →
      (∀ x ∈ I, x ∉ cl ((I : Set X) \ {x})) → I.card ≤ S.card := by
  intro n
  induction n with
  | zero =>
    intro I hn _
    have : I ⊆ S := by
      intro z hz
      by_contra hzS
      have : z ∈ I \ S := Finset.mem_sdiff.2 ⟨hz, hzS⟩
      rw [Finset.card_eq_zero] at hn
      simp [hn] at this
    exact Finset.card_le_card this
  | succ n ih =>
    intro I hn hI
    obtain ⟨x, hx⟩ : (I \ S).Nonempty := by
      rw [← Finset.card_pos, hn]; omega
    obtain ⟨hxI, hxS⟩ := Finset.mem_sdiff.1 hx
    have hy : ∃ y ∈ S, y ∉ I ∧ y ∉ cl ((I : Set X) \ {x}) := by
      by_contra hcon
      push Not at hcon
      have hsub : (S : Set X) ⊆ cl ((I : Set X) \ {x}) := by
        intro y hy
        by_cases hyI : y ∈ I
        · apply hext
          refine ⟨hyI, ?_⟩
          rintro rfl
          exact hxS hy
        · exact hcon y hy hyI
      exact hI x hxI (hidem _ (hmono _ _ hsub (hS x)))
    obtain ⟨y, hyS, hyI, hycl⟩ := hy
    have hyx : y ≠ x := fun h => hyI (h ▸ hxI)
    set J := insert y (I.erase x) with hJ
    have hJcoe : (J : Set X) = insert y ((I : Set X) \ {x}) := by
      rw [hJ, Finset.coe_insert, Finset.coe_erase]
    have hyJ : y ∉ I.erase x := fun h => hyI (Finset.mem_of_mem_erase h)
    have hcard : J.card = I.card := by
      rw [hJ, Finset.card_insert_of_notMem hyJ, Finset.card_erase_of_mem hxI]
      have : 0 < I.card := Finset.card_pos.2 ⟨x, hxI⟩
      omega
    have hdiff : J \ S = (I \ S).erase x := by
      ext z
      simp only [hJ, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
        · exact absurd (h1 ▸ hyS) h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hJn : (J \ S).card = n := by
      rw [hdiff, Finset.card_erase_of_mem hx, hn]; rfl
    have hJind : ∀ z ∈ J, z ∉ cl ((J : Set X) \ {z}) := by
      intro z hz
      rw [hJcoe]
      by_cases hzy : z = y
      · subst hzy
        have : insert z ((I : Set X) \ {x}) \ {z} = (I : Set X) \ {x} := by
          ext w
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd h1 h2
            · exact h1
          · rintro ⟨h1, h2⟩
            refine ⟨Or.inr ⟨h1, h2⟩, ?_⟩
            rintro rfl
            exact hyI h1
        rw [this]
        exact hycl
      · have hzI' : z ∈ I.erase x := by
          rcases Finset.mem_insert.1 hz with h | h
          · exact absurd h hzy
          · exact h
        have hzx : z ≠ x := Finset.ne_of_mem_erase hzI'
        have hzI : z ∈ I := Finset.mem_of_mem_erase hzI'
        obtain ⟨A, hA⟩ : (∃ A : Set X, A = Set.diff (Set.diff (I : Set X) {x}) {z}) := ⟨_, rfl⟩
        have hset : insert y ((I : Set X) \ {x}) \ {z} = insert y A := by
          ext w
          simp only [hA, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1, h2⟩
          · rintro (h1 | ⟨h1, h2⟩)
            · refine ⟨Or.inl h1, ?_⟩
              intro hwz
              exact hzy (hwz.symm.trans h1)
            · exact ⟨Or.inr h1, h2⟩
        rw [hset]
        intro hzc
        have hzA : z ∉ cl A := by
          intro h
          apply hI z hzI
          refine hmono _ _ ?_ h
          intro w hw
          rw [hA] at hw
          exact ⟨hw.1.1, hw.2⟩
        have hyc := hexch A y z hzc hzA
        apply hycl
        refine hmono _ _ ?_ hyc
        intro w hw
        rcases hw with rfl | hw
        · exact ⟨hzI, hzx⟩
        · rw [hA] at hw
          exact hw.1
    have := ih J hJn hJind
    omega

end OMA.W2692

theorem OMA.solution : type_of% @OMA.S_mo_277743.main := by
  intro X cl hext hmono hidem hexch B₁ B₂ hi1 hs1 hi2 hs2
  classical
  exact le_antisymm
    (OMA.W2692.steinitz_le cl hext hmono hidem hexch B₂ hs2 _ B₁ rfl hi1)
    (OMA.W2692.steinitz_le cl hext hmono hidem hexch B₁ hs1 _ B₂ rfl hi2)
