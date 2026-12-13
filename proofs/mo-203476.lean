import OMAStatements.S_mo_203476
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

open OMA.S_mo_203476

lemma W8a_crit_swap {A B : Type} (R : A → B → Prop) (X : Finset A) (Y : Finset B)
    (h : critical R X Y) : critical (flip R) Y X :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma W8a_cover_swap {A B : Type} (R : A → B → Prop) (S : Finset A) (T : Finset B)
    (h : cover R S T) : cover (flip R) T S := by
  intro Y X hc
  exact (h X Y (W8a_crit_swap (flip R) Y X hc)).symm

lemma W8a_H1 {A B : Type} [Fintype A] [DecidableEq A] (R : A → B → Prop) (S : Finset A)
    (T : Finset B) (h : cover R S T) :
    ∃ U, peel R U ∧ Sᶜ.card ≤ U.card + 1 := by
  classical
  have key : ∀ X : Finset A, X ⊆ Sᶜ → X.Nonempty → X.card ≠ 1 → ∃ b, one R X b := by
    intro X hX hne h1
    by_contra hno
    push_neg at hno
    have hcr : critical R X (∅ : Finset B) := by
      refine ⟨Or.inl hne, ?_, ?_⟩
      · intro a _ hs
        rcases hs with ⟨hc, _⟩ | ⟨he, _⟩
        · exact h1 hc
        · exact hne.ne_empty he
      · intro b _ hs
        rcases hs with ⟨hc, _⟩ | ⟨_, ho⟩
        · simp at hc
        · exact hno b ho
    rcases h X ∅ hcr with ⟨a, haX, haS⟩ | ⟨b, hb, _⟩
    · exact (Finset.mem_compl.1 (hX haX)) haS
    · simp at hb
  refine ⟨Sᶜ.filter (fun a => ∃ b, R a b), ?_, ?_⟩
  · intro X hX hne
    by_cases h1 : X.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      have ha := hX (Finset.mem_singleton_self a)
      obtain ⟨b, hb⟩ := (Finset.mem_filter.1 ha).2
      exact ⟨b, a, Finset.mem_singleton_self a, hb, fun z hz _ => Finset.mem_singleton.1 hz⟩
    · exact key X (fun x hx => (Finset.mem_filter.1 (hX hx)).1) hne h1
  · have hsplit : (Sᶜ.filter (fun a => ∃ b, R a b)).card +
        (Sᶜ.filter (fun a => ¬ ∃ b, R a b)).card = Sᶜ.card :=
      Finset.card_filter_add_card_filter_not _
    have hle : (Sᶜ.filter (fun a => ¬ ∃ b, R a b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a1 h1 a2 h2
      by_contra hne
      have hX : ({a1, a2} : Finset A) ⊆ Sᶜ := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (Finset.mem_filter.1 h1).1
        · rw [Finset.mem_singleton.1 hx]; exact (Finset.mem_filter.1 h2).1
      obtain ⟨b, a, ha, hab, _⟩ := key {a1, a2} hX ⟨a1, Finset.mem_insert_self _ _⟩
        (by rw [Finset.card_pair hne]; decide)
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact (Finset.mem_filter.1 h1).2 ⟨b, hab⟩
      · rw [Finset.mem_singleton.1 ha] at hab; exact (Finset.mem_filter.1 h2).2 ⟨b, hab⟩
    omega

lemma W8a_H2 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : A → B → Prop) (S : Finset A) (T : Finset B)
    (h : cover R S T) : Sᶜ.card ≤ 1 ∨ Tᶜ.card ≤ 1 := by
  by_contra hne
  push_neg at hne
  obtain ⟨h1, h2⟩ := hne
  have hS : Sᶜ.Nonempty := Finset.card_pos.1 (by omega)
  have hcr : critical R Sᶜ Tᶜ := by
    refine ⟨Or.inl hS, ?_, ?_⟩
    · intro a _ hs
      rcases hs with ⟨hc, _⟩ | ⟨he, _⟩
      · omega
      · rw [he] at h1; simp at h1
    · intro b _ hs
      rcases hs with ⟨hc, _⟩ | ⟨he, _⟩
      · omega
      · rw [he] at h2; simp at h2
  rcases h Sᶜ Tᶜ hcr with ⟨a, ha, haS⟩ | ⟨b, hb, hbT⟩
  · exact Finset.mem_compl.1 ha haS
  · exact Finset.mem_compl.1 hb hbT

lemma W8a_H3 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : A → B → Prop)
    (hpa : padded R) (hpb : padded (flip R)) (U : Finset A) (hU : peel R U) :
    ∃ S T, cover R S T ∧ S.card + T.card + U.card + 2 ≤ Fintype.card A + Fintype.card B := by
  obtain ⟨a1, a2, ha12, ha1, ha2⟩ := hpa
  obtain ⟨b1, b2, hb12, hb1, hb2⟩ := hpb
  have hnotU : ∀ a, (∀ b, ¬ R a b) → a ∉ U := by
    intro a ha haU
    obtain ⟨b, c, hc, hcb, _⟩ :=
      hU {a} (Finset.singleton_subset_iff.2 haU) (Finset.singleton_nonempty a)
    rw [Finset.mem_singleton.1 hc] at hcb
    exact ha b hcb
  have ha1U := hnotU a1 ha1
  have ha2U := hnotU a2 ha2
  refine ⟨(insert a1 U)ᶜ, ({b1} : Finset B)ᶜ, ?_, ?_⟩
  · intro X Y hc
    by_contra hno
    push_neg at hno
    obtain ⟨hX, hY⟩ := hno
    have hX' : ∀ a ∈ X, a ∈ insert a1 U := fun a ha => by
      have := hX a ha
      rw [Finset.mem_compl, not_not] at this
      exact this
    have hY' : ∀ b ∈ Y, b = b1 := fun b hb => by
      have := hY b hb
      rw [Finset.mem_compl, not_not, Finset.mem_singleton] at this
      exact this
    by_cases hb1Y : b1 ∈ Y
    · have hYeq : Y = {b1} := by
        ext b; constructor
        · intro hb; rw [hY' b hb]; exact Finset.mem_singleton_self _
        · intro hb; rw [Finset.mem_singleton.1 hb]; exact hb1Y
      have hb2Y : b2 ∉ Y := by
        rw [hYeq, Finset.mem_singleton]; exact hb12.symm
      apply hc.2.2 b2 hb2Y
      left
      exact ⟨by rw [hYeq, Finset.card_singleton], fun a _ => hb2 a⟩
    · have hYe : Y = ∅ := by
        ext b
        constructor
        · intro hb; exact absurd ((hY' b hb) ▸ hb) hb1Y
        · intro hb; simp at hb
      have hXne : X.Nonempty := by
        rcases hc.1 with h | h
        · exact h
        · rw [hYe] at h; simp at h
      have ha2X : a2 ∉ X := by
        intro h
        rcases Finset.mem_insert.1 (hX' a2 h) with h' | h'
        · exact ha12 h'.symm
        · exact ha2U h'
      have hX1 : X.card ≠ 1 := by
        intro h1
        apply hc.2.1 a2 ha2X
        left
        exact ⟨h1, fun b _ => ha2 b⟩
      by_cases hX'ne : (X.erase a1).Nonempty
      · obtain ⟨b, c, hc', hcb, hall⟩ := hU (X.erase a1) (by
            intro x hx
            have hx1 := Finset.ne_of_mem_erase hx
            rcases Finset.mem_insert.1 (hX' x (Finset.mem_of_mem_erase hx)) with h' | h'
            · exact absurd h' hx1
            · exact h') hX'ne
        apply hc.2.2 b (by rw [hYe]; simp)
        right
        refine ⟨hYe, c, Finset.mem_of_mem_erase hc', hcb, fun z hz hzb => ?_⟩
        apply hall z _ hzb
        refine Finset.mem_erase.2 ⟨?_, hz⟩
        rintro rfl
        exact ha1 b hzb
      · apply hX1
        have he : X.erase a1 = ∅ := Finset.not_nonempty_iff_eq_empty.1 hX'ne
        rcases (Finset.erase_eq_empty_iff X a1).1 he with h | h
        · exact absurd h hXne.ne_empty
        · rw [h, Finset.card_singleton]
  · have e1 := Finset.card_add_card_compl (insert a1 U)
    have e2 := Finset.card_add_card_compl ({b1} : Finset B)
    rw [Finset.card_insert_of_notMem ha1U] at e1
    rw [Finset.card_singleton] at e2
    omega

theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  intro A B _ _ R hpa hpb k
  classical
  constructor
  · rintro ⟨S, T, hc, hcard⟩
    have eS := Finset.card_add_card_compl S
    have eT := Finset.card_add_card_compl T
    rcases W8a_H2 R S T hc with h | h
    · obtain ⟨W, hW, hWc⟩ := W8a_H1 (flip R) T S (W8a_cover_swap R S T hc)
      right; exact ⟨W, hW, by omega⟩
    · obtain ⟨U, hU, hUc⟩ := W8a_H1 R S T hc
      left; exact ⟨U, hU, by omega⟩
  · rintro (⟨U, hU, hk⟩ | ⟨W, hW, hk⟩)
    · obtain ⟨S, T, hc, hcard⟩ := W8a_H3 R hpa hpb U hU
      exact ⟨S, T, hc, by omega⟩
    · obtain ⟨T, S, hc, hcard⟩ := W8a_H3 (flip R) hpb hpa W hW
      exact ⟨S, T, W8a_cover_swap (flip R) T S hc, by omega⟩
