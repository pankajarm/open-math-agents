import OMAStatements.S_mo_204254
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2E

theorem emb3 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Fin 6 → Fin 6 → Prop) (hsym : ∀ x y, P x y → P y x)
    (h1 : P a b) (h2 : P a c) (h3 : P b c) :
    ∃ f : Fin 3 ↪ Fin 6, ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v → P (f u) (f v) := by
  refine ⟨⟨![a, b, c], ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro u v huv
    have hs1 := hsym _ _ h1
    have hs2 := hsym _ _ h2
    have hs3 := hsym _ _ h3
    fin_cases u <;> fin_cases v <;>
      first
      | exact (huv rfl).elim
      | exact h1 | exact h2 | exact h3 | exact hs1 | exact hs2 | exact hs3

theorem k6 : OMA.S_mo_204254.Arrows (⊤ : SimpleGraph (Fin 6)) (⊤ : SimpleGraph (Fin 3))
    (⊤ : SimpleGraph (Fin 3)) := by
  classical
  intro red _
  let B : Fin 6 → Fin 6 → Prop := fun x y => (⊤ : SimpleGraph (Fin 6)).Adj x y ∧ ¬ red.Adj x y
  have hBs : ∀ x y, B x y → B y x := fun x y h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  have hRs : ∀ x y, red.Adj x y → red.Adj y x := fun x y h => h.symm
  have red_tri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → red.Adj a b → red.Adj a c → red.Adj b c →
      (∃ f : Fin 3 ↪ Fin 6, ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
        red.Adj (f u) (f v)) :=
    fun a b c hab hac hbc h1 h2 h3 => emb3 a b c hab hac hbc _ hRs h1 h2 h3
  have blue_tri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ¬ red.Adj a b → ¬ red.Adj a c →
      ¬ red.Adj b c →
      (∃ f : Fin 3 ↪ Fin 6, ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
        (⊤ : SimpleGraph (Fin 6)).Adj (f u) (f v) ∧ ¬ red.Adj (f u) (f v)) :=
    fun a b c hab hac hbc h1 h2 h3 =>
      emb3 a b c hab hac hbc B hBs ⟨by simpa using hab, h1⟩ ⟨by simpa using hac, h2⟩
        ⟨by simpa using hbc, h3⟩
  let base : Finset (Fin 6) := Finset.univ.erase 0
  have hbase : base.card = 5 := by simp [base]
  have hsum := Finset.card_filter_add_card_filter_not (s := base) (fun v => red.Adj 0 v)
  rw [hbase] at hsum
  rcases (show 2 < (base.filter fun v => red.Adj 0 v).card ∨
      2 < (base.filter fun v => ¬ red.Adj 0 v).card by omega) with h | h
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
    simp only [base, Finset.mem_filter, Finset.mem_erase] at ha hb hc
    by_cases h1 : red.Adj a b
    · exact Or.inl (red_tri 0 a b (Ne.symm ha.1.1) (Ne.symm hb.1.1) hab ha.2 hb.2 h1)
    by_cases h2 : red.Adj a c
    · exact Or.inl (red_tri 0 a c (Ne.symm ha.1.1) (Ne.symm hc.1.1) hac ha.2 hc.2 h2)
    by_cases h3 : red.Adj b c
    · exact Or.inl (red_tri 0 b c (Ne.symm hb.1.1) (Ne.symm hc.1.1) hbc hb.2 hc.2 h3)
    exact Or.inr (blue_tri a b c hab hac hbc h1 h2 h3)
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
    simp only [base, Finset.mem_filter, Finset.mem_erase] at ha hb hc
    by_cases h1 : red.Adj a b
    swap
    · exact Or.inr (blue_tri 0 a b (Ne.symm ha.1.1) (Ne.symm hb.1.1) hab ha.2 hb.2 h1)
    by_cases h2 : red.Adj a c
    swap
    · exact Or.inr (blue_tri 0 a c (Ne.symm ha.1.1) (Ne.symm hc.1.1) hac ha.2 hc.2 h2)
    by_cases h3 : red.Adj b c
    swap
    · exact Or.inr (blue_tri 0 b c (Ne.symm hb.1.1) (Ne.symm hc.1.1) hbc hb.2 hc.2 h3)
    exact Or.inl (red_tri a b c hab hac hbc h1 h2 h3)

theorem solution' : type_of% @OMA.S_mo_204254.main := by
  refine ⟨?_, k6⟩
  intro V W₁ W₂ F₁ F₂ G H hle hA red hred
  rcases hA (red ⊓ F₁) inf_le_right with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact Or.inl ⟨f, fun u v h => (hf u v h).1⟩
  · refine Or.inr ⟨f, fun u v h => ?_⟩
    obtain ⟨h1, h2⟩ := hf u v h
    exact ⟨hle h1, fun h3 => h2 ⟨h3, h1⟩⟩

end OMA.X213W2E

theorem OMA.solution : type_of% @OMA.S_mo_204254.main := OMA.X213W2E.solution'
