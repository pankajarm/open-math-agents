import OMAStatements.S_mo_393949
import Mathlib
-- Credit: @pankajarm

namespace OMA.X237w1P393949
open OMA.S_mo_393949

theorem red_some {D : Type} (X : Divisors D) (d : D) :
    ∀ (l : List D) (e : D), reduceDiv X d l = some e → e ∈ l ∧ X.test (X.sub d e) = true := by
  intro l
  induction l with
  | nil => intro e h; simp [reduceDiv] at h
  | cons a t ih =>
    intro e h
    simp only [reduceDiv] at h
    split_ifs at h with h1
    · cases h; exact ⟨List.mem_cons_self .., h1⟩
    · obtain ⟨h2, h3⟩ := ih e h
      exact ⟨List.mem_cons_of_mem _ h2, h3⟩

theorem red_exists {D : Type} (X : Divisors D) (d : D) :
    ∀ (l : List D) (e : D), e ∈ l → X.test (X.sub d e) = true → ∃ e', reduceDiv X d l = some e' := by
  intro l
  induction l with
  | nil => intro e h; simp at h
  | cons a t ih =>
    intro e he ht
    simp only [reduceDiv]
    split_ifs with h1
    · exact ⟨a, rfl⟩
    · rcases List.mem_cons.mp he with h | h
      · subst h; exact absurd ht h1
      · exact ih e h ht

theorem part1 {D : Type} (X : Divisors D) : ∀ x y, X.deg x = X.deg y →
      (X.test (X.sub x y) = true ↔ X.equiv x y) := by
  intro x y hxy
  rw [X.sections, ← X.eq0]
  constructor
  · rintro ⟨e, he, hd, heq⟩
    rw [X.degSub, hxy, sub_self] at hd
    rw [X.eff0 e he hd] at heq
    exact heq
  · intro h
    refine ⟨X.zero, X.effZero, ?_, h⟩
    rw [X.degSub, hxy, sub_self, X.degZero]

theorem key {D : Type} (X : Divisors D) (B : D) (l : List D) (hB : X.genus ≤ X.deg B)
    (hl : ∀ e, e ∈ l ↔ X.eff e ∧ X.deg e = X.deg B) (d : D) (hd : X.deg d = X.deg B) :
    ∃ e, e ∈ l ∧ reduceDiv X d l = some e ∧ X.equiv d e := by
  have ht : X.test d = true := X.rr d (by rw [hd]; exact hB)
  obtain ⟨e, he, hde, heq⟩ := (X.sections d).mp ht
  have hel : e ∈ l := (hl e).mpr ⟨he, by rw [hde, hd]⟩
  have ht2 : X.test (X.sub d e) = true := (part1 X d e hde.symm).mpr heq
  obtain ⟨e', he'⟩ := red_exists X d l e hel ht2
  obtain ⟨h1, h2⟩ := red_some X d l e' he'
  have hd' : X.deg d = X.deg e' := by rw [hd, ((hl e').mp h1).2]
  exact ⟨e', h1, he', (part1 X d e' hd').mp h2⟩

end OMA.X237w1P393949

open OMA.S_mo_393949 in
theorem OMA.solution : type_of% @OMA.S_mo_393949.main := by
  intro D X B l hB hl
  refine ⟨OMA.X237w1P393949.part1 X, ?_, ?_⟩
  · intro d hd
    exact OMA.X237w1P393949.key X B l hB hl _ (by rw [X.degPlus, hd, zero_add])
  · intro a b ha hb
    have ha' := ((hl a).mp ha).2
    have hb' := ((hl b).mp hb).2
    exact OMA.X237w1P393949.key X B l hB hl _
      (by rw [X.degSub, X.degPlus, ha', hb']; ring)
