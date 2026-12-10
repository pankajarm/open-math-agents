import OMAStatements.S_mo_469142
import Mathlib

namespace OMA.P469142

open OMA.S_mo_469142

lemma count_cons_eq {m : ℕ} (a b : Fin m) (w : List (Fin m)) :
    (a :: w).count b = w.count b + if b = a then 1 else 0 := by
  rw [List.count_cons]
  by_cases h : b = a
  · subst h; simp
  · have : (a == b) = false := by simp [Ne.symm h]
    simp [h, this]

lemma accepted_cons {m : ℕ} (separated : Bool) (last : Option (Fin m)) (c : Profile m)
    (n : ℕ) (a : Fin m) (w : List (Fin m)) :
    Accepted separated last c (n + 1) (a :: w) ↔
      (0 < c a ∧ Allowed separated last a) ∧ Accepted separated (some a) (Lower c a) n w := by
  unfold Accepted
  simp only [List.length_cons, Nat.add_right_cancel_iff, SeparatedFrom]
  constructor
  · rintro ⟨hl, hc, hal, hs⟩
    have hca : 0 < c a := by
      rw [← hc a, count_cons_eq]; simp
    refine ⟨⟨hca, hal⟩, hl, fun b => ?_, hs⟩
    have := hc b
    rw [count_cons_eq] at this
    unfold Lower
    split_ifs with h
    · subst h; simp at this; omega
    · simp [h] at this; exact this
  · rintro ⟨⟨hca, hal⟩, hl, hc, hs⟩
    refine ⟨hl, fun b => ?_, hal, hs⟩
    have := hc b
    rw [count_cons_eq]
    unfold Lower at this
    split_ifs at this with h
    · subst h; simp; omega
    · simp [h]; exact this

end OMA.P469142

open OMA.S_mo_469142 OMA.P469142 in
theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  intro m n
  classical
  induction n with
  | zero =>
    intro separated last c
    by_cases h : ∀ a, c a = 0
    · refine ⟨{[]}, fun w => ?_, ?_⟩
      · simp only [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨rfl, fun a => by simp [h a], trivial⟩
        · rintro ⟨hl, _, _⟩
          exact List.eq_nil_of_length_eq_zero hl
      · simp [enumerate, h]
    · refine ⟨∅, fun w => ?_, ?_⟩
      · simp only [Finset.notMem_empty, false_iff]
        rintro ⟨hl, hc, _⟩
        apply h
        intro a
        rw [← hc a, List.eq_nil_of_length_eq_zero hl]
        simp
      · simp [enumerate, h]
  | succ n ih =>
    intro separated last c
    choose W hW hcard using fun a : Fin m => ih separated (some a) (Lower c a)
    refine ⟨(Finset.univ.filter (fun a => 0 < c a ∧ Allowed separated last a)).biUnion
      (fun a => (W a).image (List.cons a)), fun w => ?_, ?_⟩
    · cases w with
      | nil =>
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨a, _, w', _, hw'⟩
          exact absurd hw' (List.cons_ne_nil _ _)
        · rintro ⟨hl, _, _⟩
          simp at hl
      | cons a w' =>
        rw [accepted_cons, ← hW a w']
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨b, hb, w'', hw'', he⟩
          rw [List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨hb, hw''⟩
        · rintro ⟨hb, hw'⟩
          exact ⟨a, hb, w', hw', rfl⟩
    · rw [Finset.card_biUnion]
      · simp only [enumerate]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ (List.cons_injective), hcard a]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro w hwa hwb
        simp only [Finset.mem_image] at hwa hwb
        obtain ⟨u, _, rfl⟩ := hwa
        obtain ⟨v, _, he⟩ := hwb
        rw [List.cons.injEq] at he
        exact hab he.1.symm
