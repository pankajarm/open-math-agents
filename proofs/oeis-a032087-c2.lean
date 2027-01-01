import OMAStatements.S_oeis_a032087_c2
import Mathlib

/-!
Route. Part (i) is this edition's: each class {w, reverseWord w} counted by `classes n` is the
image of exactly one word counted by beadCount n (the lexicographically smaller of w and its
reversal, or w itself when n = 1), so the class map is injective on those words and its image is
`classes n` (`classes_card`).

Part (ii) is the earlier edition's proof on upstream (proofs/oeis-a032087.lean), copied
unchanged as `parent_part` except that it refers to this statement's namespace. Credit: that
proof is @pankovpv's ([batch] PR 304115, merged 2027-01-01), after @connoranderson's first proof
(PR 25234), on @connoranderson's statement (PR 19437).
-/

namespace OMA.P_oeis_a032087_c2

open OMA.S_oeis_a032087_c2 Finset

theorem rt {n : ℕ} (w : Word n) : reverseWord (reverseWord w) = w :=
  funext fun i => by simp [reverseWord]

theorem rev_one (w : Word 1) : reverseWord w = w :=
  funext fun i => by simp only [reverseWord]; congr 1; exact Subsingleton.elim _ _

theorem classes_card (n : ℕ) (hn : 1 ≤ n) : (classes n).card = beadCount n := by
  classical
  let S : Finset (Word n) :=
    univ.filter fun w => n = 1 ∨ List.ofFn w < List.ofFn (reverseWord w)
  have hc : beadCount n = S.card := by
    unfold beadCount; congr 1
  have himg : classes n = S.image fun w => {w, reverseWord w} := by
    ext c
    simp only [classes, S, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with h1 | hne
      · exact ⟨w, Or.inl (by omega), rfl⟩
      · rcases lt_trichotomy (List.ofFn w) (List.ofFn (reverseWord w)) with h | h | h
        · exact ⟨w, Or.inr h, rfl⟩
        · exact absurd (List.ofFn_inj.mp h).symm hne
        · refine ⟨reverseWord w, Or.inr (by rw [rt]; exact h), ?_⟩
          rw [rt, Finset.pair_comm]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rcases hw with h1 | hlt
      · exact Or.inl (by omega)
      · refine Or.inr fun he => ?_
        rw [he] at hlt
        exact lt_irrefl _ hlt
  rw [hc, himg]
  apply card_image_of_injOn
  intro w hw w' hw' heq
  simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
  have hm : w' ∈ ({w, reverseWord w} : Finset (Word n)) := by
    simp only at heq
    rw [heq]; exact mem_insert_self _ _
  rcases mem_insert.mp hm with h | h
  · exact h.symm
  · rw [mem_singleton] at h
    rcases hw with h1 | hlt
    · subst h1; rw [h, rev_one]
    · rcases hw' with h1' | hlt'
      · subst h1'; rw [h, rev_one]
      · rw [h, rt] at hlt'
        exact absurd hlt (lt_asymm hlt')


theorem parent_part : beadCount 1 = 4 ∧ ∀ n : ℕ, 1 < n →
    beadCount n = (4^n - (if Even n then 2^n else 2^(n+1))) / 2 := by
  classical
  refine ⟨by simp [beadCount, Word], fun n hn => ?_⟩
  have rt (w : Word n) : reverseWord (reverseWord w) = w := funext fun i => by simp [reverseWord]
  let hf (i : Fin n) : Fin ((n + 1) / 2) := ⟨min i.1 i.rev.1, by rw [Fin.val_rev]; omega⟩
  let inc (i : Fin ((n + 1) / 2)) : Fin n := ⟨i.1, by omega⟩
  have hrev (i : Fin n) : hf i.rev = hf i := Fin.ext (by simp [hf, min_comm])
  have pal : (univ.filter fun w : Word n => reverseWord w = w).card = 4 ^ ((n + 1) / 2) := by
    rw [← Fintype.card_subtype]
    let e : {w : Word n // reverseWord w = w} ≃ (Fin ((n + 1) / 2) → Fin 4) :=
      { toFun := fun w j => w.1 (inc j)
        invFun := fun h => ⟨fun i => h (hf i), funext fun i => by simp [reverseWord, hrev]⟩
        left_inv := fun w => Subtype.ext (funext fun i => by
          change w.1 (inc (hf i)) = w.1 i
          by_cases hi : i.1 ≤ i.rev.1
          · rw [show inc (hf i) = i from Fin.ext (min_eq_left hi)]
          · rw [show inc (hf i) = i.rev from Fin.ext (min_eq_right (by omega))]; exact congrFun w.2 i)
        right_inv := fun w => funext fun j => congrArg w (Fin.ext (by change min j.1 (inc j).rev.1 = j.1; rw [Fin.val_rev]; exact min_eq_left (by change j.1 ≤ n - (j.1 + 1); omega))) }
    simpa using Fintype.card_congr e
  let fwd (w : Word n) : Prop := List.ofFn w < List.ofFn (reverseWord w)
  let bwd (w : Word n) : Prop := List.ofFn (reverseWord w) < List.ofFn w
  have pair : (univ.filter fwd).card = (univ.filter bwd).card :=
    card_nbij' reverseWord reverseWord (fun _ ha => by simpa [fwd, bwd, rt] using ha)
      (fun _ ha => by simpa [fwd, bwd, rt] using ha) (fun a _ => rt a) (fun a _ => rt a)
  have tot : 2 * (univ.filter fwd).card + 4 ^ ((n + 1) / 2) = 4 ^ n := by
    rw [two_mul]; conv_lhs => lhs; rhs; rw [pair]
    rw [← pal]; simp only [card_filter, ← sum_add_distrib]
    trans ∑ _w : Word n, 1
    · refine sum_congr rfl fun w _ => ?_
      rcases lt_trichotomy (List.ofFn w) (List.ofFn (reverseWord w)) with h | h | h
      · have hh : reverseWord w ≠ w := by intro he; rw [he] at h; exact lt_irrefl _ h
        simp [fwd, bwd, h, not_lt_of_gt h, hh]
      · simp [fwd, bwd, (List.ofFn_inj.mp h).symm]
      · have hh : reverseWord w ≠ w := by intro he; rw [he] at h; exact lt_irrefl _ h
        simp [fwd, bwd, h, not_lt_of_gt h, hh]
    · simp [Word]
  have hh : 4 ^ ((n + 1) / 2) = if Even n then 2 ^ n else 2 ^ (n + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    split_ifs with hp <;> rw [Nat.even_iff] at hp <;> congr 1 <;> omega
  have hc : beadCount n = (univ.filter fwd).card := by
    unfold beadCount; congr 1; ext w; simp [fwd, show n ≠ 1 by omega]
  omega

end OMA.P_oeis_a032087_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a032087_c2.main :=
  ⟨OMA.P_oeis_a032087_c2.classes_card, OMA.P_oeis_a032087_c2.parent_part⟩
