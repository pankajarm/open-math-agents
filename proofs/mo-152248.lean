import OMAStatements.S_mo_152248
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_152248.X

open OMA.S_mo_152248

theorem iter_pres {k : ℕ} (f : (Fin k → ℤ) → (Fin k → ℤ)) (i : Fin k)
    (h : ∀ r, f r i = r i) (n : ℕ) (r : Fin k → ℤ) : f^[n] r i = r i := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, h]

theorem pres {k : ℕ} (i : Fin k) (P : SRL k) (hm : modifies i P = false) :
    ∀ r, (evalPair P).1 r i = r i ∧ (evalPair P).2 r i = r i := by
  induction P with
  | inc j =>
    intro r
    have : i ≠ j := by simpa [modifies] using hm
    simp [evalPair, this]
  | dec j =>
    intro r
    have : i ≠ j := by simpa [modifies] using hm
    simp [evalPair, this]
  | seq P Q ihP ihQ =>
    simp only [modifies, Bool.or_eq_false_iff] at hm
    intro r
    simp only [evalPair]
    exact ⟨by rw [(ihQ hm.2 _).1, (ihP hm.1 _).1], by rw [(ihP hm.1 _).2, (ihQ hm.2 _).2]⟩
  | loop j P ih =>
    simp only [modifies] at hm
    intro r
    simp only [evalPair]
    constructor
    · split_ifs
      · exact iter_pres _ _ (fun r => (ih hm r).1) _ _
      · exact iter_pres _ _ (fun r => (ih hm r).2) _ _
    · split_ifs
      · exact iter_pres _ _ (fun r => (ih hm r).2) _ _
      · exact iter_pres _ _ (fun r => (ih hm r).1) _ _

theorem inv {k : ℕ} (P : SRL k) (hw : WellFormed P) :
    (∀ r : Fin k → ℤ, (evalPair P).2 ((evalPair P).1 r) = r) ∧
      (∀ r : Fin k → ℤ, (evalPair P).1 ((evalPair P).2 r) = r) := by
  induction P with
  | inc j =>
    constructor <;> intro r <;> funext x <;> by_cases hx : x = j <;> simp [evalPair, hx]
  | dec j =>
    constructor <;> intro r <;> funext x <;> by_cases hx : x = j <;> simp [evalPair, hx]
  | seq P Q ihP ihQ =>
    obtain ⟨hP, hQ⟩ := hw
    obtain ⟨a1, a2⟩ := ihP hP
    obtain ⟨b1, b2⟩ := ihQ hQ
    simp only [evalPair]
    exact ⟨fun r => by rw [b1, a1], fun r => by rw [a2, b2]⟩
  | loop j P ih =>
    obtain ⟨hP, hm⟩ := hw
    obtain ⟨a1, a2⟩ := ih hP
    have L1 : Function.LeftInverse (evalPair P).2 (evalPair P).1 := a1
    have L2 : Function.LeftInverse (evalPair P).1 (evalPair P).2 := a2
    have p1 := fun n r => iter_pres _ j (fun r => (pres j P hm r).1) n r
    have p2 := fun n r => iter_pres _ j (fun r => (pres j P hm r).2) n r
    simp only [evalPair]
    constructor
    · intro r
      by_cases h : 0 ≤ r j
      · rw [if_pos h, if_pos (by rw [p1]; exact h), p1]
        exact (L1.iterate _) r
      · rw [if_neg h, if_neg (by rw [p2]; exact h), p2]
        exact (L2.iterate _) r
    · intro r
      by_cases h : 0 ≤ r j
      · rw [if_pos h, if_pos (by rw [p2]; exact h), p2]
        exact (L2.iterate _) r
      · rw [if_neg h, if_neg (by rw [p1]; exact h), p1]
        exact (L1.iterate _) r

theorem incIter (n : ℕ) (r : Fin 2 → ℤ) :
    (fun (r : Fin 2 → ℤ) (j : Fin 2) => if j = 1 then r j + 1 else r j)^[n] r = fun j => if j = 1 then r j + n else r j := by
  induction n generalizing r with
  | zero => funext j; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    by_cases hj : j = 1 <;> simp [hj]; ring

theorem decIter (n : ℕ) (r : Fin 2 → ℤ) :
    (fun (r : Fin 2 → ℤ) (j : Fin 2) => if j = 1 then r j - 1 else r j)^[n] r = fun j => if j = 1 then r j - n else r j := by
  induction n generalizing r with
  | zero => funext j; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    by_cases hj : j = 1 <;> simp [hj]; ring

theorem ex (r : Fin 2 → ℤ) :
    (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 0 = r 0 + 1 ∧
      (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 1 = r 1 + r 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases h : 0 ≤ r 0
  · have e : (((r 0).toNat : ℕ) : ℤ) = r 0 := Int.toNat_of_nonneg h
    simp only [evalPair, if_true]
    rw [if_pos h, incIter]
    simp [h10, h01, e]
  · have e : (((-r 0).toNat : ℕ) : ℤ) = -r 0 := Int.toNat_of_nonneg (by omega)
    simp only [evalPair, if_true]
    rw [if_neg h, decIter]
    simp [h10, h01, e]

end OMA.S_mo_152248.X

theorem OMA.solution : type_of% @OMA.S_mo_152248.main :=
  ⟨fun _ P hw => OMA.S_mo_152248.X.inv P hw,
    ⟨⟨⟨trivial, rfl⟩, trivial⟩, OMA.S_mo_152248.X.ex⟩⟩
