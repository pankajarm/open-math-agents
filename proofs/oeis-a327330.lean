import OMAStatements.S_oeis_a327330
import Mathlib

namespace OMA.W290

open OMA.S_oeis_a327330

theorem cb_step (x : ℕ) : countBits x = x % 2 + countBits (x / 2) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp [countBits]
  · unfold countBits
    rw [Nat.digits_def' (by norm_num) h]
    simp

theorem cb_le (x : ℕ) : countBits x ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp [countBits]
    · rw [cb_step]
      have := ih (x / 2) (by omega)
      omega

theorem cb_kern (x : ℕ) (hx : x ≠ 0) : countBits x = 1 + countBits (x &&& (x - 1)) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [cb_step x, cb_step (x &&& (x - 1)), Nat.and_div_two]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h2 : (x - 1) / 2 = x / 2 - 1 := by omega
      have hm : (x &&& (x - 1)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (x &&& (x - 1)) with h3 | h3
        · exact h3
        · exact absurd ((Nat.and_mod_two_eq_one.mp h3).1) (by omega)
      rw [h, hm, h2, ih (x / 2) (by omega) (by omega)]
      omega
    · have h2 : (x - 1) / 2 = x / 2 := by omega
      have hm : (x &&& (x - 1)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (x &&& (x - 1)) with h3 | h3
        · exact h3
        · exact absurd ((Nat.and_mod_two_eq_one.mp h3).2) (by omega)
      rw [h, hm, h2, Nat.and_self]
      omega

def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else 1 + pc f (x &&& (x - 1))

theorem pc_eq : ∀ f x, countBits x ≤ f → pc f x = countBits x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    simp only [pc]
    omega
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      simp [pc, countBits]
    · have hk := cb_kern x h0
      simp only [pc, h0, if_false]
      rw [ih _ (by omega)]
      omega

theorem countBits_eq (x : ℕ) : countBits x = pc x x :=
  (pc_eq x x (cb_le x)).symm

def place' (vertical : Bool) (s : Stage) : Stage :=
  let free := s.rows.map Row.free
  let rows := zeroRows 2 ++ s.rows ++ zeroRows 2
  let left := if vertical then
      free.map (· <<< 1) ++ zeroBits 4
    else
      zeroBits 1 ++ free ++ zeroBits 3
  let right := if vertical then
      zeroBits 4 ++ free.map (· <<< 1)
    else
      zeroBits 1 ++ free.map (· <<< 2) ++ zeroBits 3
  let emitted := List.zipWith Prod.mk left right
  let next := List.zipWith (fun row (a, b) =>
      let old := row.occupied <<< 1
      let single := a ^^^ b
      (⟨old ||| (a ||| b), single ^^^ (single &&& old)⟩ : Row)) rows emitted
  ⟨next, s.total + (free.map (fun x => pc x x)).sum⟩

def run' (startsVertical : Bool) : ℕ → Stage
  | 0 => ⟨[⟨1, 1⟩], 0⟩
  | n + 1 => place' (if n % 2 = 0 then startsVertical else !startsVertical)
      (run' startsVertical n)

theorem place'_eq (v : Bool) (s : Stage) : place' v s = place v s := by
  have : (fun x => pc x x) = countBits := funext fun x => (countBits_eq x).symm
  simp only [place', place, this]

theorem run'_eq (sv : Bool) (n : ℕ) : run' sv n = run sv n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run', run, ih, place'_eq]

def tot (sv : Bool) (n : ℕ) : ℕ := (run' sv n).total

theorem term_eq_tot (sv : Bool) (n : ℕ) : term sv n = tot sv n := by
  unfold term tot
  rw [run'_eq]

theorem key : tot true 128 ≠ tot false 128 := by
  decide +kernel

end OMA.W290

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327330.main) := by
  intro h
  have h7 := h 7
  rw [OMA.W290.term_eq_tot, OMA.W290.term_eq_tot] at h7
  have e : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [e] at h7
  exact OMA.W290.key h7
