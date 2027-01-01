import OMAStatements.S_oeis_a140454_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a140454_c2

private theorem residue (p : Nat) (hp : 7 < p) (h : qualifies p) :
    p%2 = 1 ∧ p%3 ≠ 0 ∧ p%7 ≠ 0 ∧ p%7 ≠ 3 ∧ p%7 ≠ 4 := by
  have div := (Nat.prime_def_lt'.mp h.1).2
  have h2 := div 2 (by omega) (by omega)
  have h3 := div 3 (by omega) (by omega)
  have h7 := div 7 (by omega) (by omega)
  have low := Nat.mul_le_mul hp.le hp.le
  have hq := (Nat.prime_def_lt'.mp h.2).2 7 (by omega) (by omega)
  have hs : p*p%7 ≠ 2 := by omega
  rw [Nat.mul_mod] at hs
  have h34 : p%7 ≠ 3 ∧ p%7 ≠ 4 := by
    constructor <;> intro he <;> rw [he] at hs <;> omega
  omega

private def mark (x : Nat) : Nat :=
  if x%2 = 1 ∧ x%3 ≠ 0 ∧ x%7 ≠ 0 ∧ x%7 ≠ 3 ∧ x%7 ≠ 4 then 1 else 0

private def acc (r : Nat) : Nat := ((List.range r).map mark).sum

private def limit (x : Nat) : Nat := 4 + 8*(x/42) + acc (x%42)

private theorem comp :
    ∀ r : Fin 42,
      acc r.val + mark r.val = 8*((r.val+1)/42) + acc ((r.val+1)%42) ∧
      acc r.val ≤ 8*((r.val+41)/42) := by
  decide +kernel

private theorem turn (x c : Nat) : (x+c)/42 = (x%42+c)/42 + x/42 := by
  have e : x+c = x%42+c+42*(x/42) := by omega
  rw [e,Nat.add_mul_div_left _ _ (by decide)]

private theorem bound (x : Nat) : tally x ≤ limit x := by
  induction x with
  | zero => decide
  | succ x ih =>
    by_cases hs : x < 8
    · have small : ∀ n : Fin 9, tally n.val ≤ 4 := by decide +kernel
      have h4 : tally (x+1) ≤ 4 := small ⟨x+1,by omega⟩
      unfold limit
      omega
    have hh : tally (x+1) ≤ tally x + mark (x%42) := by
      rw [tally]
      split
      · next h =>
        have he := residue x (by omega) h
        unfold mark
        rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 42),
          Nat.mod_mod_of_dvd x (by decide : 3 ∣ 42),
          Nat.mod_mod_of_dvd x (by decide : 7 ∣ 42), if_pos he]
      · omega
    have step : acc (x%42) + mark (x%42) =
        8*((x%42+1)/42) + acc ((x%42+1)%42) := (comp ⟨x%42,by omega⟩).1
    rw [Nat.mod_add_mod] at step
    unfold limit at ih ⊢
    rw [turn x 1]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a140454_c2.main := by
  have allX (x : Nat) : tally x ≤ 4 + 8*((x+41)/42) := by
    have he : acc (x%42) ≤ 8*((x%42+41)/42) := (comp ⟨x%42,by omega⟩).2
    have hb := bound x
    unfold limit at hb
    rw [turn x 41]
    omega
  exact ⟨residue,allX,fun n => allX (10^n)⟩
