import OMAStatements.S_oeis_a327248
import Mathlib

namespace OMA.W225

open OMA.S_oeis_a327248 in
theorem g_id : ∀ m : ℕ, pell (m+1)^2 - 2*pell (m+1)*pell m - pell m^2 = (-1)^m := by
  intro m
  induction m with
  | zero => simp [pell]
  | succ k ih =>
    have h : pell (k+2) = 2 * pell (k+1) + pell k := rfl
    rw [h, pow_succ]
    linear_combination (-1 : ℤ) * ih

open OMA.S_oeis_a327248 in
theorem mono : ∀ m : ℕ, 0 ≤ pell m ∧ pell m ≤ pell (m+1) := by
  intro m
  induction m with
  | zero => simp [pell]
  | succ k ih =>
    have h : pell (k+2) = 2 * pell (k+1) + pell k := rfl
    constructor
    · linarith [ih.1, ih.2]
    · rw [h]; linarith [ih.1, ih.2]

open OMA.S_oeis_a327248 in
theorem odd1 : ∀ m : ℕ, Odd (pell (2*m+1)) := by
  intro m
  induction m with
  | zero => simp [pell]
  | succ k ih =>
    have h : pell (2*(k+1)+1) = 2 * pell (2*k+2) + pell (2*k+1) := rfl
    rw [h]
    exact Even.add_odd (even_two_mul _) ih

end OMA.W225

open OMA.S_oeis_a327248 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327248.main := by
  intro n hn
  obtain ⟨t, ht⟩ := OMA.W225.odd1 n
  have hmono : Monotone pell := monotone_nat_of_le_succ (fun m => (OMA.W225.mono m).2)
  have h3 : pell 3 ≤ pell (2*n+1) := hmono (by omega)
  have p3 : pell 3 = 5 := rfl
  have hg := OMA.W225.g_id (2*n)
  have hpow : ((-1 : ℤ))^(2*n) = 1 := by rw [pow_mul]; norm_num
  rw [hpow] at hg
  refine ⟨t^2 + t, 2, ?_, by norm_num, ?_, ?_⟩
  · have : 2 ≤ t := by linarith
    positivity
  · unfold x; rw [ht]; ring
  · unfold z
    have hx : pell (2*n+1) = 2*t+1 := ht
    rw [show 2*n+1 = 2*n+1 from rfl] at hg
    nlinarith [hg, hx]
