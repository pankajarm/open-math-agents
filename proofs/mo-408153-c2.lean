import OMAStatements.S_mo_408153_c2
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_408153_c2

namespace PolynomialLogs

private theorem multiple {a m : ℤ} {f : ℤ → ℤ} (h : LogLaw a f m) (n : ℕ) :
    m ∣ f (a ^ n) - (n : ℤ) * f a := by
  induction n with
  | zero =>
    have hz := h 0 0
    simpa using hz
  | succ n ih =>
    have ht := dvd_add (h n 1) ih
    rw [pow_one] at ht
    rw [show f (a ^ (n + 1)) - ((n + 1 : ℕ) : ℤ) * f a =
        (f (a ^ (n + 1)) - f (a ^ n) - f a) + (f (a ^ n) - (n : ℤ) * f a) by
      push_cast
      ring]
    exact ht

private theorem delta_dvd (a : ℤ) (N n : ℕ) :
    a ^ N - 1 ∣ (a ^ n) ^ N - 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact sub_one_dvd_pow_sub_one _ _

private theorem gen_law (a : ℤ) (N : ℕ) :
    LogLaw a (fun x => x ^ N - 1) ((a ^ N - 1) ^ 2) := by
  intro i j
  change (a ^ N - 1) ^ 2 ∣ ((a ^ (i + j)) ^ N - 1) - ((a ^ i) ^ N - 1) - ((a ^ j) ^ N - 1)
  rw [pow_add, mul_pow, pow_two]
  rw [show (a ^ i) ^ N * (a ^ j) ^ N - 1 - ((a ^ i) ^ N - 1) - ((a ^ j) ^ N - 1) =
      ((a ^ i) ^ N - 1) * ((a ^ j) ^ N - 1) by ring]
  exact mul_dvd_mul (delta_dvd a N i) (delta_dvd a N j)

-- Repetition is needed only after some initial power. No coprimality is required.
private theorem repeat_residue (a : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ i N : ℕ, 0 < N ∧ (d : ℤ) ∣ a ^ i * (a ^ N - 1) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let f := fun n : ℕ => ((a ^ n : ℤ) : ZMod d)
  obtain ⟨m, n, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i, j, hij, eq⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact ⟨m, n, hmn, h⟩
    · exact ⟨n, m, hnm, h.symm⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have div := (ZMod.intCast_eq_intCast_iff_dvd_sub (a ^ i) (a ^ (i + r + 1)) d).mp eq
  rw [Nat.add_assoc, pow_add, ← mul_sub_one] at div
  exact ⟨i, r + 1, Nat.succ_pos _, div⟩

private theorem clear_value (P : Polynomial ℤ) (a : ℤ) (d : ℕ) (hd : 0 < d)
    (h : LogLaw a (fun x => P.eval x) d) :
    ∃ N : ℕ, 0 < N ∧ (d : ℤ) ∣ (a ^ N - 1) * P.eval a := by
  obtain ⟨i, N, pos, rep⟩ := repeat_residue a d hd
  have factor : a ^ i ∣ P.eval (a ^ (i + 1)) - P.eval (a ^ i) := by
    apply dvd_trans _ (Polynomial.sub_dvd_eval_sub _ _ _)
    rw [pow_succ]
    exact dvd_sub (dvd_mul_right _ _) (dvd_refl _)
  have h0 := h i 1
  rw [pow_one] at h0
  obtain ⟨b, hb⟩ := factor
  obtain ⟨c, hc⟩ := rep
  obtain ⟨e, he⟩ := h0
  refine ⟨N, pos, b * c - (a ^ N - 1) * e, ?_⟩
  linear_combination (a ^ N - 1) * hb + b * hc - (a ^ N - 1) * he

end PolynomialLogs

open PolynomialLogs

theorem OMA.solution : type_of% @OMA.S_mo_408153_c2.main := by
  intro a ha
  constructor
  · intro N pos
    exact ⟨sub_pos.mpr (one_lt_pow₀ ha pos.ne'), delta_dvd a N,
      fun _ h => by simpa only [pow_one] using h 1, gen_law a N⟩
  intro P d hd h
  obtain ⟨N, pos, k, hk⟩ := clear_value P a d hd h
  refine ⟨N, k, pos, ?_⟩
  intro n
  obtain ⟨u, hu⟩ := multiple h n
  obtain ⟨v, hv⟩ := multiple (gen_law a N) n
  refine ⟨u - k * v, ?_⟩
  linear_combination (a ^ N - 1) ^ 2 * hu - (d : ℤ) * k * hv +
    (n : ℤ) * (a ^ N - 1) * hk
