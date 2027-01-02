import OMAStatements.S_oeis_a235088_c2
import Mathlib

/-!
# Proof of `oeis-a235088-c2` (Geometric half-circle spiral model and Stephan, Barker, and Fried formulas)

- Part 1 (`parent_part`): Preserved from the parent proofs of `oeis-a235088` by `@agchua`
  (PR 24341), `@jacksundaynature` (PR 39151), and `@jeanibarz` (PR 117560, current proof on `main`).
- Part 2 (`geom_part`): Exact mod-4 closed form of `startPt` and `radius` for the half-circle
  spiral on centers `1, 2, 3, 4`, proving `radius k > 0`, unboundedness `∀ B, ∃ k, B < radius k`,
  and `spiralLen n = a n` for all `n : ℕ`.
- Part 3 (`spiral_part`): Transfers all five conjectures directly to `spiralLen` via `spiralLen = a`.

Credit: `@pankajarm`; extending `@agchua` (PR 24133, PR 24341), `@jacksundaynature` (PR 39151),
and `@jeanibarz` (PR 117560, current proof on `main`).
-/

namespace A235088C2

open OMA.S_oeis_a235088_c2 PowerSeries

private lemma d_formula (n : ℕ) : (d n : ℤ) = 4 * n + 1 + 2 * (-1) ^ n := by
  induction n with
  | zero => simp [d]
  | succ n ih =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp [d, pow_succ, pow_mul, show ∀ c, (2 * k + c) % 2 = c % 2 by omega, add_assoc] at ih ⊢ <;>
    linarith

private lemma a_formula (n : ℕ) : (a n : ℤ) = 1 - (-1) ^ n - n + 2 * n ^ 2 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rcases n with _ | n
    · simp [a]
    · simp [a, d_formula, pow_succ] at ih ⊢
      linarith

private lemma parent_part :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = 2 * ⌊((n : ℚ) - 1) ^ 2 / 4⌋ + 3 * ⌈(n : ℚ) ^ 2 / 2⌉) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = 1 - (-1) ^ n - n + 2 * n ^ 2) ∧
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) * ((PowerSeries.X - 1) ^ 3 * (PowerSeries.X + 1)) =
      -PowerSeries.X * (5 * PowerSeries.X ^ 2 + 3) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = 2 * n ^ 2 + n - 4 * ⌊(n : ℚ) / 2⌋) := by
  have fl (q : ℚ) (x : ℤ) (h1 : (x : ℚ) ≤ q) (h2 : q < x + 1) : ⌊q⌋ = x :=
    Int.floor_eq_iff.2 ⟨h1, h2⟩
  have cl (q : ℚ) (x : ℤ) (h1 : (x : ℚ) - 1 < q) (h2 : q ≤ x) : ⌈q⌉ = x :=
    Int.ceil_eq_iff.2 ⟨h1, h2⟩
  refine ⟨fun n _ => ?_, fun n _ => a_formula n, fun n hn => ?_, ?_, fun n _ => ?_⟩
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [a_formula,
        fl ((((2 * k : ℕ) : ℚ) - 1) ^ 2 / 4) (k ^ 2 - k)
          (by push_cast; linarith) (by push_cast; linarith),
        cl (((2 * k : ℕ) : ℚ) ^ 2 / 2) (2 * k ^ 2)
          (by push_cast; linarith) (by push_cast; linarith)]
      simp [pow_mul]
      ring
    · rw [a_formula,
        fl ((((2 * k + 1 : ℕ) : ℚ) - 1) ^ 2 / 4) (k ^ 2)
          (by push_cast; linarith) (by push_cast; linarith),
        cl (((2 * k + 1 : ℕ) : ℚ) ^ 2 / 2) (2 * k ^ 2 + 2 * k + 1)
          (by push_cast; linarith) (by push_cast; linarith)]
      simp [pow_mul, pow_succ]
      ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a_formula, pow_succ]
    ring
  · have Q' (n) : (a n : ℚ) = 1 - (-1) ^ n - n + 2 * n ^ 2 := mod_cast a_formula n
    simp only [← map_ofNat (C (R := ℚ))]
    ext n
    rcases n with _ | _ | _ | _ | n <;>
    simp [pow_succ, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, Q', coeff_X] <;>
    ring
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [a_formula, fl (((2 * k : ℕ) : ℚ) / 2) k (by push_cast; linarith) (by push_cast; linarith)]
      simp [pow_mul]
      ring
    · rw [a_formula,
        fl (((2 * k + 1 : ℕ) : ℚ) / 2) k (by push_cast; linarith) (by push_cast; linarith)]
      simp [pow_mul, pow_succ]
      ring

private lemma center_4q (q : ℕ) :
    center (4 * q) = 1 ∧ center (4 * q + 1) = 2 ∧
      center (4 * q + 2) = 3 ∧ center (4 * q + 3) = 4 := by
  unfold center
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma startPt_4q (q : ℕ) :
    startPt (4 * q) = 4 * (q : ℤ) + 2 ∧
    startPt (4 * q + 1) = -4 * (q : ℤ) ∧
    startPt (4 * q + 2) = 4 * (q : ℤ) + 4 ∧
    startPt (4 * q + 3) = 2 - 4 * (q : ℤ) := by
  induction q with
  | zero =>
    simp [startPt, center]
  | succ q ih =>
    have hc := center_4q q
    have h0 : startPt (4 * (q + 1)) = 4 * ((q + 1 : ℕ) : ℤ) + 2 := by
      have heq : 4 * (q + 1) = (4 * q + 3) + 1 := by omega
      rw [heq, startPt, hc.2.2.2, ih.2.2.2]
      push_cast
      ring
    have hc' := center_4q (q + 1)
    have h1 : startPt (4 * (q + 1) + 1) = -4 * ((q + 1 : ℕ) : ℤ) := by
      rw [startPt, hc'.1, h0]
      ring
    have h2 : startPt (4 * (q + 1) + 2) = 4 * ((q + 1 : ℕ) : ℤ) + 4 := by
      rw [startPt, hc'.2.1, h1]
      ring
    have h3 : startPt (4 * (q + 1) + 3) = 2 - 4 * ((q + 1 : ℕ) : ℤ) := by
      rw [startPt, hc'.2.2.1, h2]
      ring
    exact ⟨h0, h1, h2, h3⟩

private lemma radius_4q (q : ℕ) :
    radius (4 * q) = 4 * q + 1 ∧
    radius (4 * q + 1) = 4 * q + 2 ∧
    radius (4 * q + 2) = 4 * q + 1 ∧
    radius (4 * q + 3) = 4 * q + 2 := by
  have hc := center_4q q
  have hs := startPt_4q q
  unfold radius
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma radius_pair (m : ℕ) :
    radius (2 * m) + radius (2 * m + 1) = 8 * (m / 2) + 3 := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hr := radius_4q q
    have e1 : 2 * (2 * q) = 4 * q := by omega
    have e3 : 2 * q / 2 = q := by omega
    rw [e1, e3, hr.1, hr.2.1]
    omega
  · have hr := radius_4q q
    have e1 : 2 * (2 * q + 1) = 4 * q + 2 := by omega
    have e2 : 4 * q + 2 + 1 = 4 * q + 3 := by omega
    have e3 : (2 * q + 1) / 2 = q := by omega
    rw [e1, e2, e3, hr.2.2.1, hr.2.2.2]
    omega

private lemma spiralLen_eq_a (n : ℕ) : spiralLen n = a n := by
  have hz : (spiralLen n : ℤ) = (a n : ℤ) := by
    rw [a_formula]
    induction n with
    | zero => simp [spiralLen]
    | succ n ih =>
      have hstep : spiralLen (n + 1) = spiralLen n + (radius (2 * n) + radius (2 * n + 1)) := by
        unfold spiralLen
        have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      rw [hstep, radius_pair n]
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
      · have hd : 2 * q / 2 = q := by omega
        rw [hd]
        push_cast
        rw [ih]
        push_cast
        simp [pow_mul, pow_succ]
        ring
      · have hd : (2 * q + 1) / 2 = q := by omega
        rw [hd]
        push_cast
        rw [ih]
        push_cast
        simp [pow_mul, pow_succ]
        ring
  exact_mod_cast hz

private lemma radius_pos (k : ℕ) : 0 < radius k := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hr := radius_4q (k / 4)
  rcases hmod with h | h | h | h
  · have : k = 4 * (k / 4) := by omega
    rw [this, hr.1]; omega
  · have : k = 4 * (k / 4) + 1 := by omega
    rw [this, hr.2.1]; omega
  · have : k = 4 * (k / 4) + 2 := by omega
    rw [this, hr.2.2.1]; omega
  · have : k = 4 * (k / 4) + 3 := by omega
    rw [this, hr.2.2.2]; omega

private lemma radius_unbounded (B : ℕ) : ∃ k : ℕ, B < radius k := by
  refine ⟨4 * B, ?_⟩
  rw [(radius_4q B).1]
  omega

private lemma spiral_part :
    (∀ n : ℕ, 1 ≤ n →
      (spiralLen n : ℤ) = 2 * ⌊((n : ℚ) - 1) ^ 2 / 4⌋ + 3 * ⌈(n : ℚ) ^ 2 / 2⌉) ∧
    (∀ n : ℕ, 1 ≤ n → (spiralLen n : ℤ) = 1 - (-1) ^ n - n + 2 * n ^ 2) ∧
    (∀ n : ℕ, 5 ≤ n →
      (spiralLen n : ℤ) =
        2 * spiralLen (n - 1) - 2 * spiralLen (n - 3) + spiralLen (n - 4)) ∧
    PowerSeries.mk (fun n => (spiralLen n : ℚ)) *
        ((PowerSeries.X - 1) ^ 3 * (PowerSeries.X + 1)) =
      -PowerSeries.X * (5 * PowerSeries.X ^ 2 + 3) ∧
    (∀ n : ℕ, 1 ≤ n → (spiralLen n : ℤ) = 2 * n ^ 2 + n - 4 * ⌊(n : ℚ) / 2⌋) := by
  have heq : spiralLen = a := funext spiralLen_eq_a
  rw [heq]
  exact parent_part

end A235088C2

theorem OMA.solution : type_of% @OMA.S_oeis_a235088_c2.main :=
  ⟨A235088C2.parent_part, ⟨A235088C2.spiralLen_eq_a, A235088C2.radius_pos, A235088C2.radius_unbounded⟩,
    A235088C2.spiral_part⟩
