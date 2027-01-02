import OMAStatements.S_oeis_a152939_c2
import Mathlib

/-!
Proof of the A152939 completing edition.

Part (i) is the proof now on upstream main (PR 47511 by @romechenko, a shorter version of the
proof of PR 27855 by @agchua), copied with the namespaces renamed. Its idea, from that file: with
r = sqrt((d - aa)^2 + 4bc) the Maple value R lambda^3 + S delta^3 is a polynomial Q(aa, b, c, d);
with g(i) = F(i - 1) the four quantities are linear in g(j), g(j+1), g(j+2), and the cubic form
satisfies the order 4 recurrence.

Parts (ii) to (v): the edges of G_n are labelled by the 16 cycle edges and the 3n path edges; an
edge covering is a Boolean function on the labels. Each inner path vertex forbids two consecutive
unused path edges, and each cycle vertex needs a used cycle edge or, at an attachment vertex, the
used end edge of its path. So the covering splits into four cycle blocks and three path blocks
that interact only through the six end bits of the paths. A cycle block has 7, 8 or 9 choices
(0, 1 or 2 attachment vertices covered from outside) and a path of m + 1 edges with end bits x, y
has g(m + x + y) choices (a Fibonacci count, by removing the first edge). Summing over the 64
choices of end bits gives a polynomial in g(m), g(m+1), g(m+2) that equals Q at n = m + 1.
-/

namespace A152939C2P

open OMA.S_oeis_a152939_c2

theorem fib_nat (i : ℕ) : fibR (i : ℤ) = (Nat.fib i : ℝ) := by
  unfold fibR
  rw [if_pos (Int.natCast_nonneg i), Int.toNat_natCast]

theorem fib_neg_one : fibR (-1) = 1 := by
  unfold fibR
  rw [if_neg (show ¬ ((0 : ℤ) ≤ -1) by norm_num), show (-(-1 : ℤ)).toNat = 1 from rfl]
  norm_num

theorem hL : lucR (2 * 2) = 7 := by
  unfold lucR
  rw [show (2 * 2 - 1 : ℤ) = ((3 : ℕ) : ℤ) by norm_num,
    show (2 * 2 + 1 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, fib_nat, fib_nat]
  norm_num

theorem hF6 : fibR (2 * 2 + 2) = 8 := by
  rw [show (2 * 2 + 2 : ℤ) = ((6 : ℕ) : ℤ) by norm_num, fib_nat]
  norm_num

theorem hF4 : fibR (2 + 2) ^ 2 = 9 := by
  rw [show (2 + 2 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, fib_nat]
  norm_num

theorem alg (A B C D r : ℝ) (hr2 : r ^ 2 = (D - A) ^ 2 + 4 * B * C) (hr0 : r ≠ 0) :
    (((D + A + r) * (1 / 2) - D) * 7 + B * 8) / (2 * ((D + A + r) * (1 / 2)) - D - A) *
        ((D + A + r) * (1 / 2)) ^ 3 +
      (((D + A + r) * (1 / 2) - A) * 7 - B * 8) / (2 * ((D + A + r) * (1 / 2)) - D - A) *
        ((D + A - r) * (1 / 2)) ^ 3 =
      7 * ((A + D) * ((A + D) ^ 2 - 2 * (A * D - B * C)) - D * ((A + D) ^ 2 - (A * D - B * C))) +
        B * 8 * ((A + D) ^ 2 - (A * D - B * C)) := by
  have hden : 2 * ((D + A + r) * (1 / 2)) - D - A = r := by ring
  rw [hden]
  have hR : (((D + A + r) * (1 / 2) - D) * 7 + B * 8) / r * r =
      ((D + A + r) * (1 / 2) - D) * 7 + B * 8 := div_mul_cancel₀ _ hr0
  have hS : (((D + A + r) * (1 / 2) - A) * 7 - B * 8) / r * r =
      ((D + A + r) * (1 / 2) - A) * 7 - B * 8 := div_mul_cancel₀ _ hr0
  have h1 : ((((D + A + r) * (1 / 2) - D) * 7 + B * 8) / r * ((D + A + r) * (1 / 2)) ^ 3 +
      (((D + A + r) * (1 / 2) - A) * 7 - B * 8) / r * ((D + A - r) * (1 / 2)) ^ 3 -
        (7 * ((A + D) * ((A + D) ^ 2 - 2 * (A * D - B * C)) -
          D * ((A + D) ^ 2 - (A * D - B * C))) +
          B * 8 * ((A + D) ^ 2 - (A * D - B * C)))) * r = 0 := by
    linear_combination ((D + A + r) * (1 / 2)) ^ 3 * hR + ((D + A - r) * (1 / 2)) ^ 3 * hS +
      (r * (7 * (D + 2 * A) / 4 + 2 * B)) * hr2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hr0)

theorem closed (n : ℤ) (A B C D : ℝ) (hA : aa 2 n = A) (hB : bb 2 n = B) (hC : cc 2 n = C)
    (hD : dd 2 n = D) (hpos : 0 < (D - A) ^ 2 + 4 * B * C) :
    RR 2 n * lamb 2 n ^ 3 + SS 2 n * delt 2 n ^ 3 =
      7 * ((A + D) * ((A + D) ^ 2 - 2 * (A * D - B * C)) - D * ((A + D) ^ 2 - (A * D - B * C))) +
        B * 8 * ((A + D) ^ 2 - (A * D - B * C)) := by
  unfold RR SS lamb delt
  rw [hL, hF6, hA, hB, hC, hD]
  exact alg A B C D _ (Real.sq_sqrt hpos.le) (Real.sqrt_pos.mpr hpos).ne'

end A152939C2P

open OMA.S_oeis_a152939_c2 A152939C2P in
theorem A152939C2P.partI : (∀ n : ℕ, 5 ≤ n →
      a n = 3 * a (n - 1) + 6 * a (n - 2) - 3 * a (n - 3) - a (n - 4)) ∧
    PowerSeries.mk a * ((1 + PowerSeries.X - PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2)) =
      PowerSeries.X * (29153 + 22190 * PowerSeries.X - 17480 * PowerSeries.X ^ 2 -
        4977 * PowerSeries.X ^ 3) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : ℕ, g i = fibR ((i : ℤ) - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ A B C D : ℝ, Q A B C D =
      7 * ((A + D) * ((A + D) ^ 2 - 2 * (A * D - B * C)) - D * ((A + D) ^ 2 - (A * D - B * C))) +
        B * 8 * ((A + D) ^ 2 - (A * D - B * C)) := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ j : ℕ, P j =
      Q (7 * g j + 8 * g (j + 1)) (7 * g (j + 1) + 8 * g (j + 2)) (8 * g j + 9 * g (j + 1))
        (8 * g (j + 1) + 9 * g (j + 2)) := ⟨_, fun _ => rfl⟩
  have g_zero : g 0 = 1 := by
    rw [hg, show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num]
    exact fib_neg_one
  have g_succ : ∀ i : ℕ, g (i + 1) = (Nat.fib i : ℝ) := by
    intro i
    rw [hg, show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega]
    exact fib_nat i
  have g_rec : ∀ i : ℕ, g (i + 2) = g (i + 1) + g i := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [show g (0 + 2) = g (1 + 1) from rfl, g_succ 1, g_succ 0, g_zero]
      norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
      rw [show g (k + 1 + 2) = g (k + 2 + 1) from rfl, g_succ (k + 2), g_succ (k + 1),
        g_succ k, Nat.fib_add_two]
      push_cast
      ring
  have g_nonneg : ∀ i : ℕ, 0 ≤ g i := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [g_zero]
      norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
      rw [g_succ]
      exact Nat.cast_nonneg _
  have g_pos2 : ∀ i : ℕ, 1 ≤ g (i + 2) := by
    intro i
    have h := g_succ (i + 1)
    rw [show i + 1 + 1 = i + 2 by omega] at h
    rw [h]
    have h1 : 1 ≤ Nat.fib (i + 1) := by
      have h0 := Nat.fib_pos.mpr (show 0 < i + 1 by omega)
      omega
    exact_mod_cast h1
  have a_succ : ∀ j : ℕ, a (j + 1) = P j := by
    intro j
    have e1 : fibR (((j + 1 : ℕ) : ℤ) - 2) = g j := by
      rw [hg, show ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 by omega]
    have e2 : fibR (((j + 1 : ℕ) : ℤ) - 1) = g (j + 1) := (hg (j + 1)).symm
    have e3 : fibR ((j + 1 : ℕ) : ℤ) = g (j + 2) := by
      rw [hg, show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by omega]
    have haa : aa 2 ((j + 1 : ℕ) : ℤ) = 7 * g j + 8 * g (j + 1) := by
      unfold aa
      rw [hL, hF6, e1, e2]
    have hbb : bb 2 ((j + 1 : ℕ) : ℤ) = 7 * g (j + 1) + 8 * g (j + 2) := by
      unfold bb
      rw [hL, hF6, e2, e3]
    have hcc : cc 2 ((j + 1 : ℕ) : ℤ) = 8 * g j + 9 * g (j + 1) := by
      unfold cc
      rw [hF6, hF4, e1, e2]
    have hdd : dd 2 ((j + 1 : ℕ) : ℤ) = 8 * g (j + 1) + 9 * g (j + 2) := by
      unfold dd
      rw [hF6, hF4, e2, e3]
    have hpos : 0 < (8 * g (j + 1) + 9 * g (j + 2) - (7 * g j + 8 * g (j + 1))) ^ 2 +
        4 * (7 * g (j + 1) + 8 * g (j + 2)) * (8 * g j + 9 * g (j + 1)) := by
      have q0 := g_nonneg j
      have q1 := g_nonneg (j + 1)
      have q2 := g_pos2 j
      have q3 := g_rec j
      have hB : 0 < 7 * g (j + 1) + 8 * g (j + 2) := by linarith
      have hC : 0 < 8 * g j + 9 * g (j + 1) := by linarith
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by norm_num) hB) hC)
    rw [hP, a, if_neg (show ¬ (j + 1 = 0) by omega), closed _ _ _ _ _ haa hbb hcc hdd hpos, hQ]
  have P_rec : ∀ j : ℕ,
      P (j + 4) = 3 * P (j + 3) + 6 * P (j + 2) - 3 * P (j + 1) - P j := by
    intro j
    have h2 := g_rec j
    have h3 := g_rec (j + 1)
    rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega] at h3
    have h4 := g_rec (j + 2)
    rw [show j + 2 + 2 = j + 4 by omega, show j + 2 + 1 = j + 3 by omega] at h4
    have h5 := g_rec (j + 3)
    rw [show j + 3 + 2 = j + 5 by omega, show j + 3 + 1 = j + 4 by omega] at h5
    have h6 := g_rec (j + 4)
    rw [show j + 4 + 2 = j + 6 by omega, show j + 4 + 1 = j + 5 by omega] at h6
    have e2 : g (j + 2) = g j + g (j + 1) := by linarith
    have e3 : g (j + 3) = g j + 2 * g (j + 1) := by linarith
    have e4 : g (j + 4) = 2 * g j + 3 * g (j + 1) := by linarith
    have e5 : g (j + 5) = 3 * g j + 5 * g (j + 1) := by linarith
    have e6 : g (j + 6) = 5 * g j + 8 * g (j + 1) := by linarith
    rw [hP (j + 4), hP (j + 3), hP (j + 2), hP (j + 1), hP j,
      show j + 4 + 1 = j + 5 by omega, show j + 4 + 2 = j + 6 by omega,
      show j + 3 + 1 = j + 4 by omega, show j + 3 + 2 = j + 5 by omega,
      show j + 2 + 1 = j + 3 by omega, show j + 2 + 2 = j + 4 by omega,
      show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega]
    simp only [hQ, e2, e3, e4, e5, e6]
    ring
  have a_rec : ∀ n : ℕ, 5 ≤ n →
      a n = 3 * a (n - 1) + 6 * a (n - 2) - 3 * a (n - 3) - a (n - 4) := by
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ n)
    rw [show j + 5 - 1 = j + 3 + 1 by omega, show j + 5 - 2 = j + 2 + 1 by omega,
      show j + 5 - 3 = j + 1 + 1 by omega, show j + 5 - 4 = j + 1 by omega,
      show j + 5 = j + 4 + 1 by omega, a_succ (j + 4), a_succ (j + 3), a_succ (j + 2),
      a_succ (j + 1), a_succ j]
    exact P_rec j
  have gv1 : g 1 = 0 := by
    have h := g_succ 0
    norm_num at h
    exact h
  have gv2 : g 2 = 1 := by
    have h := g_succ 1
    norm_num at h
    exact h
  have gv3 : g 3 = 1 := by
    have h := g_succ 2
    norm_num at h
    exact h
  have gv4 : g 4 = 2 := by
    have h := g_succ 3
    norm_num at h
    exact h
  have gv5 : g 5 = 3 := by
    have h := g_succ 4
    norm_num at h
    exact h
  have a0 : a 0 = 0 := by
    rw [a, if_pos rfl]
  have a1 : a 1 = 29153 := by
    have h := a_succ 0
    rw [hP, hQ] at h
    norm_num [g_zero, gv1, gv2] at h
    exact h
  have a2 : a 2 = 109649 := by
    have h := a_succ 1
    rw [hP, hQ] at h
    norm_num [gv1, gv2, gv3] at h
    exact h
  have a3 : a 3 = 486385 := by
    have h := a_succ 2
    rw [hP, hQ] at h
    norm_num [gv2, gv3, gv4] at h
    exact h
  have a4 : a 4 = 2024613 := by
    have h := a_succ 3
    rw [hP, hQ] at h
    norm_num [gv3, gv4, gv5] at h
    exact h
  refine ⟨a_rec, ?_⟩
  have e : PowerSeries.mk a * ((1 + PowerSeries.X - PowerSeries.X ^ 2) *
      (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2)) =
      PowerSeries.mk a
        - (PowerSeries.C : ℝ →+* PowerSeries ℝ) 3 * (PowerSeries.mk a * PowerSeries.X ^ 1)
        - (PowerSeries.C : ℝ →+* PowerSeries ℝ) 6 * (PowerSeries.mk a * PowerSeries.X ^ 2)
        + (PowerSeries.C : ℝ →+* PowerSeries ℝ) 3 * (PowerSeries.mk a * PowerSeries.X ^ 3)
        + PowerSeries.mk a * PowerSeries.X ^ 4 := by
    simp only [map_ofNat]
    ring
  have e2 : (PowerSeries.X * (29153 + 22190 * PowerSeries.X - 17480 * PowerSeries.X ^ 2 -
      4977 * PowerSeries.X ^ 3) : PowerSeries ℝ) =
      PowerSeries.X ^ 1 * (PowerSeries.C : ℝ →+* PowerSeries ℝ) 29153
        + PowerSeries.X ^ 2 * (PowerSeries.C : ℝ →+* PowerSeries ℝ) 22190
        - PowerSeries.X ^ 3 * (PowerSeries.C : ℝ →+* PowerSeries ℝ) 17480
        - PowerSeries.X ^ 4 * (PowerSeries.C : ℝ →+* PowerSeries ℝ) 4977 := by
    simp only [map_ofNat]
    ring
  rw [e, e2]
  ext m
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m <;> norm_num [a0, a1, a2, a3, a4]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ m)
    simp (disch := omega) only [if_pos, if_neg, a_rec (k + 5) (by omega)]
    ring

namespace A152939C2P
open OMA.S_oeis_a152939_c2

noncomputable def gR (i : ℕ) : ℝ := fibR ((i : ℤ) - 1)

noncomputable def Qf (A B C D : ℝ) : ℝ :=
  7 * ((A + D) * ((A + D) ^ 2 - 2 * (A * D - B * C)) - D * ((A + D) ^ 2 - (A * D - B * C))) +
    B * 8 * ((A + D) ^ 2 - (A * D - B * C))

theorem gR_zero : gR 0 = 1 := by
  rw [gR, show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num]
  exact fib_neg_one

theorem gR_succ (i : ℕ) : gR (i + 1) = (Nat.fib i : ℝ) := by
  rw [gR, show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega]
  exact fib_nat i

theorem gR_nonneg (i : ℕ) : 0 ≤ gR i := by
  rcases i with _ | k
  · rw [gR_zero]; norm_num
  · rw [gR_succ]; exact Nat.cast_nonneg _

theorem gR_pos2 (i : ℕ) : 1 ≤ gR (i + 2) := by
  rw [gR_succ (i + 1)]
  have h1 : 1 ≤ Nat.fib (i + 1) := Nat.fib_pos.mpr (by omega)
  exact_mod_cast h1

theorem gR_rec (i : ℕ) : gR (i + 2) = gR (i + 1) + gR i := by
  rcases i with _ | k
  · rw [gR_succ 1, gR_succ 0, gR_zero]; norm_num
  · rw [gR_succ (k + 2), gR_succ (k + 1), gR_succ k, Nat.fib_add_two]
    push_cast
    ring

theorem a_succ_eq (j : ℕ) : a (j + 1) =
    Qf (7 * gR j + 8 * gR (j + 1)) (7 * gR (j + 1) + 8 * gR (j + 2)) (8 * gR j + 9 * gR (j + 1))
      (8 * gR (j + 1) + 9 * gR (j + 2)) := by
  have e1 : fibR (((j + 1 : ℕ) : ℤ) - 2) = gR j := by
    rw [gR, show ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 by omega]
  have e2 : fibR (((j + 1 : ℕ) : ℤ) - 1) = gR (j + 1) := rfl
  have e3 : fibR ((j + 1 : ℕ) : ℤ) = gR (j + 2) := by
    rw [gR, show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by omega]
  have haa : aa 2 ((j + 1 : ℕ) : ℤ) = 7 * gR j + 8 * gR (j + 1) := by
    unfold aa
    rw [hL, hF6, e1, e2]
  have hbb : bb 2 ((j + 1 : ℕ) : ℤ) = 7 * gR (j + 1) + 8 * gR (j + 2) := by
    unfold bb
    rw [hL, hF6, e2, e3]
  have hcc : cc 2 ((j + 1 : ℕ) : ℤ) = 8 * gR j + 9 * gR (j + 1) := by
    unfold cc
    rw [hF6, hF4, e1, e2]
  have hdd : dd 2 ((j + 1 : ℕ) : ℤ) = 8 * gR (j + 1) + 9 * gR (j + 2) := by
    unfold dd
    rw [hF6, hF4, e2, e3]
  have hpos : 0 < (8 * gR (j + 1) + 9 * gR (j + 2) - (7 * gR j + 8 * gR (j + 1))) ^ 2 +
      4 * (7 * gR (j + 1) + 8 * gR (j + 2)) * (8 * gR j + 9 * gR (j + 1)) := by
    have q0 := gR_nonneg j
    have q1 := gR_nonneg (j + 1)
    have q2 := gR_pos2 j
    have hB : 0 < 7 * gR (j + 1) + 8 * gR (j + 2) := by linarith
    have hC : 0 < 8 * gR j + 9 * gR (j + 1) := by
      have := gR_rec j
      linarith
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by norm_num) hB) hC)
  rw [a, if_neg (show ¬ (j + 1 = 0) by omega), closed _ _ _ _ _ haa hbb hcc hdd hpos, Qf]

/-! The combinatorial part: n = m + 1. -/

theorem pv_eq_inl (m : ℕ) (i : Fin 3) (k : ℕ) (i' : Fin 4) (j : Fin 4) :
    pathVertex (m + 1) i k = Sum.inl (i', j) ↔
      (k = 0 ∧ i' = i.castSucc ∧ j = 2) ∨ (m + 1 ≤ k ∧ i' = i.succ ∧ j = 0) := by
  unfold pathVertex
  split_ifs with h0 h1
  · subst h0; simp [eq_comm]
  · simp; omega
  · simp [eq_comm]; omega

theorem pv_eq_inr (m : ℕ) (i : Fin 3) (k : ℕ) (i' : Fin 3) (t : Fin m) :
    pathVertex (m + 1) i k = Sum.inr (i', t) ↔ i' = i ∧ k = t.1 + 1 := by
  unfold pathVertex
  split_ifs with h0 h1
  · simp; omega
  · simp [Fin.ext_iff, eq_comm]; omega
  · simp; omega

theorem pv_inj (m : ℕ) (i i' : Fin 3) (k k' : ℕ) (hk : k ≤ m + 1) (hk' : k' ≤ m + 1)
    (h : pathVertex (m + 1) i k = pathVertex (m + 1) i' k') : i = i' ∧ k = k' := by
  unfold pathVertex at h
  split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega


/-- Edge labels: the cycle edges (i, j) and the path edges (i, k), k < m + 1. -/
abbrev L (m : ℕ) : Type := (Fin 4 × Fin 4) ⊕ (Fin 3 × Fin (m + 1))

def lab (m : ℕ) : L m → Sym2 (V (m + 1))
  | Sum.inl (i, j) => s(Sum.inl (i, j), Sum.inl (i, j + 1))
  | Sum.inr (i, k) => s(pathVertex (m + 1) i k, pathVertex (m + 1) i (k + 1))

theorem cyc_ne (m : ℕ) (i j : Fin 4) : (Sum.inl (i, j) : V (m + 1)) ≠ Sum.inl (i, j + 1) := by
  simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
  revert j; decide

theorem path_ne (m : ℕ) (i : Fin 3) (k : ℕ) (hk : k < m + 1) :
    pathVertex (m + 1) i k ≠ pathVertex (m + 1) i (k + 1) := by
  intro h
  have := pv_inj m i i k (k + 1) (by omega) (by omega) h
  omega

theorem edgeSet_eq (m : ℕ) : (graph (m + 1)).edgeSet = Set.range (lab m) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
  simp only [SimpleGraph.mem_edgeSet, graph, SimpleGraph.fromRel_adj, Set.mem_range]
  constructor
  · rintro ⟨-, (⟨i, j, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩) | (⟨i, j, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩)⟩
    · exact ⟨Sum.inl (i, j), rfl⟩
    · exact ⟨Sum.inr (i, ⟨k, hk⟩), rfl⟩
    · exact ⟨Sum.inl (i, j), Sym2.eq_swap⟩
    · exact ⟨Sum.inr (i, ⟨k, hk⟩), Sym2.eq_swap⟩
  · rintro ⟨l, hl⟩
    rcases l with ⟨i, j⟩ | ⟨i, k⟩
    · rcases Sym2.eq_iff.1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨cyc_ne m i j, Or.inl (Or.inl ⟨i, j, rfl, rfl⟩)⟩
      · exact ⟨(cyc_ne m i j).symm, Or.inr (Or.inl ⟨i, j, rfl, rfl⟩)⟩
    · rcases Sym2.eq_iff.1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨path_ne m i k k.2, Or.inl (Or.inr ⟨i, k, k.2, rfl, rfl⟩)⟩
      · exact ⟨(path_ne m i k k.2).symm, Or.inr (Or.inr ⟨i, k, k.2, rfl, rfl⟩)⟩

theorem lab_inj (m : ℕ) : Function.Injective (lab m) := by
  rintro (⟨i, j⟩ | ⟨i, k⟩) (⟨i', j'⟩ | ⟨i', k'⟩) h <;> simp only [lab, Sym2.eq_iff] at h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
      rw [h1.1, h1.2]
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      have key : ∀ x : Fin 4, x + 1 + 1 ≠ x := by decide
      exact absurd h2.2 (key j')
  · exfalso
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [eq_comm, pv_eq_inl] at h1 h2
      rcases h1 with ⟨hk, rfl, -⟩ | ⟨hk, -, -⟩ <;> rcases h2 with ⟨hk2, -, -⟩ | ⟨hk2, h3, -⟩
      all_goals first | omega | (simp [Fin.ext_iff] at h3)
    · rw [eq_comm, pv_eq_inl] at h1 h2
      rcases h1 with ⟨hk, h3, -⟩ | ⟨hk, h3, -⟩ <;> rcases h2 with ⟨hk2, h4, -⟩ | ⟨hk2, h4, -⟩
      all_goals first | omega | (rw [h4] at h3; simp [Fin.ext_iff] at h3)
  · exfalso
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pv_eq_inl] at h1 h2
      rcases h1 with ⟨hk, rfl, -⟩ | ⟨hk, -, -⟩ <;> rcases h2 with ⟨hk2, -, -⟩ | ⟨hk2, h3, -⟩
      all_goals first | omega | (simp [Fin.ext_iff] at h3)
    · rw [pv_eq_inl] at h1 h2
      rcases h1 with ⟨hk, h3, -⟩ | ⟨hk, h3, -⟩ <;> rcases h2 with ⟨hk2, h4, -⟩ | ⟨hk2, h4, -⟩
      all_goals first | omega | (rw [h4] at h3; simp [Fin.ext_iff] at h3)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, hk⟩ := pv_inj m i i' k k' (by omega) (by omega) h1
      rw [Fin.ext hk]
    · have a1 := pv_inj m i i' k (k' + 1) (by omega) (by omega) h1
      have a2 := pv_inj m i i' (k + 1) k' (by omega) (by omega) h2
      omega


open Classical in
/-- Edge coverings of G_(m+1) as Boolean functions on the edge labels. -/
noncomputable def eqv1 (m : ℕ) :
    {S : Set (Sym2 (V (m + 1))) // IsEdgeCovering (graph (m + 1)) S} ≃
      {f : L m → Bool // ∀ v, ∃ l, f l = true ∧ v ∈ lab m l} where
  toFun S := ⟨fun l => decide (lab m l ∈ S.1), by
    intro v
    obtain ⟨e, he, hv⟩ := S.2.2 v
    have he' : e ∈ Set.range (lab m) := edgeSet_eq m ▸ S.2.1 he
    obtain ⟨l, rfl⟩ := he'
    exact ⟨l, by simpa using he, hv⟩⟩
  invFun f := ⟨lab m '' {l | f.1 l = true}, by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, _, rfl⟩
      rw [edgeSet_eq]
      exact ⟨l, rfl⟩
    · intro v
      obtain ⟨l, hl, hv⟩ := f.2 v
      exact ⟨_, ⟨l, hl, rfl⟩, hv⟩⟩
  left_inv S := by
    apply Subtype.ext
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact hl
    · intro he
      have he' : e ∈ Set.range (lab m) := edgeSet_eq m ▸ S.2.1 he
      obtain ⟨l, rfl⟩ := he'
      exact ⟨l, he, rfl⟩
  right_inv f := by
    apply Subtype.ext
    funext l
    simp [(lab_inj m).eq_iff]


theorem mem_pv0 (m : ℕ) (i : Fin 3) :
    (Sum.inl (i.castSucc, 2) : V (m + 1)) = pathVertex (m + 1) i 0 := by
  rw [eq_comm, pv_eq_inl]; simp

theorem mem_pvtop (m : ℕ) (i : Fin 3) :
    (Sum.inl (i.succ, 0) : V (m + 1)) = pathVertex (m + 1) i (m + 1) := by
  rw [eq_comm, pv_eq_inl]; simp

theorem covA (m : ℕ) (f : L m → Bool) (i0 j0 : Fin 4) :
    (∃ l, f l = true ∧ (Sum.inl (i0, j0) : V (m + 1)) ∈ lab m l) ↔
      f (.inl (i0, j0)) = true ∨ f (.inl (i0, j0 - 1)) = true ∨
        (j0 = 2 ∧ ∃ i : Fin 3, i.castSucc = i0 ∧ f (.inr (i, 0)) = true) ∨
        (j0 = 0 ∧ ∃ i : Fin 3, i.succ = i0 ∧ f (.inr (i, Fin.last m)) = true) := by
  constructor
  · rintro ⟨⟨i, j⟩ | ⟨i, k⟩, hf, hv⟩
    · simp only [lab, Sym2.mem_iff, Sum.inl.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hf
      · right; left; simpa using hf
    · simp only [lab, Sym2.mem_iff] at hv
      rcases hv with hv | hv <;> rw [eq_comm, pv_eq_inl] at hv
      · rcases hv with ⟨hk, rfl, rfl⟩ | ⟨hk, -, -⟩
        · have : k = 0 := Fin.ext hk
          subst this
          exact Or.inr (Or.inr (Or.inl ⟨rfl, i, rfl, hf⟩))
        · have := k.2; omega
      · rcases hv with ⟨hk, -, -⟩ | ⟨hk, rfl, rfl⟩
        · simp at hk
        · have : k = Fin.last m := Fin.ext (by have := k.2; simp; omega)
          subst this
          exact Or.inr (Or.inr (Or.inr ⟨rfl, i, rfl, hf⟩))
  · rintro (h | h | ⟨rfl, i, rfl, h⟩ | ⟨rfl, i, rfl, h⟩)
    · exact ⟨_, h, by simp [lab]⟩
    · exact ⟨.inl (i0, j0 - 1), h, by simp [lab]⟩
    · refine ⟨.inr (i, 0), h, ?_⟩
      simp only [lab, Sym2.mem_iff]
      left
      simpa using mem_pv0 m i
    · refine ⟨.inr (i, Fin.last m), h, ?_⟩
      simp only [lab, Sym2.mem_iff]
      right
      simpa using mem_pvtop m i

theorem covB (m : ℕ) (f : L m → Bool) (i0 : Fin 3) (t : Fin m) :
    (∃ l, f l = true ∧ (Sum.inr (i0, t) : V (m + 1)) ∈ lab m l) ↔
      f (.inr (i0, t.castSucc)) = true ∨ f (.inr (i0, t.succ)) = true := by
  constructor
  · rintro ⟨⟨i, j⟩ | ⟨i, k⟩, hf, hv⟩
    · simp [lab] at hv
    · simp only [lab, Sym2.mem_iff] at hv
      rcases hv with hv | hv <;> rw [eq_comm, pv_eq_inr] at hv
      · obtain ⟨rfl, hk⟩ := hv
        have : k = t.succ := Fin.ext (by simp [hk])
        subst this
        exact Or.inr hf
      · obtain ⟨rfl, hk⟩ := hv
        have : k = t.castSucc := Fin.ext (by simp; omega)
        subst this
        exact Or.inl hf
  · rintro (h | h)
    · refine ⟨_, h, ?_⟩
      simp only [lab, Sym2.mem_iff]
      right
      rw [eq_comm, pv_eq_inr]; simp
    · refine ⟨_, h, ?_⟩
      simp only [lab, Sym2.mem_iff]
      left
      rw [eq_comm, pv_eq_inr]; simp

abbrev Am (c : Fin 4 → Bool) (y x : Bool) : Prop :=
  (c 0 || c 3 || y) = true ∧ (c 1 || c 0) = true ∧ (c 2 || c 1 || x) = true ∧ (c 3 || c 2) = true

abbrev Np {m : ℕ} (p : Fin (m + 1) → Bool) : Prop :=
  ∀ k : Fin m, (p k.castSucc || p k.succ) = true

abbrev Tup (m : ℕ) : Type :=
  (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) × (Fin 4 → Bool) ×
    (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)

abbrev Dec (m : ℕ) (d : Tup m) : Prop :=
  Am d.1 false (d.2.2.2.2.1 0) ∧ Am d.2.1 (d.2.2.2.2.1 (Fin.last m)) (d.2.2.2.2.2.1 0) ∧
    Am d.2.2.1 (d.2.2.2.2.2.1 (Fin.last m)) (d.2.2.2.2.2.2 0) ∧
    Am d.2.2.2.1 (d.2.2.2.2.2.2 (Fin.last m)) false ∧
    Np d.2.2.2.2.1 ∧ Np d.2.2.2.2.2.1 ∧ Np d.2.2.2.2.2.2

def E (m : ℕ) : (L m → Bool) ≃ Tup m where
  toFun f := (fun j => f (.inl (0, j)), fun j => f (.inl (1, j)), fun j => f (.inl (2, j)),
    fun j => f (.inl (3, j)), fun k => f (.inr (0, k)), fun k => f (.inr (1, k)),
    fun k => f (.inr (2, k)))
  invFun d l := match l with
    | .inl (i, j) => ![d.1, d.2.1, d.2.2.1, d.2.2.2.1] i j
    | .inr (i, k) => ![d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2] i k
  left_inv f := by
    funext l
    rcases l with ⟨i, j⟩ | ⟨i, k⟩ <;> fin_cases i <;> rfl
  right_inv d := rfl

theorem fin4_neg_one : (-1 : Fin 4) = 3 := rfl

theorem cov_iff (m : ℕ) (f : L m → Bool) :
    (∀ v, ∃ l, f l = true ∧ v ∈ lab m l) ↔ Dec m (E m f) := by
  rw [Sum.forall, Prod.forall, Prod.forall]
  simp only [covA, covB]
  simp only [Fin.forall_fin_succ, Fin.exists_fin_succ]
  simp [fin4_neg_one, Dec, E, Am, Np, or_assoc, and_assoc]


abbrev Cyc (y x : Bool) : Type := {c : Fin 4 → Bool // Am c y x}

abbrev Path (m : ℕ) (x y : Bool) : Type :=
  {p : Fin (m + 1) → Bool // Np p ∧ p 0 = x ∧ p (Fin.last m) = y}

abbrev SigT (m : ℕ) : Type := Σ b : Bool × Bool × Bool × Bool × Bool × Bool,
  Cyc false b.1 × Path m b.1 b.2.1 × Cyc b.2.1 b.2.2.1 × Path m b.2.2.1 b.2.2.2.1 ×
    Cyc b.2.2.2.1 b.2.2.2.2.1 × Path m b.2.2.2.2.1 b.2.2.2.2.2 × Cyc b.2.2.2.2.2 false

def eqv2 (m : ℕ) : {d : Tup m // Dec m d} ≃ SigT m where
  toFun d := ⟨(d.1.2.2.2.2.1 0, d.1.2.2.2.2.1 (Fin.last m), d.1.2.2.2.2.2.1 0,
      d.1.2.2.2.2.2.1 (Fin.last m), d.1.2.2.2.2.2.2 0, d.1.2.2.2.2.2.2 (Fin.last m)),
    ⟨d.1.1, d.2.1⟩, ⟨d.1.2.2.2.2.1, d.2.2.2.2.2.1, rfl, rfl⟩, ⟨d.1.2.1, d.2.2.1⟩,
    ⟨d.1.2.2.2.2.2.1, d.2.2.2.2.2.2.1, rfl, rfl⟩, ⟨d.1.2.2.1, d.2.2.2.1⟩,
    ⟨d.1.2.2.2.2.2.2, d.2.2.2.2.2.2.2, rfl, rfl⟩, ⟨d.1.2.2.2.1, d.2.2.2.2.1⟩⟩
  invFun s := ⟨(s.2.1.1, s.2.2.2.1.1, s.2.2.2.2.2.1.1, s.2.2.2.2.2.2.2.1, s.2.2.1.1,
      s.2.2.2.2.1.1, s.2.2.2.2.2.2.1.1), by
    obtain ⟨⟨x1, y1, x2, y2, x3, y3⟩, ⟨c0, h0⟩, ⟨p0, n0, e1, e2⟩, ⟨c1, h1⟩, ⟨p1, n1, e3, e4⟩,
      ⟨c2, h2⟩, ⟨p2, n2, e5, e6⟩, ⟨c3, h3⟩⟩ := s
    simp only at e1 e2 e3 e4 e5 e6 h0 h1 h2 h3 ⊢
    subst e1 e2 e3 e4 e5 e6
    exact ⟨h0, h1, h2, h3, n0, n1, n2⟩⟩
  left_inv d := by
    rcases d with ⟨⟨c0, c1, c2, c3, p0, p1, p2⟩, h⟩
    rfl
  right_inv s := by
    obtain ⟨⟨x1, y1, x2, y2, x3, y3⟩, ⟨c0, h0⟩, ⟨p0, n0, e1, e2⟩, ⟨c1, h1⟩, ⟨p1, n1, e3, e4⟩,
      ⟨c2, h2⟩, ⟨p2, n2, e5, e6⟩, ⟨c3, h3⟩⟩ := s
    simp only at e1 e2 e3 e4 e5 e6 h0 h1 h2 h3
    subst e1 e2 e3 e4 e5 e6
    rfl

theorem card_cyc (y x : Bool) : Fintype.card (Cyc y x) = 7 + y.toNat + x.toNat := by
  cases y <;> cases x <;> decide

def gN : ℕ → ℕ
  | 0 => 1
  | i + 1 => Nat.fib i

theorem gN_rec (i : ℕ) : gN (i + 2) = gN i + gN (i + 1) := by
  rcases i with _ | k
  · rfl
  · simp only [gN]
    rw [Nat.fib_add_two]

theorem gN_cast (i : ℕ) : (gN i : ℝ) = gR i := by
  rcases i with _ | k
  · rw [gR_zero]; simp [gN]
  · rw [gR_succ]; simp [gN]

theorem np_cons (m : ℕ) (x : Bool) (q : Fin (m + 1) → Bool) :
    Np (Fin.cons x q : Fin (m + 2) → Bool) ↔ (x || q 0) = true ∧ Np q := by
  simp only [Np, Fin.forall_fin_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

def pathCons (m : ℕ) (x y : Bool) :
    Path (m + 1) x y ≃ {q : Fin (m + 1) → Bool // (x || q 0) = true ∧ Np q ∧ q (Fin.last m) = y} where
  toFun p := ⟨Fin.tail p.1, by
    obtain ⟨p, hN, h0, hl⟩ := p
    have hp : p = Fin.cons x (Fin.tail p) := by rw [← h0]; exact (Fin.cons_self_tail p).symm
    rw [hp, np_cons] at hN
    exact ⟨hN.1, hN.2, (congrArg p (Fin.succ_last m)).trans hl⟩⟩
  invFun q := ⟨Fin.cons x q.1, by
    obtain ⟨q, h1, hN, hl⟩ := q
    refine ⟨(np_cons m x q).2 ⟨h1, hN⟩, rfl, ?_⟩
    rw [← Fin.succ_last, Fin.cons_succ]
    exact hl⟩
  left_inv p := by
    obtain ⟨p, hN, h0, hl⟩ := p
    apply Subtype.ext
    simp only
    rw [← h0]
    exact Fin.cons_self_tail p
  right_inv q := by
    apply Subtype.ext
    simp

def splitEquiv (m : ℕ) (y : Bool) :
    {q : Fin (m + 1) → Bool // (true || q 0) = true ∧ Np q ∧ q (Fin.last m) = y} ≃
      Path m false y ⊕ Path m true y where
  toFun q := if h : q.1 0 = true then Sum.inr ⟨q.1, q.2.2.1, h, q.2.2.2⟩
    else Sum.inl ⟨q.1, q.2.2.1, by simpa using h, q.2.2.2⟩
  invFun s := match s with
    | Sum.inl q => ⟨q.1, rfl, q.2.1, q.2.2.2⟩
    | Sum.inr q => ⟨q.1, rfl, q.2.1, q.2.2.2⟩
  left_inv q := by
    by_cases h : q.1 0 = true <;> simp [h]
  right_inv s := by
    rcases s with ⟨q, h1, h2, h3⟩ | ⟨q, h1, h2, h3⟩ <;> simp [h2]

theorem card_path (m : ℕ) (x y : Bool) :
    Fintype.card (Path m x y) = gN (m + x.toNat + y.toNat) := by
  induction m generalizing x with
  | zero => cases x <;> cases y <;> decide
  | succ m ih =>
    rw [Fintype.card_congr (pathCons m x y)]
    cases x
    · have e : {q : Fin (m + 1) → Bool // (false || q 0) = true ∧ Np q ∧ q (Fin.last m) = y} ≃
          Path m true y := Equiv.subtypeEquivRight (fun q => by simp; tauto)
      rw [Fintype.card_congr e, ih]
      simp only [Bool.toNat_true, Bool.toNat_false]
    · rw [Fintype.card_congr (splitEquiv m y), Fintype.card_sum, ih, ih]
      simp only [Bool.toNat_true, Bool.toNat_false]
      rw [show m + 1 + 1 + y.toNat = (m + y.toNat) + 2 by omega, gN_rec]
      congr 1 <;> congr 1 <;> omega

theorem count_nat (m : ℕ) : numEdgeCoverings (m + 1) = Fintype.card (SigT m) := by
  rw [numEdgeCoverings, Nat.card_congr ((eqv1 m).trans (((E m).subtypeEquiv (cov_iff m)).trans
    (eqv2 m))), Nat.card_eq_fintype_card]


theorem count_real (m : ℕ) : (numEdgeCoverings (m + 1) : ℝ) = a (m + 1) := by
  rw [count_nat, a_succ_eq, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_cyc, card_path, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.toNat_true, Bool.toNat_false, add_zero]
  push_cast
  simp only [gN_cast]
  have h2 : gR (m + 1 + 1) = gR (m + 1) + gR m := gR_rec m
  simp only [h2, Qf]
  ring

theorem gvals : gR 0 = 1 ∧ gR 1 = 0 ∧ gR 2 = 1 ∧ gR 3 = 1 ∧ gR 4 = 2 ∧ gR 5 = 3 ∧ gR 6 = 5 := by
  refine ⟨gR_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1 : ℕ) = 0 + 1 from rfl, gR_succ, show Nat.fib 0 = 0 from rfl]; norm_num
  · rw [show (2 : ℕ) = 1 + 1 from rfl, gR_succ, show Nat.fib 1 = 1 from rfl]; norm_num
  · rw [show (3 : ℕ) = 2 + 1 from rfl, gR_succ, show Nat.fib 2 = 1 from rfl]; norm_num
  · rw [show (4 : ℕ) = 3 + 1 from rfl, gR_succ, show Nat.fib 3 = 2 from rfl]; norm_num
  · rw [show (5 : ℕ) = 4 + 1 from rfl, gR_succ, show Nat.fib 4 = 3 from rfl]; norm_num
  · rw [show (6 : ℕ) = 5 + 1 from rfl, gR_succ, show Nat.fib 5 = 5 from rfl]; norm_num

end A152939C2P

open OMA.S_oeis_a152939_c2 A152939C2P in
theorem OMA.solution : type_of% @OMA.S_oeis_a152939_c2.main := by
  have hI := A152939C2P.partI
  have hc : ∀ n : ℕ, 1 ≤ n → (numEdgeCoverings n : ℝ) = a n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact count_real m
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := gvals
  have v : ∀ j : ℕ, j ≤ 4 → (numEdgeCoverings (j + 1) : ℝ) = Qf (7 * gR j + 8 * gR (j + 1))
      (7 * gR (j + 1) + 8 * gR (j + 2)) (8 * gR j + 9 * gR (j + 1))
      (8 * gR (j + 1) + 9 * gR (j + 2)) := fun j _ => by rw [count_real, a_succ_eq]
  have v1 := v 0 (by norm_num)
  have v2 := v 1 (by norm_num)
  have v3 := v 2 (by norm_num)
  have v4 := v 3 (by norm_num)
  have v5 := v 4 (by norm_num)
  norm_num [Qf, g0, g1, g2, g3, g4, g5, g6] at v1 v2 v3 v4 v5
  refine ⟨hI, hc, ⟨by exact_mod_cast v1, by exact_mod_cast v2, by exact_mod_cast v3,
    by exact_mod_cast v4, by exact_mod_cast v5⟩, ?_, ?_⟩
  · intro n hn
    have h := hI.1 n hn
    rw [← hc n (by omega), ← hc (n - 1) (by omega), ← hc (n - 2) (by omega),
      ← hc (n - 3) (by omega), ← hc (n - 4) (by omega)] at h
    exact_mod_cast h
  · have e : PowerSeries.mk (fun n => if n = 0 then (0 : ℝ) else (numEdgeCoverings n : ℝ)) =
        PowerSeries.mk a := by
      congr 1
      funext n
      split_ifs with h
      · subst h
        simp [a]
      · exact hc n (by omega)
    rw [e]
    exact hI.2
