import OMAStatements.S_oeis_a008865_c2
import Mathlib

namespace A8865
open OMA.S_oeis_a008865_c2

lemma inner {n i : ℕ} (hn : 2 ≤ n) (hi : i < n ^ 2) :
    ∑ k ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ k * (((i / n ^ k : ℕ) : ℤ) - (n : ℤ) * ((i / n ^ (k + 1) : ℕ) : ℤ))
      = (i : ℤ) - (n + 1) * ((i / n : ℕ) : ℤ) := by
  have h0 : ∀ k, 2 ≤ k → i / n ^ k = 0 := fun k hk =>
    Nat.div_eq_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) hk))
  rcases i with _ | i
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · have := h0 2 le_rfl
      simp only [zero_add, pow_zero, pow_one, Nat.div_one, this, Nat.reduceAdd]
      push_cast
      ring
    · intro k _
      rw [h0 (k + 1 + 1) (by omega), h0 (k + 1 + 1 + 1) (by omega)]
      simp

lemma closed {n : ℕ} (hn : 2 ≤ n) : ∀ m : ℕ, m < n ^ 2 →
    2 * f m n = (((m % n : ℕ) : ℤ) - (m / n : ℕ)) * (((m % n : ℕ) : ℤ) - (m / n : ℕ) + 1)
      + ((m / n : ℕ) : ℤ) * (n - ((m / n : ℕ) : ℤ) - 1) * (n + 1) := by
  intro m
  induction m with
  | zero => intro _; simp [f]
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have e : f (m + 1) n = f m n + (((m + 1 : ℕ) : ℤ) - (n + 1) * (((m + 1) / n : ℕ) : ℤ)) := by
      rw [← inner hn hm]
      unfold f
      rw [Finset.sum_range_succ]
    rw [e, mul_add, h]
    have d1 : ((n : ℤ) * (m / n : ℕ) + (m % n : ℕ) : ℤ) = m := by exact_mod_cast Nat.div_add_mod m n
    have hlt := Nat.mod_lt m (show 0 < n by omega)
    have d2 := Nat.div_add_mod m n
    have hu : ∀ q r : ℕ, r + n * q = m + 1 → r < n → (m + 1) / n = q ∧ (m + 1) % n = r :=
      fun q r h1 h2 => (Nat.div_mod_unique (by omega)).mpr ⟨h1, h2⟩
    clear h e ih
    generalize m / n = q at *
    generalize m % n = s at *
    by_cases hc : s + 1 = n
    · obtain ⟨h1, h2⟩ := hu (q + 1) 0 (by rw [mul_add, mul_one]; omega) (by omega)
      rw [h1, h2, Nat.cast_add m 1, ← d1, ← hc]
      push_cast
      ring
    · obtain ⟨h1, h2⟩ := hu q (s + 1) (by omega) (by omega)
      rw [h1, h2, Nat.cast_add m 1, ← d1]
      push_cast
      ring

lemma first (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, (m : ℤ) = a n ∧ IsLeast {m : ℕ | 1 ≤ m ∧ f m n = 0} m := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  have hv : (t + 2) ^ 2 - 2 = (t + 2) * (t + 1) + t := by
    have : (t + 2) ^ 2 = (t + 2) * (t + 1) + t + 2 := by ring
    omega
  refine ⟨(t + 2) * (t + 1) + t, by unfold a; push_cast; ring, ⟨by nlinarith, ?_⟩, ?_⟩
  · have h := closed hn ((t + 2) * (t + 1) + t) (by nlinarith)
    have q : ((t + 2) * (t + 1) + t) / (t + 2) = t + 1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    have r : ((t + 2) * (t + 1) + t) % (t + 2) = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [q, r] at h
    push_cast at h
    have : (2 : ℤ) * f ((t + 2) * (t + 1) + t) (t + 2) = 0 := by rw [h]; ring
    linarith
  · rintro m ⟨hm1, hm0⟩
    by_contra hlt
    push Not at hlt
    have h := closed hn m (by nlinarith)
    rw [hm0] at h
    have d := Nat.div_add_mod m (t + 2)
    have hs := Nat.mod_lt m (show 0 < t + 2 by omega)
    generalize m / (t + 2) = q at *
    generalize m % (t + 2) = s at *
    have hq : q ≤ t + 1 := by
      by_contra hq
      push Not at hq
      have : (t + 2) * (t + 2) ≤ (t + 2) * q := Nat.mul_le_mul_left _ hq
      nlinarith
    have h1 : 0 ≤ ((s : ℤ) - q) * ((s : ℤ) - q + 1) := by
      rcases le_or_gt (q : ℤ) s with h | h
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hq' : (q : ℤ) ≤ t + 1 := by exact_mod_cast hq
    have h2 : 0 ≤ (q : ℤ) * (((t + 2 : ℕ) : ℤ) - q - 1) := by
      push_cast
      exact mul_nonneg (by positivity) (by linarith)
    have h3 := mul_nonneg h2 (show (0 : ℤ) ≤ ((t + 2 : ℕ) : ℤ) + 1 by positivity)
    have e1 : ((s : ℤ) - q) * ((s : ℤ) - q + 1) = 0 := by linarith
    have e2 : (q : ℤ) * (((t + 2 : ℕ) : ℤ) - q - 1) * (((t + 2 : ℕ) : ℤ) + 1) = 0 := by linarith
    have hpos : (((t + 2 : ℕ) : ℤ) + 1) ≠ 0 := by positivity
    have e3 := (mul_eq_zero.mp e2).resolve_right hpos
    push_cast at e3
    rcases mul_eq_zero.mp e3 with h | h <;> rcases mul_eq_zero.mp e1 with h' | h'
    · have : q = 0 := by omega
      have : s = 0 := by omega
      subst_vars; simp at hm1
    · omega
    · have : q = t + 1 := by omega
      have : s = t + 1 := by omega
      subst_vars; omega
    · have : q = t + 1 := by omega
      have : s = t := by omega
      subst_vars; omega

lemma second (n : ℕ) (hn : 3 ≤ n) :
    ∃ N k : ℕ, (N : ℤ) = a n ∧ k + 2 ≤ N ∧
        N.choose k < N.choose (k + 1) ∧ N.choose (k + 1) < N.choose (k + 2) ∧
        N.choose k + N.choose (k + 2) = 2 * N.choose (k + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, t ^ 2 + 5 * t = 2 * u := by
    have : Even (t ^ 2 + 5 * t) := by
      have h := Nat.even_mul_succ_self t
      have e : t ^ 2 + 5 * t = t * (t + 1) + 2 * (2 * t) := by ring
      rw [e]; exact h.add (even_two_mul _)
    exact this.two_dvd
  have huz : (t : ℤ) ^ 2 + 5 * t = 2 * u := by exact_mod_cast hu
  -- N = t^2 + 6t + 7 = 2u + t + 7, k = u + 1
  have h1 := Nat.choose_succ_right_eq (2 * u + t + 7) (u + 1)
  have h2 := Nat.choose_succ_right_eq (2 * u + t + 7) (u + 1 + 1)
  have hp : 0 < (2 * u + t + 7).choose (u + 1 + 1) := Nat.choose_pos (by omega)
  rw [show 2 * u + t + 7 - (u + 1) = u + t + 6 by omega] at h1
  rw [show 2 * u + t + 7 - (u + 1 + 1) = u + t + 5 by omega] at h2
  refine ⟨2 * u + t + 7, u + 1, by unfold a; push_cast; linarith, by omega, ?_⟩
  rw [show u + 1 + 2 = u + 1 + 1 + 1 from rfl]
  generalize (2 * u + t + 7).choose (u + 1 + 1 + 1) = z at *
  generalize (2 * u + t + 7).choose (u + 1 + 1) = y at *
  generalize (2 * u + t + 7).choose (u + 1) = x at *
  have g1 : (t + 3) * x = (t + 1) * y := by
    have : (t + 4) * ((t + 3) * x) = (t + 4) * ((t + 1) * y) := by
      have a1 : (t + 4) * (t + 3) = 2 * (u + t + 6) := by nlinarith
      have a2 : (t + 4) * (t + 1) = 2 * (u + 1 + 1) := by nlinarith
      rw [← mul_assoc, ← mul_assoc, a1, a2]; linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have g2 : (t + 3) * z = (t + 5) * y := by
    have : (t + 2) * ((t + 3) * z) = (t + 2) * ((t + 5) * y) := by
      have a1 : (t + 2) * (t + 3) = 2 * (u + 1 + 1 + 1) := by nlinarith
      have a2 : (t + 2) * (t + 5) = 2 * (u + t + 5) := by nlinarith
      rw [← mul_assoc, ← mul_assoc, a1, a2]; linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have := Nat.mul_le_mul_left (t + 3) h
    nlinarith
  · by_contra h
    push Not at h
    have := Nat.mul_le_mul_left (t + 3) h
    nlinarith
  · have : (t + 3) * (x + z) = (t + 3) * (2 * y) := by
      rw [mul_add, g1, g2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this

end A8865

theorem OMA.solution : type_of% @OMA.S_oeis_a008865_c2.main :=
  ⟨A8865.first, A8865.second⟩
