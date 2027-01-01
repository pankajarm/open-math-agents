import OMAStatements.S_oeis_a047972_c2
import Mathlib

namespace WG47972
open OMA.S_oeis_a047972_c2

lemma pp (n : ℕ) : (prime n).Prime := Nat.prime_nth_prime _

lemma form (n : ℕ) :
    (a n : ℤ) = min ((prime n : ℤ) - ((prime n).sqrt : ℤ) ^ 2) ((((prime n).sqrt : ℤ) + 1) ^ 2 - prime n) := by
  unfold a
  generalize prime n = p
  have h1 : (p.sqrt : ℤ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have h2 : (p : ℤ) < ((p.sqrt : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' p
  generalize p.sqrt = r at h1 h2
  obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty fun k : ℕ => ((p : ℤ) - (k : ℤ) ^ 2).natAbs)
  have l1 := Nat.sInf_le (Set.mem_range_self (f := fun k : ℕ => ((p : ℤ) - (k : ℤ) ^ 2).natAbs) r)
  have l2 := Nat.sInf_le (Set.mem_range_self (f := fun k : ℕ => ((p : ℤ) - (k : ℤ) ^ 2).natAbs) (r+1))
  simp only at hk l1 l2
  push_cast at l2
  have hk2 : (k:ℤ)^2 ≤ (r:ℤ)^2 ∨ ((r:ℤ)+1)^2 ≤ (k:ℤ)^2 := by
    rcases le_or_gt k r with h | h
    · left; exact_mod_cast Nat.pow_le_pow_left h 2
    · right; exact_mod_cast Nat.pow_le_pow_left h 2
  generalize sInf (Set.range fun k : ℕ => ((p : ℤ) - (k : ℤ) ^ 2).natAbs) = s at *
  generalize (k:ℤ)^2 = K at *
  generalize (r:ℤ)^2 = R at *
  generalize ((r:ℤ)+1)^2 = S at *
  omega

lemma all (n : ℕ) : a n ≤ (prime n).sqrt ∧
      (a n = (prime n).sqrt ↔ prime n = 2 ∨ prime n = (prime n).sqrt ^ 2 + (prime n).sqrt + 1) := by
  have f := form n
  have hp := pp n
  have h1 : (prime n).sqrt ^ 2 ≤ prime n := Nat.sqrt_le' _
  have hq : prime n = 2 → (prime n).sqrt = 1 := by
    intro h; rw [h]; exact (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  have hq2 : prime n = 2 → (prime n).sqrt ^ 2 = 1 := by
    intro h; rw [hq h]; norm_num
  have hr : prime n = (prime n).sqrt ^ 2 + (prime n).sqrt → prime n = 2 := by
    intro h
    rw [show (prime n).sqrt ^ 2 + (prime n).sqrt = (prime n).sqrt * ((prime n).sqrt + 1) by ring] at h
    rw [h] at hp
    rcases Nat.prime_mul_iff.1 hp with ⟨-, h'⟩ | ⟨-, h'⟩
    · have : (prime n).sqrt = 0 := by omega
      rw [this] at h; exact absurd (pp n) (by rw [h]; norm_num)
    · rw [h'] at h; omega
  have e : (((prime n).sqrt : ℤ) + 1) ^ 2 = ((prime n).sqrt : ℤ) ^ 2 + 2 * (prime n).sqrt + 1 := by ring
  have e' : ((prime n).sqrt : ℤ) ^ 2 = (((prime n).sqrt ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [e, e'] at f
  generalize (prime n).sqrt ^ 2 = R at *
  constructor
  · omega
  · constructor
    · intro h
      have : prime n = R + (prime n).sqrt ∨ prime n = R + (prime n).sqrt + 1 := by omega
      rcases this with h | h
      · exact Or.inl (hr h)
      · exact Or.inr h
    · rintro (h | h)
      · have := hq h
        have hR := hq2 h
        omega
      · omega

lemma lt (n : ℕ) : (a n : ℝ) < Real.sqrt (prime n) := by
  rw [Real.lt_sqrt (by positivity)]
  have h1 : (prime n).sqrt ^ 2 ≤ prime n := Nat.sqrt_le' _
  have h2 : (prime n).sqrt ^ 2 ≠ prime n := fun h => by
    have := pp n
    rw [← h] at this
    exact Nat.Prime.not_prime_pow le_rfl this
  have h3 : (a n)^2 ≤ (prime n).sqrt ^ 2 := Nat.pow_le_pow_left (all n).1 2
  exact_mod_cast (by omega : (a n)^2 < prime n)

lemma pr (n q c r : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = n - 1) (h1 : r ^ 2 ≤ q) (h2 : q < (r+1)^2)
    (h : (c:ℤ) = min ((q:ℤ) - r^2) ((r+1)^2 - q)) : a n = c := by
  have e : prime n = q := by rw [prime, ← hc]; exact Nat.nth_count hq
  have s : q.sqrt = r := (Nat.eq_sqrt'.2 ⟨h1, h2⟩).symm
  have f := form n
  rw [e, s, ← h] at f
  exact_mod_cast f

end WG47972

theorem OMA.solution : type_of% @OMA.S_oeis_a047972_c2.main := by
  refine ⟨fun n _ => ⟨WG47972.form n, WG47972.lt n, (WG47972.all n).1, (WG47972.all n).2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact WG47972.pr 1 2 1 1 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact WG47972.pr 2 3 1 1 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact WG47972.pr 3 5 1 2 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact WG47972.pr 4 7 2 2 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact WG47972.pr 5 11 2 3 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact WG47972.pr 6 13 3 3 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
  · exact WG47972.pr 7 17 1 4 (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)
