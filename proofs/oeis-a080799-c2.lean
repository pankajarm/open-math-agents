import OMAStatements.S_oeis_a080799_c2
import Mathlib

/-!
Proof of (i): the proof of @sobrien032 on upstream main, copied with the namespace renamed.
Proof of (ii): for m >= 2 the x+1 orbit passes from m to (m + 1) / 2 in one step (m even) or
two steps (m odd). Hence the seeds are the m with 6 * 2^k < m <= 7 * 2^k, k >= 1, the n-th
seed is 6 * 2^k + 1 + j where n + 1 = 2^k + j, and its step count is computed by induction on k.
-/

namespace O4a080799

open OMA.S_oeis_a080799_c2

theorem partI : (∀ n : ℕ, 0 < n → ∀ k : ℕ, ¬ hasTargetBlock 3 n k) ∧
    Odd (7 : ℕ) ∧ step 3 7 = 22 ∧
    (∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, hasTargetBlock 1 n k) := by
  have h22 : step 3 7 = 22 := by decide
  refine ⟨?_, ⟨3, by decide⟩, h22, ⟨13, by decide, 2, ?_⟩⟩
  · intro n _ k h
    have hnext : (step 3)^[k + 1] n = 22 := by
      rw [Function.iterate_succ_apply', h.1, h22]
    exact (by decide : (22 : ℕ) ≠ 8) (hnext.symm.trans h.2.1)
  · unfold hasTargetBlock
    decide

abbrev f : ℕ → ℕ := step 1

/-- The number of steps from `m` to `(m + 1) / 2`. -/
def d (m : ℕ) : ℕ := if m % 2 = 0 then 1 else 2

theorem f_even (m : ℕ) (h : m % 2 = 0) : f m = m / 2 := by simp [f, step, h]

theorem f_odd (m : ℕ) (h : m % 2 = 1) : f m = m + 1 := by simp [f, step, h]

theorem G (m : ℕ) (hm : 2 ≤ m) : f^[d m] m = (m + 1) / 2 ∧
    ∀ s, 0 < s → s < d m → f^[s] m ≠ 7 ∧ f^[s] m ≠ 1 := by
  unfold d
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · simp only [h, if_true]
    refine ⟨?_, fun s h1 h2 => by omega⟩
    simp only [Function.iterate_one, f_even m h]; omega
  · simp only [h, if_false, show (1 : ℕ) ≠ 0 from one_ne_zero]
    refine ⟨?_, fun s h1 h2 => ?_⟩
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        f_odd m h, f_even (m + 1) (by omega)]
    · obtain rfl : s = 1 := by omega
      simp only [Function.iterate_one, f_odd m h]; omega

theorem iter_zero (k : ℕ) : f^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem iter_one (k : ℕ) : f^[k] 1 = 1 ∨ f^[k] 1 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> decide

theorem seed_step (m : ℕ) (hm : 2 ≤ m) : IsSeed m ↔ (m + 1) / 2 = 7 ∨ IsSeed ((m + 1) / 2) := by
  obtain ⟨h1, h2⟩ := G m hm
  have hd : 0 < d m := by unfold d; split_ifs <;> omega
  constructor
  · rintro ⟨k, hk, hk7⟩
    rcases lt_trichotomy k (d m) with hlt | rfl | hgt
    · exact absurd hk7 (h2 k hk hlt).1
    · left; rw [← h1, hk7]
    · right
      refine ⟨k - d m, by omega, ?_⟩
      rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hk7]
  · rintro (h | ⟨k, hk, hk7⟩)
    · exact ⟨d m, hd, h1.trans h⟩
    · exact ⟨k + d m, by omega, by rw [Function.iterate_add_apply, h1, hk7]⟩

theorem seed_iff (m : ℕ) : IsSeed m ↔ ∃ k, 1 ≤ k ∧ 6 * 2 ^ k < m ∧ m ≤ 7 * 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hm | hm
  · constructor
    · rintro ⟨k, -, hk⟩
      interval_cases m
      · rw [iter_zero] at hk; omega
      · rcases iter_one k with h | h <;> (change (step 1)^[k] 1 = _ at h; omega)
    · rintro ⟨k, hk, h1, -⟩
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  · rw [seed_step m hm, ih _ (by omega)]
    constructor
    · rintro (h | ⟨k, hk, h1, h2⟩)
      · exact ⟨1, le_rfl, by omega, by omega⟩
      · refine ⟨k + 1, by omega, ?_, ?_⟩ <;> rw [pow_succ] <;> omega
    · rintro ⟨k, hk, h1, h2⟩
      obtain ⟨k, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ] at h1 h2
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · left; simp at h1 h2; omega
      · right; exact ⟨k, hk0, by omega, by omega⟩

open Classical in
theorem count_block (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) (hb : ∀ i < b, p (a + i)) :
    Nat.count p (a + b) = Nat.count p a + b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← add_assoc, Nat.count_succ, ih (fun i hi => hb i (by omega)), if_pos (hb b (by omega))]
    ring

theorem count_gap (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) (hb : ∀ i < b, ¬ p (a + i)) :
    Nat.count p (a + b) = Nat.count p a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← add_assoc, Nat.count_succ, ih (fun i hi => hb i (by omega)), if_neg (hb b (by omega))]
    ring

theorem seed_block (k j : ℕ) (hk : 1 ≤ k) (hj : j < 2 ^ k) : IsSeed (6 * 2 ^ k + 1 + j) :=
  (seed_iff _).2 ⟨k, hk, by omega, by omega⟩

theorem not_seed_gap (k i : ℕ) (hi : i < 5 * 2 ^ k) : ¬ IsSeed (7 * 2 ^ k + 1 + i) := by
  rw [seed_iff]
  rintro ⟨k', hk', h1, h2⟩
  rcases Nat.lt_or_ge k k' with h | h
  · have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega
  · have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega

open Classical in
theorem count_start (k : ℕ) (hk : 1 ≤ k) : Nat.count IsSeed (6 * 2 ^ k + 1) = 2 ^ k - 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have : ∀ i < 13, ¬ IsSeed (0 + i) := by
      intro i hi
      rw [seed_iff]
      rintro ⟨k', hk', h1, -⟩
      have : 2 ^ 1 ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) hk'
      omega
    have := count_gap IsSeed 0 13 this
    simpa using this
  | succ k hk ih =>
    have e1 := count_block IsSeed (6 * 2 ^ k + 1) (2 ^ k)
      (fun i hi => seed_block k i hk hi)
    have e2 := count_gap IsSeed (6 * 2 ^ k + 1 + 2 ^ k) (5 * 2 ^ k)
      (fun i hi => by
        rw [show 6 * 2 ^ k + 1 + 2 ^ k + i = 7 * 2 ^ k + 1 + i by ring]
        exact not_seed_gap k i hi)
    have hp : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [show 6 * 2 ^ (k + 1) + 1 = 6 * 2 ^ k + 1 + 2 ^ k + 5 * 2 ^ k by rw [pow_succ]; ring,
      e2, e1, ih, pow_succ]
    omega

open Classical in
theorem nth_seed (k j : ℕ) (hk : 1 ≤ k) (hj : j < 2 ^ k) :
    Nat.nth IsSeed (2 ^ k - 2 + j) = 6 * 2 ^ k + 1 + j := by
  have e := count_block IsSeed (6 * 2 ^ k + 1) j
    (fun i hi => seed_block k i hk (by omega))
  rw [count_start k hk] at e
  rw [← e]
  exact Nat.nth_count (seed_block k j hk hj)

theorem binZeros_step (k j : ℕ) (hj : j < 2 ^ (k + 1)) :
    binZeros (2 ^ (k + 1) + j) = binZeros (2 ^ k + j / 2) + (if j % 2 = 0 then 1 else 0) := by
  unfold binZeros
  have hpos : 0 < 2 ^ (k + 1) + j := by positivity
  rw [Nat.digits_def' (by norm_num) hpos]
  have h1 : (2 ^ (k + 1) + j) % 2 = j % 2 := by rw [pow_succ]; omega
  have h2 : (2 ^ (k + 1) + j) / 2 = 2 ^ k + j / 2 := by rw [pow_succ]; omega
  rw [h1, h2, List.count_cons]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]

theorem binZeros_pow (k : ℕ) : binZeros (2 ^ k + 0) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [binZeros_step k 0 (by positivity)]
    simpa using ih

/-- The step count of the seed `6 * 2^k + 1 + j`. -/
theorem steps_block (k : ℕ) : ∀ j < 2 ^ k,
    f^[binZeros (2 ^ k + j) + k + 4] (6 * 2 ^ k + 1 + j) = 1 ∧
    ∀ s < binZeros (2 ^ k + j) + k + 4, f^[s] (6 * 2 ^ k + 1 + j) ≠ 1 := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by simpa using hj
    refine ⟨by decide, fun s hs => ?_⟩
    have : binZeros (2 ^ 0 + 0) = 0 := by decide
    rw [this] at hs
    interval_cases s <;> decide
  | succ k ih =>
    intro j hj
    have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hj2 : j / 2 < 2 ^ k := by omega
    obtain ⟨ih1, ih2⟩ := ih (j / 2) hj2
    set m := 6 * 2 ^ (k + 1) + 1 + j with hm
    have hm2 : 2 ≤ m := by omega
    obtain ⟨g1, g2⟩ := G m hm2
    have hc : (m + 1) / 2 = 6 * 2 ^ k + 1 + j / 2 := by omega
    have hdm : d m = if j % 2 = 0 then 2 else 1 := by
      unfold d
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega
    have hV : binZeros (2 ^ (k + 1) + j) + (k + 1) + 4 =
        (binZeros (2 ^ k + j / 2) + k + 4) + d m := by
      rw [binZeros_step k j hj, hdm]
      split_ifs <;> omega
    rw [hV]
    refine ⟨by rw [Function.iterate_add_apply, g1, hc, ih1], fun s hs => ?_⟩
    rcases Nat.lt_or_ge s (d m) with h | h
    · rcases Nat.eq_zero_or_pos s with rfl | h0
      · simp only [Function.iterate_zero, id]; omega
      · exact (g2 s h0 h).2
    · have : f^[s] m = f^[s - d m] ((m + 1) / 2) := by
        rw [← g1, ← Function.iterate_add_apply, Nat.sub_add_cancel h]
      rw [this, hc]
      exact ih2 _ (by omega)

theorem stepsToOne_eq (m t : ℕ) (h1 : f^[t] m = 1) (h2 : ∀ s < t, f^[s] m ≠ 1) :
    stepsToOne m = t := by
  unfold stepsToOne
  apply le_antisymm (Nat.sInf_le (show t ∈ {k | (step 1)^[k] m = 1} from h1))
  apply le_csInf ⟨t, h1⟩
  intro s hs
  by_contra hlt
  exact h2 s (by omega) hs

theorem partII (n : ℕ) (hn : 1 ≤ n) : a n = binZeros (n + 1) + Nat.log 2 (n + 1) + 4 := by
  set k := Nat.log 2 (n + 1) with hk
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using (by omega : 2 ≤ n + 1))
  have hlo : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  set j := n + 1 - 2 ^ k with hj
  have hjlt : j < 2 ^ k := by rw [pow_succ] at hhi; omega
  have hidx : n - 1 = 2 ^ k - 2 + j := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    omega
  have hn1 : n + 1 = 2 ^ k + j := by omega
  unfold a
  rw [hidx, nth_seed k j hk1 hjlt, hn1]
  obtain ⟨s1, s2⟩ := steps_block k j hjlt
  exact stepsToOne_eq _ _ s1 s2

end O4a080799

theorem OMA.solution : type_of% @OMA.S_oeis_a080799_c2.main :=
  ⟨O4a080799.partI, O4a080799.partII⟩
