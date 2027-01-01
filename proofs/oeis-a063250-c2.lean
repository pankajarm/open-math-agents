import OMAStatements.S_oeis_a063250_c2
import Mathlib

/-!
Route.

Part (ii) is the earlier edition's theorem; the lemmas down to `result` are the proof on main
(proofs/oeis-a063250.lean, for the statement by @LDJAI; marcusbuffett's proof, upstream PR 57344,
shortened by AmfixXx), copied word for word into this namespace (only the statement of `result` is
written out).

Part (i) is this edition's. For n > 0 with binary digits d :: rest, `rotR n = n / 2 + 2^L * d`,
where L is the number of binary digits of n / 2. The fixed points are exactly the n with n + 1 a
power of 2. For other n, `a (rotR n) = a (n / 2)`: for even n, `rotR n = n / 2`; for odd n, a 1 is
put above the L digits of n / 2, which does not change `a` (`a_shift`, by induction on L). So
`a (rotR n) = a n - 1` off the fixed points, and by induction on `a n` the `(a n)`-th iterate is the
first fixed point; hence `steps n = a n`. Part (iii) follows from (i) and (ii).
-/

namespace OMA.P_oeis_a063250_c2

open OMA.S_oeis_a063250_c2
open Classical

def M (n : ℕ) : Prop := ∃ t, n + 1 = 2 ^ t

lemma mersenne_iff (n : ℕ) : OMA.S_oeis_a063250_c2.mersenne n ↔ M n := by
  unfold OMA.S_oeis_a063250_c2.mersenne M
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    rw [ht, Nat.log2_two_pow]

lemma M_half (n : ℕ) (h : M n) : M (n / 2) := by
  obtain ⟨t, ht⟩ := h
  rcases t with _ | t
  · exact ⟨0, by simp at ht; omega⟩
  · refine ⟨t, ?_⟩
    rw [pow_succ] at ht
    omega

lemma a_eq (n : ℕ) : a n = if M n then 0 else 1 + a (n / 2) := by
  rw [a]
  simp only [mersenne_iff]
  split_ifs <;> rfl

lemma a_zero_of_M (n : ℕ) (h : M n) : a n = 0 := by
  rw [a_eq, if_pos h]

lemma sumRange_eq (f : ℕ → ℤ) (B : ℕ) : sumRange f B = ∑ j ∈ Finset.range B, f j := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sumRange, List.range_succ]

lemma countHit (N m : ℕ) (hm : m + 1 ≤ N) :
    ∑ k ∈ Finset.range N, (if 2^(k+1) = m+1 then (1:ℤ) else 0) =
      if 1 ≤ m ∧ M m then 1 else 0 := by
  by_cases h : 1 ≤ m ∧ M m
  · obtain ⟨hm0,t,ht⟩ := h
    cases t with
    | zero => simp at ht; omega
    | succ k =>
      have hk : k ∈ Finset.range N := Finset.mem_range.mpr
        ((Nat.lt_two_pow_self (n := k+1)).trans_le (ht ▸ hm) |> (Nat.lt_succ_self k).trans)
      rw [if_pos ⟨hm0,k+1,ht⟩, Finset.sum_eq_single_of_mem k hk]
      · simp [ht.symm]
      · intro j _ hj
        have hn : (2:ℕ)^(j+1) ≠ m+1 := by
          intro e
          have hpow := Nat.pow_right_injective (by decide : 2 ≤ 2) (e.trans ht)
          exact hj (by omega)
        simp [hn]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro he
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ] at he
    exact h ⟨by omega,k+1,by simpa [pow_succ] using he.symm⟩

noncomputable def g (m : ℕ) : ℤ := if 1 ≤ m ∧ ¬ M m then 1 else 0

lemma term_eq (n j : ℕ) :
    coeffGeom n (2 ^ j) -
      sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
        coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1) = g (n / 2 ^ j) := by
  have hp : 0 < 2 ^ j := by positivity
  set m := n / 2 ^ j with hm
  have hmn : m ≤ n := Nat.div_le_self _ _
  have key (c : ℕ) : 2 ^ j * c ≤ n ↔ c ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hp, mul_comm]
  have e0 : 2 ^ j ≤ n ↔ 1 ≤ m := by simpa using key 1
  have se (k : ℕ) : 2^j*(2^(k+1)-1) ≤ n ↔ 2^(k+1) ≤ m+1 := by
    rw [key]
    have := Nat.one_le_two_pow (n := k+1)
    omega
  simp only [coeffGeom, e0, se, key, sumRange_eq]
  have one (k : ℕ) :
      (if 2^(k+1) ≤ m+1 then (1:ℤ) else 0) -
        (if 2^(k+1) ≤ m then 1 else 0) =
        (if 2^(k+1) = m+1 then 1 else 0) := by split_ifs <;> omega
  simp only [one, countHit (n+1) m (by omega), g]
  by_cases hp0 : 1 ≤ m <;> by_cases hp1 : M m <;> simp [hp0,hp1]

lemma a_sum : ∀ (B n : ℕ), n < 2 ^ B → (a n : ℤ) = ∑ j ∈ Finset.range B, g (n / 2 ^ j) := by
  intro B
  induction B with
  | zero =>
    intro n hn
    have : n = 0 := by simp at hn; omega
    subst this
    rw [a_zero_of_M 0 ⟨0, by simp⟩]; simp
  | succ B ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have hs : ∀ j ∈ Finset.range B, g (n / 2 ^ (j + 1)) = g (n / 2 / 2 ^ j) := by
      intro j _
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [Finset.sum_congr rfl hs, ← ih (n / 2) (by rw [pow_succ] at hn; omega), pow_zero,
      Nat.div_one, a_eq]
    by_cases hM : M n
    · rw [if_pos hM, a_zero_of_M _ (M_half n hM)]
      simp [g, hM]
    · have h1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd ⟨0, by rw [h]; rfl⟩ hM
        · exact h
      rw [if_neg hM]
      simp [g, hM, h1]
      ring

/-- The earlier edition's theorem, with the proof on main for it (copied word for word). -/
theorem result : ∀ n : Nat,
    (a n : Int) =
      sumRange (fun j => coeffGeom n (2 ^ j) -
        sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
            coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1)) (n + 1) := by
  intro n
  rw [a_sum (n + 1) n (by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega), sumRange_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [term_eq]


/-! ### This edition: the rotation and the iteration count -/

lemma rotR_zero : rotR 0 = 0 := by simp [rotR]

lemma rotR_eq (n : ℕ) (hn : n ≠ 0) :
    rotR n = n / 2 + 2 ^ (Nat.digits 2 (n / 2)).length * (n % 2) := by
  have hd : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
    Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)
  rw [rotR, hd]
  simp only
  rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_singleton]

lemma lt_len (m : ℕ) : m < 2 ^ (Nat.digits 2 m).length :=
  Nat.lt_base_pow_length_digits (by norm_num)

lemma len_le (m : ℕ) : 2 ^ (Nat.digits 2 m).length ≤ 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have := Nat.base_pow_length_digits_le 2 m (by norm_num) (by omega)
    omega

lemma pow_le_iff {x y : ℕ} : 2 ^ x ≤ 2 ^ y ↔ x ≤ y :=
  Nat.pow_le_pow_iff_right (by norm_num)

lemma pow_lt_iff {x y : ℕ} : 2 ^ x < 2 ^ y ↔ x < y :=
  Nat.pow_lt_pow_iff_right (by norm_num)

lemma fixed_of_M (n : ℕ) (h : M n) : rotR n = n := by
  obtain ⟨t, ht⟩ := h
  rcases t with _ | t
  · have : n = 0 := by simp at ht; omega
    subst this; exact rotR_zero
  · have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have hpos : 0 < 2 ^ t := by positivity
    have hn : n ≠ 0 := by omega
    have hm : n / 2 = 2 ^ t - 1 := by omega
    have hmod : n % 2 = 1 := by omega
    have a1 := lt_len (n / 2)
    have a2 := len_le (n / 2)
    rw [hm] at a1 a2
    have b1 : t ≤ (Nat.digits 2 (2 ^ t - 1)).length := pow_le_iff.mp (by omega)
    have b2 : (Nat.digits 2 (2 ^ t - 1)).length < t + 1 := pow_lt_iff.mp (by omega)
    have hL : (Nat.digits 2 (2 ^ t - 1)).length = t := by omega
    rw [rotR_eq n hn, hm, hL, hmod]
    omega

lemma M_of_fixed (n : ℕ) (h : rotR n = n) : M n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, rfl⟩
  · rw [rotR_eq n (by omega)] at h
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · rw [h0] at h; omega
    · rw [h1] at h
      refine ⟨(Nat.digits 2 (n / 2)).length + 1, ?_⟩
      rw [pow_succ]; omega

lemma a_shift : ∀ L m : ℕ, m < 2 ^ L → 2 ^ L ≤ 2 * m + 1 → a (m + 2 ^ L) = a m := by
  intro L
  induction L with
  | zero =>
    intro m h1 _
    have : m = 0 := by simp at h1; omega
    subst this
    rw [show (0 + 2 ^ 0 : ℕ) = 1 from rfl, a_zero_of_M _ ⟨1, rfl⟩, a_zero_of_M _ ⟨0, rfl⟩]
  | succ L ih =>
    intro m h1 h2
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    by_cases hM : M m
    · obtain ⟨t, ht⟩ := hM
      have c1 : t ≤ L + 1 := pow_le_iff.mp (by omega)
      have c2 : L + 1 < t + 1 := pow_lt_iff.mp (by rw [pow_succ 2 t]; omega)
      have htL : t = L + 1 := by omega
      subst htL
      rw [a_zero_of_M m ⟨L + 1, ht⟩, a_zero_of_M _ ⟨L + 2, by rw [pow_succ 2 (L + 1)]; omega⟩]
    · have hM' : ¬ M (m + 2 ^ (L + 1)) := by
        rintro ⟨s, hs⟩
        have d1 : L + 1 < s := pow_lt_iff.mp (by omega)
        have d2 : s ≤ L + 2 := pow_le_iff.mp (by rw [pow_succ 2 (L + 1)]; omega)
        have hsL : s = L + 2 := by omega
        subst hsL
        exact hM ⟨L + 1, by rw [pow_succ 2 (L + 1)] at hs; omega⟩
      rw [a_eq (m + 2 ^ (L + 1)), if_neg hM', a_eq m, if_neg hM]
      have e : (m + 2 ^ (L + 1)) / 2 = m / 2 + 2 ^ L := by omega
      rw [e, ih (m / 2) (by omega) (by omega)]

lemma a_rotR (n : ℕ) (h : ¬ M n) : a (rotR n) = a (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd ⟨0, rfl⟩ h
  · rw [rotR_eq n (by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · rw [h0]; simp
    · rw [h1, mul_one]
      exact a_shift _ _ (lt_len _) (len_le _)

lemma claim : ∀ m n : ℕ, a n = m →
    rotR (rotR^[m] n) = rotR^[m] n ∧ ∀ k < m, rotR (rotR^[k] n) ≠ rotR^[k] n := by
  intro m
  induction m with
  | zero =>
    intro n h
    have hM : M n := by
      by_contra hM
      rw [a_eq, if_neg hM] at h
      omega
    exact ⟨fixed_of_M n hM, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    intro n h
    have hM : ¬ M n := by
      intro hM
      rw [a_zero_of_M n hM] at h
      omega
    have hr : a (rotR n) = m := by
      rw [a_rotR n hM]
      rw [a_eq, if_neg hM] at h
      omega
    obtain ⟨i1, i2⟩ := ih (rotR n) hr
    refine ⟨by rw [Function.iterate_succ_apply]; exact i1, fun k hk => ?_⟩
    rcases k with _ | k
    · intro hf
      exact hM (M_of_fixed n hf)
    · rw [Function.iterate_succ_apply]
      exact i2 k (by omega)

theorem steps_spec (n : ℕ) : rotR (rotR^[steps n] n) = rotR^[steps n] n ∧ steps n = a n := by
  obtain ⟨c1, c2⟩ := claim (a n) n rfl
  have hmem : a n ∈ {k : ℕ | rotR (rotR^[k] n) = rotR^[k] n} := c1
  have hin : steps n ∈ {k : ℕ | rotR (rotR^[k] n) = rotR^[k] n} := Nat.sInf_mem ⟨_, hmem⟩
  have hle : steps n ≤ a n := Nat.sInf_le hmem
  have heq : steps n = a n := by
    by_contra hne
    exact c2 (steps n) (by omega) hin
  exact ⟨hin, heq⟩

theorem solution_main :
    (∀ n : ℕ, rotR (rotR^[steps n] n) = rotR^[steps n] n ∧ steps n = a n) ∧
    (∀ n : Nat,
    (a n : Int) =
      sumRange (fun j => coeffGeom n (2 ^ j) -
        sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
            coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1)) (n + 1)) ∧
    (∀ n : Nat,
    (steps n : Int) =
      sumRange (fun j => coeffGeom n (2 ^ j) -
        sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
            coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1)) (n + 1)) :=
  ⟨steps_spec, result, fun n => by rw [(steps_spec n).2]; exact result n⟩

end OMA.P_oeis_a063250_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a063250_c2.main :=
  OMA.P_oeis_a063250_c2.solution_main
