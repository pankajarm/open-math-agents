import OMAStatements.S_oeis_a396981_c2
import Mathlib

/-!
Proof of the completing edition of A396981.

Part (i) is the proof now on upstream main (proofs/oeis-a396981.lean, from leoderuelle's PR #417840),
copied with its namespaces renamed and its final theorem turned into the private theorem `partI`;
the file on main names PRs #30959 (avivorly) and #387730 (Inous2018) as its sources.

Part (ii), Conjecture 1: for `k ≥ 1` write `k = T s + r` with `1 ≤ r ≤ s + 1`, so `f k = s + 1`
and `k + f k + 1 = T (s + 1) + (r + 1)` lies in the next block, where `f` is `s + 2`. The defining
recursion at that column reads `B (n + 1) = A (n + 1) k + (n + 1 + f k) * B n` with `B 0 = 1`, and
the factorial sum satisfies the same first-order recursion.
Part (iii): the recursion at columns 1, 2, 3, 4, 5, 7, 8 and 12 falls back to columns 0, 0, 1, 1,
2, 3, 4 and 7, and each formula follows by induction on `n` with `harmonic_succ`.
-/

open OMA.S_oeis_a396981_c2 Finset

private def T (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma Ts (j : ℕ) : T (j + 1) = T j + j + 1 := by
  unfold T; rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring]; omega

private lemma Tge : ∀ K, K ≤ T K
  | 0 => le_rfl
  | k + 1 => by rw [Ts]; omega

private lemma exT (k : ℕ) : ∃ s, k ≤ s * (s + 1) / 2 :=
  ⟨2 * k, by rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]; nlinarith⟩

private lemma feq {k s : ℕ} (h1 : k ≤ T s) (h2 : ∀ t, t < s → T t < k) : f k = s :=
  le_antisymm (Nat.find_min' (exT k) h1) (le_of_not_gt fun h => (h2 _ h).not_ge (Nat.find_spec (exT k)))

private lemma fblk (s r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ s + 1) : f (T s + r) = s + 1 :=
  feq (by rw [Ts]; omega) fun t ht => by
    have : T t ≤ T s := Nat.div_le_div_right (Nat.mul_le_mul (show t ≤ s by omega) (show t + 1 ≤ s + 1 by omega))
    omega

private lemma ftri : ∀ j, f (T j) = j
  | 0 => feq le_rfl fun _ h => absurd h (Nat.not_lt_zero _)
  | j + 1 => by rw [Ts, add_assoc]; exact fblk j (j + 1) (by omega) le_rfl

private lemma decomp {K : ℕ} (hK : 1 ≤ K) : ∃ s r, 1 ≤ r ∧ r ≤ s + 1 ∧ K = T s + r := by
  have hfs : K ≤ T (f K) := Nat.find_spec (exT K)
  have hf : 1 ≤ f K := by
    by_contra h; rw [show f K = 0 by omega] at hfs; simp [T] at hfs; omega
  have : T (f K - 1) < K := Nat.lt_of_not_ge (Nat.find_min (exT K) (show f K - 1 < f K by omega))
  have hts := Ts (f K - 1); rw [Nat.sub_add_cancel hf] at hts
  exact ⟨f K - 1, K - T (f K - 1), by omega, by omega, by omega⟩

private lemma Arec (n K : ℕ) : A (n + 1) K = A (n + 1) (K - f K) + (n + f K) * A n K := by
  cases K with
  | zero => have h0 : f 0 = 0 := ftri 0; cases n <;> simp [A.eq_1, A.eq_2, h0]
  | succ k => exact A.eq_3 n k

private lemma Qstep (n : ℕ) : ∀ K, 1 ≤ K → A (n + 1) K = A (n + 1) (K - 1) + A n (K + f K) := by
  have A1 : ∀ K, A 1 K = K := fun K => by
    induction K using Nat.strong_induction_on with
    | h K ih =>
      rcases K with _ | k
      · exact A.eq_2 0
      · obtain ⟨s, r, hr1, hr2, hs⟩ := decomp (Nat.succ_pos k)
        have hf : f (k + 1) = s + 1 := by rw [← Nat.succ_eq_add_one, hs]; exact fblk s r hr1 hr2
        have := Tge s; have hA : A 1 (k + 1) = A 1 (k + 1 - f (k + 1)) + (0 + f (k + 1)) * A 0 (k + 1) := Arec 0 (k + 1)
        rw [hf, A.eq_1, ih (k + 1 - (s + 1)) (by omega)] at hA; omega
  induction n with
  | zero => intro K hK; show A 1 K = A 1 (K - 1) + A 0 (K + f K); rw [A1, A1, A.eq_1]; omega
  | succ n ihn =>
    intro K; induction K using Nat.strong_induction_on with
    | h K ihK =>
      intro hK; obtain ⟨s, r, hr1, hr2, hKsr⟩ := decomp hK; have := Tge s
      have hf : f K = s + 1 := hKsr ▸ fblk s r hr1 hr2
      have hf2 : f (K + (s + 1)) = s + 2 := by
        rw [show K + (s + 1) = T (s + 1) + r by rw [Ts]; omega]; exact fblk (s + 1) r hr1 (by omega)
      have e1 := Arec (n + 1) K; have e2 := ihn K hK; have e3 := Arec n (K + (s + 1))
      rw [hf] at e1 e2 ⊢; rw [hf2, show K + (s + 1) - (s + 2) = K - 1 by omega] at e3
      rcases Nat.lt_or_ge r 2 with hr | hr
      · have e4 := Arec (n + 1) (K - 1)
        have hf3 : f (K - 1) = s := by rw [show K - 1 = T s by omega, ftri]
        rw [hf3, show K - 1 - s = K - (s + 1) by omega] at e4; rw [e1, e2, e3, e4]; ring
      · have hs : 1 ≤ s := by omega
        have e4 := Arec (n + 1) (K - 1)
        have hf3 : f (K - 1) = s + 1 := by rw [show K - 1 = T s + (r - 1) by omega]; exact fblk s (r - 1) (by omega) (by omega)
        rw [hf3, show K - 1 - (s + 1) = K - (s + 1) - 1 by omega] at e4
        have hts := Ts (s - 1); rw [Nat.sub_add_cancel hs] at hts
        have hf4 : f (K - (s + 1)) = s := by
          have := fblk (s - 1) (r - 1) (by omega) (by omega)
          rwa [show T (s - 1) + (r - 1) = K - (s + 1) by omega, show s - 1 + 1 = s by omega] at this
        have e5 := ihK (K - (s + 1)) (by omega) (by omega)
        rw [hf4, show K - (s + 1) + s = K - 1 by omega] at e5; rw [e1, e2, e3, e4, e5]; ring

private theorem partI :
    (∀ n k : ℕ, 1 ≤ n → A n k = ∑ j ∈ Finset.Icc 1 k, A (n - 1) (j + f j)) ∧
    (∀ n k : ℕ, ∑ j ∈ Finset.Icc k n, A (n - j) (k + j * (j + 1) / 2) =
      Nat.stirlingFirst (n + 1) (k + 1)) := by
  have tri : ∀ n s, A n (T s) = Nat.stirlingFirst (n + s) s := fun n s => by
    induction n generalizing s with
    | zero => simp [A.eq_1, Nat.stirlingFirst_self]
    | succ n ih =>
      induction s with
      | zero => simp [T, A.eq_2]
      | succ s hs =>
        rw [Arec, ftri, show T (s + 1) - (s + 1) = T s by rw [Ts]; omega, hs, ih,
          show n + 1 + (s + 1) = n + (s + 1) + 1 by omega, Nat.stirlingFirst_succ_succ, show n + 1 + s = n + (s + 1) by omega]
        ring
  have diag : ∀ n k s, k ≤ s → ∑ j ∈ Icc s (s + n), A (s + n - j) (k + T j) = A n (T s + k + 1) := fun n k s h => by
    induction n generalizing s with
    | zero => simp [A.eq_1]
    | succ n ih =>
      have hf : f (T s + k + 1) = s + 1 := by rw [add_assoc]; exact fblk s (k + 1) (by omega) (by omega)
      have tail := ih (s + 1) (by omega); rw [show s + 1 + n = s + (n + 1) by omega] at tail
      rw [show Icc s (s + (n + 1)) = insert s (Icc (s + 1) (s + (n + 1))) by ext i; simp; omega,
        sum_insert (by simp), tail, Nat.add_sub_cancel_left, Qstep n (T s + k + 1) (by omega),
        Nat.add_sub_cancel, hf, Ts, Nat.add_comm k (T s), show T s + s + 1 + k + 1 = T s + k + 1 + (s + 1) by omega]
  refine ⟨fun n k hn => ?_, fun n k => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    induction k with
    | zero => simp [A.eq_2]
    | succ k ih => rw [sum_Icc_succ_top (by omega), ← ih, Qstep m (k + 1) (by omega), Nat.add_sub_cancel]
  · by_cases h : k ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      change ∑ j ∈ Icc k (k + m), A (k + m - j) (k + T j) = _
      rw [diag m k k le_rfl, ← Ts, tri, show m + (k + 1) = k + m + 1 by omega]
    · simp [Icc_eq_empty h, Nat.stirlingFirst_eq_zero_of_lt (show n + 1 < k + 1 by omega)]

private lemma fnext {k : ℕ} (hk : 1 ≤ k) : f (k + f k + 1) = f k + 1 := by
  obtain ⟨s, r, hr1, hr2, rfl⟩ := decomp hk
  rw [fblk s r hr1 hr2]
  have : T s + r + (s + 1) + 1 = T (s + 1) + (r + 1) := by rw [Ts]; omega
  rw [this]; exact fblk (s + 1) (r + 1) (by omega) (by omega)

private lemma factDiv {a b : ℕ} (h : a ≤ b) :
    (b + 1).factorial / a.factorial = (b + 1) * (b.factorial / a.factorial) := by
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial h)]

private theorem partII : ∀ n k : ℕ, 1 ≤ k →
    A n (k + f k + 1) =
      ∑ j ∈ Finset.range (n + 1), A j k * ((n + f k).factorial / (f k + j).factorial) := by
  intro n k hk
  induction n with
  | zero => simp [A.eq_1, Nat.div_self (Nat.factorial_pos _)]
  | succ n ih =>
    have e := Arec n (k + f k + 1)
    rw [fnext hk, show k + f k + 1 - (f k + 1) = k by omega] at e
    rw [e, ih, Finset.sum_range_succ _ (n + 1), show n + 1 + f k = n + f k + 1 by omega,
      show f k + (n + 1) = n + f k + 1 by omega, Nat.div_self (Nat.factorial_pos _), mul_one,
      Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [factDiv (show f k + j ≤ n + f k by omega)]
    ring

private lemma f1 : f 1 = 1 := by simpa [T] using ftri 1
private lemma f2 : f 2 = 2 := by simpa [T] using fblk 1 1 (by omega) (by omega)
private lemma f3 : f 3 = 2 := by simpa [T] using ftri 2
private lemma f4 : f 4 = 3 := by simpa [T] using fblk 2 1 (by omega) (by omega)
private lemma f5 : f 5 = 3 := by simpa [T] using fblk 2 2 (by omega) (by omega)
private lemma f7 : f 7 = 4 := by simpa [T] using fblk 3 1 (by omega) (by omega)
private lemma f8 : f 8 = 4 := by simpa [T] using fblk 3 2 (by omega) (by omega)
private lemma f12 : f 12 = 5 := by simpa [T] using fblk 4 2 (by omega) (by omega)

private lemma A0 (n : ℕ) : A (n + 1) 0 = 0 := A.eq_2 n

private lemma col (n K c : ℕ) (hK : K - f K = c) :
    (A (n + 1) K : ℚ) = A (n + 1) c + (n + f K) * A n K := by
  have e := Arec n K; rw [hK] at e; exact_mod_cast e

private lemma c1 (m : ℕ) : (A m 1 : ℚ) = m.factorial := by
  induction m with
  | zero => simp [A.eq_1]
  | succ m ih => rw [col m 1 0 (by rw [f1]), A0, ih, f1, Nat.factorial_succ]; push_cast; ring

private lemma c2 (m : ℕ) : (A m 2 : ℚ) = (m + 1).factorial := by
  induction m with
  | zero => simp [A.eq_1]
  | succ m ih =>
    rw [col m 2 0 (by rw [f2]), A0, ih, f2, Nat.factorial_succ (m + 1)]; push_cast; ring

private lemma c3 (m : ℕ) : (A m 3 : ℚ) = (m + 1).factorial * harmonic (m + 1) := by
  induction m with
  | zero => simp [A.eq_1]
  | succ m ih =>
    rw [col m 3 1 (by rw [f3]), c1, ih, f3, Nat.factorial_succ (m + 1), harmonic_succ (m + 1)]
    push_cast; field_simp; ring

private lemma c4 (m : ℕ) : (A m 4 : ℚ) = (m + 1).factorial * (m + 1) := by
  induction m with
  | zero => simp [A.eq_1]
  | succ m ih =>
    rw [col m 4 1 (by rw [f4]), c1, ih, f4, Nat.factorial_succ (m + 1)]; push_cast; ring

private lemma c5 (m : ℕ) :
    (A m 5 : ℚ) = (m + 1).factorial * ((m + 2) * harmonic (m + 1) - (m + 1)) := by
  induction m with
  | zero => simp [A.eq_1]; norm_num
  | succ m ih =>
    rw [col m 5 2 (by rw [f5]), c2, ih, f5, Nat.factorial_succ (m + 1), harmonic_succ (m + 1)]
    push_cast; field_simp; ring

private lemma c7 (m : ℕ) :
    (A m 7 : ℚ) = (m + 2).factorial * (m + 2 - harmonic (m + 2)) := by
  induction m with
  | zero => simp [A.eq_1, Nat.factorial, harmonic]; norm_num
  | succ m ih =>
    rw [col m 7 3 (by rw [f7]), c3, ih, f7, Nat.factorial_succ (m + 2), harmonic_succ (m + 2)]
    push_cast; field_simp; ring

private lemma c8 (m : ℕ) :
    (A m 8 : ℚ) = (m + 2).factorial * ((m + 3) * harmonic (m + 3) - 2 * (m + 1) - 3) := by
  induction m with
  | zero => simp [A.eq_1, Nat.factorial, harmonic]; norm_num
  | succ m ih =>
    rw [col m 8 4 (by rw [f8]), c4, ih, f8, Nat.factorial_succ (m + 2), harmonic_succ (m + 3),
      harmonic_succ (m + 2)]
    push_cast; field_simp; ring

private lemma c12 (m : ℕ) :
    (A m 12 : ℚ) = (m + 3).factorial * ((m + 5) * harmonic (m + 3) - 3 * (m + 1) - 6) := by
  induction m with
  | zero => simp [A.eq_1, Nat.factorial, harmonic]; norm_num
  | succ m ih =>
    rw [col m 12 7 (by rw [f12]), c7, ih, f12, Nat.factorial_succ (m + 3), harmonic_succ (m + 3)]
    push_cast; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a396981_c2.main := by
  refine ⟨partI, partII, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨c1 m, c2 m, c3 m, by rw [c4]; push_cast; ring, ?_, ?_, ?_, ?_⟩
  · rw [c5]; push_cast; ring
  · rw [c7]; push_cast; ring_nf
  · rw [c8]; push_cast; ring_nf
  · rw [c12]; push_cast; ring_nf
