import OMAStatements.S_oeis_a094291_c2
import Mathlib

-- Part (i) is the proof now on upstream main (proofs/oeis-a094291.lean, by @vavo, PR #203963,
-- keeping the balancing step of @Squee451, PR #43440), copied with namespaces renamed.

open OMA.S_oeis_a094291_c2

namespace A094291C2Proof

def W (n j k : ℕ) : ℕ := (n - k).choose j * (n - j).choose k

lemma value_eq_W (n j k : ℕ) (h : j + k ≤ n) :
    value n (n - k) j = W n j k := by
  have hk : k ≤ n := by omega
  simp only [value, W, Nat.sub_sub_self hk]

lemma W_symm (n j k : ℕ) : W n j k = W n k j := mul_comm _ _

lemma W_le_a (n j k : ℕ) (h : j + k ≤ n) : W n j k ≤ a n := by
  rw [← value_eq_W n j k h]
  unfold a
  apply Finset.le_sup (f := fun p : ℕ × ℕ => value n p.1 p.2) (b := (n - k, j))
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

-- The binomial recurrences give the balancing ratio without division.
lemma choose_step (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  linarith [Nat.add_one_mul_choose_eq n k]

lemma balance_identity (n j k : ℕ) (hk : 1 ≤ k) (h : j + k ≤ n) :
    (j + 1) * (n - j) * W n (j + 1) (k - 1) =
      k * (n - k + 1) * W n j k := by
  have h₁ := choose_step (n - k) j
  have h₂ := choose_step (n - (j + 1)) (k - 1)
  have hn₁ : n - (k - 1) = n - k + 1 := by omega
  have hn₂ : n - (j + 1) + 1 = n - j := by omega
  have hk₁ : k - 1 + 1 = k := by omega
  simp only [hn₂, hk₁] at h₂
  unfold W
  rw [hn₁]
  linarith [congrArg₂ (· * ·) h₁ h₂.symm]

lemma balance_step (n j k : ℕ) (hgap : j + 2 ≤ k) (h : j + k ≤ n) :
    W n j k ≤ W n (j + 1) (k - 1) := by
  have hid := balance_identity n j k (by omega) h
  have hfactor : (j + 1) * (n - j) ≤ k * (n - k + 1) := by
    have hjsub : n - j = k + (n - j - k) := by omega
    have hksub : n - k = j + (n - j - k) := by omega
    rw [hjsub, hksub]
    nlinarith [Nat.mul_le_mul_right (n - j - k) (show j + 1 ≤ k by omega)]
  have hpos : 0 < (j + 1) * (n - j) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [hid]
  exact Nat.mul_le_mul_right _ hfactor

-- Each move decreases the larger coordinate, so strong induction terminates.
lemma balanced_above (n j k : ℕ) (horder : j ≤ k) (h : j + k ≤ n) :
    ∃ r s : ℕ, (s = r ∨ s = r + 1) ∧ r + s ≤ n ∧ W n j k ≤ W n r s := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases hclose : k ≤ j + 1
    · exact ⟨j, k, by omega, h, le_rfl⟩
    · have hgap : j + 2 ≤ k := by omega
      obtain ⟨r, s, hrs, hdom, hval⟩ :=
        ih (k - 1) (by omega) (j + 1) (by omega) (by omega)
      exact ⟨r, s, hrs, hdom, (balance_step n j k hgap h).trans hval⟩

lemma exists_max (n : ℕ) : ∃ j k : ℕ, j + k ≤ n ∧ W n j k = a n := by
  let S := (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    fun p => p.2 ≤ p.1)
  have hS : S.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp [S]
  obtain ⟨⟨i, j⟩, hp, hmax⟩ :=
    Finset.exists_mem_eq_sup S hS (fun p => value n p.1 p.2)
  have hmem : (i < n + 1 ∧ j < n + 1) ∧ j ≤ i := by
    simpa only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] using hp
  have hdom : j + (n - i) ≤ n := by omega
  refine ⟨j, n - i, hdom, ?_⟩
  rw [← value_eq_W n j (n - i) hdom, Nat.sub_sub_self (by omega : i ≤ n)]
  exact hmax.symm


theorem part1 : ∀ n : ℕ, 1 ≤ n →
    ∃ j k : ℕ, (k = j ∨ k = j + 1) ∧ j + k ≤ n ∧ value n (n - k) j = a n := by
  intro n _
  obtain ⟨j, k, hdom, hmax⟩ := exists_max n
  have balanced : ∃ r s, (s = r ∨ s = r + 1) ∧ r + s ≤ n ∧ W n j k ≤ W n r s := by
    by_cases h : j ≤ k
    · exact balanced_above n j k h hdom
    · simpa only [W_symm n k j] using balanced_above n k j (by omega) (by omega)
  obtain ⟨r, s, hr, hs, hv⟩ := balanced
  refine ⟨r, s, hr, hs, (value_eq_W n r s hs).trans (le_antisymm (W_le_a n r s hs) ?_)⟩
  rwa [hmax] at hv

/-! Part (ii): the balanced values along the diagonal m = j + k. -/

/-- The balanced value with `j + k = m`, `j = m / 2`, `k = m - m / 2`. -/
def g (n m : ℕ) : ℕ := W n (m / 2) (m - m / 2)

/-- The step condition: `g n m ≤ g n (m + 1)` exactly when this holds. -/
def U (n m : ℕ) : Prop := (n - m / 2) * (m / 2 + 1) ≤ (n - m) ^ 2

instance (n m : ℕ) : Decidable (U n m) := by unfold U; infer_instance

lemma step_id (n m : ℕ) (h : m + 1 ≤ n) :
    g n (m + 1) * ((n - m / 2) * (m / 2 + 1)) = g n m * (n - m) ^ 2 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 * t + 1 := ⟨n - 2 * t - 1, by omega⟩
    have e1 : (2 * t + 1) / 2 = t := by omega
    have e2 : 2 * t / 2 = t := by omega
    simp only [g, W, e1, e2]
    have h1 : N + 2 * t + 1 - (2 * t + 1 - t) = N + t := by omega
    have h2 : N + 2 * t + 1 - t = N + t + 1 := by omega
    have h3 : 2 * t + 1 - t = t + 1 := by omega
    have h4 : 2 * t - t = t := by omega
    have h5 : N + 2 * t + 1 - 2 * t = N + 1 := by omega
    rw [h1, h3, h4, h2, h5]
    have A := Nat.choose_mul_succ_eq (N + t) t
    have B := Nat.choose_succ_right_eq (N + t + 1) t
    have h6 : N + t + 1 - t = N + 1 := by omega
    rw [h6] at A B
    calc (N + t).choose t * (N + t + 1).choose (t + 1) * ((N + t + 1) * (t + 1))
        = ((N + t).choose t * (N + t + 1)) * ((N + t + 1).choose (t + 1) * (t + 1)) := by ring
      _ = ((N + t + 1).choose t * (N + 1)) * ((N + t + 1).choose t * (N + 1)) := by rw [A, B]
      _ = _ := by ring
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 * t + 2 := ⟨n - 2 * t - 2, by omega⟩
    have e1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have e2 : (2 * t + 1) / 2 = t := by omega
    simp only [g, W, e1, e2]
    have h1 : N + 2 * t + 2 - (2 * t + 1 + 1 - (t + 1)) = N + t + 1 := by omega
    have h2 : N + 2 * t + 2 - (t + 1) = N + t + 1 := by omega
    have h3 : 2 * t + 1 + 1 - (t + 1) = t + 1 := by omega
    have h4 : 2 * t + 1 - t = t + 1 := by omega
    have h5 : N + 2 * t + 2 - (2 * t + 1) = N + 1 := by omega
    have h7 : N + 2 * t + 2 - t = N + t + 2 := by omega
    rw [h1, h3, h4, h2, h5, h7]
    have C := Nat.choose_succ_right_eq (N + t + 1) t
    have D := Nat.choose_mul_succ_eq (N + t + 1) (t + 1)
    have h6 : N + t + 1 - t = N + 1 := by omega
    have h8 : N + t + 1 + 1 - (t + 1) = N + 1 := by omega
    rw [h6] at C
    rw [h8] at D
    calc (N + t + 1).choose (t + 1) * (N + t + 1).choose (t + 1) * ((N + t + 2) * (t + 1))
        = ((N + t + 1).choose (t + 1) * (t + 1)) * ((N + t + 1).choose (t + 1) * (N + t + 1 + 1)) := by ring
      _ = ((N + t + 1).choose t * (N + 1)) * ((N + t + 1 + 1).choose (t + 1) * (N + 1)) := by rw [C, D]
      _ = _ := by ring

lemma g_pos (n m : ℕ) (h : m ≤ n) : 0 < g n m := by
  unfold g W
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

lemma g_le_iff (n m : ℕ) (h : m + 1 ≤ n) : g n m ≤ g n (m + 1) ↔ U n m := by
  have hid := step_id n m h
  have hg := g_pos n m (by omega)
  have hD : 0 < (n - m / 2) * (m / 2 + 1) := Nat.mul_pos (by omega) (by omega)
  unfold U
  constructor
  · intro hle
    have : g n m * ((n - m / 2) * (m / 2 + 1)) ≤ g n m * (n - m) ^ 2 := by
      rw [← hid]; exact Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left this hg
  · intro hU
    have : g n m * ((n - m / 2) * (m / 2 + 1)) ≤ g n (m + 1) * ((n - m / 2) * (m / 2 + 1)) := by
      rw [hid]; exact Nat.mul_le_mul_left _ hU
    exact Nat.le_of_mul_le_mul_right this hD

lemma U_anti (n m : ℕ) (h : m + 2 ≤ n) (hU : U n (m + 1)) : U n m := by
  unfold U at *
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨x, rfl⟩ : ∃ x, n = 2 * t + 2 + x := ⟨n - 2 * t - 2, by omega⟩
    have e1 : (2 * t + 1) / 2 = t := by omega
    have e2 : 2 * t / 2 = t := by omega
    rw [e1] at hU; rw [e2]
    have h1 : 2 * t + 2 + x - (2 * t + 1) = x + 1 := by omega
    have h2 : 2 * t + 2 + x - 2 * t = x + 2 := by omega
    rw [h1] at hU; rw [h2]
    nlinarith
  · obtain ⟨x, rfl⟩ : ∃ x, n = 2 * t + 3 + x := ⟨n - 2 * t - 3, by omega⟩
    have e1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have e2 : (2 * t + 1) / 2 = t := by omega
    rw [e1] at hU; rw [e2]
    have h1 : 2 * t + 3 + x - (2 * t + 1 + 1) = x + 1 := by omega
    have h2 : 2 * t + 3 + x - (2 * t + 1) = x + 2 := by omega
    have h3 : 2 * t + 3 + x - (t + 1) = t + 2 + x := by omega
    have h4 : 2 * t + 3 + x - t = t + 3 + x := by omega
    rw [h1, h3] at hU; rw [h2, h4]
    nlinarith

lemma U_mono (n m : ℕ) (h : m < n) (hU : U n m) : U (n + 1) m := by
  unfold U at *
  obtain ⟨x, rfl⟩ : ∃ x, n = m + 1 + x := ⟨n - m - 1, by omega⟩
  have h1 : m + 1 + x - m = x + 1 := by omega
  have h2 : m + 1 + x + 1 - m = x + 2 := by omega
  have h3 : m + 1 + x - m / 2 = (m - m / 2) + 1 + x := by omega
  have h4 : m + 1 + x + 1 - m / 2 = (m - m / 2) + 2 + x := by omega
  rw [h1, h3] at hU; rw [h2, h4]
  have h5 : m / 2 ≤ m - m / 2 := by omega
  have ht : m / 2 ≤ x := by nlinarith
  nlinarith

lemma U_shift (n m : ℕ) (h : m < n) (hU : ¬ U n m) : ¬ U (n + 1) (m + 1) := by
  unfold U at *
  intro h'
  apply hU
  have h1 : n + 1 - (m + 1) = n - m := by omega
  rw [h1] at h'
  refine le_trans ?_ h'
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · have e1 : (2 * t + 1) / 2 = t := by omega
    have e2 : 2 * t / 2 = t := by omega
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ (by omega)
  · have e1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have e2 : (2 * t + 1) / 2 = t := by omega
    rw [e1, e2]
    have : n + 1 - (t + 1) = n - t := by omega
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)

lemma U_low (n m : ℕ) (h : 4 * (m / 2) + 4 ≤ n) : U n m := by
  unfold U
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · have e2 : 2 * t / 2 = t := by omega
    rw [e2] at h ⊢
    obtain ⟨e, rfl⟩ : ∃ e, n = 4 * t + 4 + e := ⟨n - 4 * t - 4, by omega⟩
    have h1 : 4 * t + 4 + e - t = 3 * t + 4 + e := by omega
    have h2 : 4 * t + 4 + e - 2 * t = 2 * t + 4 + e := by omega
    rw [h1, h2]
    nlinarith
  · have e2 : (2 * t + 1) / 2 = t := by omega
    rw [e2] at h ⊢
    obtain ⟨e, rfl⟩ : ∃ e, n = 4 * t + 4 + e := ⟨n - 4 * t - 4, by omega⟩
    have h1 : 4 * t + 4 + e - t = 3 * t + 4 + e := by omega
    have h2 : 4 * t + 4 + e - (2 * t + 1) = 2 * t + 3 + e := by omega
    rw [h1, h2]
    nlinarith

lemma not_U_self (n : ℕ) (h : 1 ≤ n) : ¬ U n n := by
  unfold U
  simp only [Nat.sub_self]
  have : 0 < (n - n / 2) * (n / 2 + 1) := Nat.mul_pos (by omega) (by omega)
  intro h'
  simp at h'
  omega

lemma exP (n : ℕ) : ∃ m, ¬ U n m ∨ n ≤ m := ⟨n, Or.inr le_rfl⟩

/-- The optimal diagonal index: the first `m` where the step fails (or `m = n`). -/
noncomputable def ms (n : ℕ) : ℕ := Nat.find (exP n)

lemma ms_le (n : ℕ) : ms n ≤ n := Nat.find_min' (exP n) (Or.inr le_rfl)

lemma lt_ms (n m : ℕ) (h : m < ms n) : U n m ∧ m < n := by
  have := Nat.find_min (exP n) h
  push Not at this
  exact this

lemma ms_spec (n : ℕ) : ¬ U n (ms n) ∨ n ≤ ms n := Nat.find_spec (exP n)

lemma after_ms (n : ℕ) : ∀ d, ms n + d < n → ¬ U n (ms n + d) := by
  intro d
  induction d with
  | zero =>
    intro h
    rcases ms_spec n with h1 | h1
    · simpa using h1
    · omega
  | succ d ih =>
    intro h hU
    exact ih (by omega) (U_anti n (ms n + d) (by omega) (by simpa [Nat.add_assoc] using hU))

lemma g_le_ms (n m : ℕ) (hm : m ≤ n) : g n m ≤ g n (ms n) := by
  by_cases hle : m ≤ ms n
  · have key : ∀ d, d ≤ ms n → g n (ms n - d) ≤ g n (ms n) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hl := lt_ms n (ms n - (d + 1)) (by omega)
        have := (g_le_iff n (ms n - (d + 1)) (by omega)).2 hl.1
        have e : ms n - (d + 1) + 1 = ms n - d := by omega
        rw [e] at this
        exact this.trans (ih (by omega))
    have := key (ms n - m) (by omega)
    rwa [Nat.sub_sub_self hle] at this
  · have key : ∀ d, ms n + d ≤ n → g n (ms n + d) ≤ g n (ms n) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hnU := after_ms n d (by omega)
        have := mt (g_le_iff n (ms n + d) (by omega)).1 hnU
        exact (le_of_lt (not_le.1 this)).trans (ih (by omega))
    have := key (m - ms n) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

lemma a_eq_g (n : ℕ) (hn : 1 ≤ n) : a n = g n (ms n) := by
  obtain ⟨r, s, hrs, hdom, hv⟩ := part1 n hn
  rw [value_eq_W n r s hdom] at hv
  apply le_antisymm
  · rw [← hv]
    have : W n r s = g n (r + s) := by
      unfold g
      rcases hrs with h | h <;> rw [h]
      · have e1 : (r + r) / 2 = r := by omega
        have e2 : r + r - r = r := by omega
        rw [e1, e2]
      · have e1 : (r + (r + 1)) / 2 = r := by omega
        have e2 : r + (r + 1) - r = r + 1 := by omega
        rw [e1, e2]
    rw [this]
    exact g_le_ms n (r + s) hdom
  · unfold g
    exact W_le_a n _ _ (by have := ms_le n; omega)

lemma ms_mono (n : ℕ) (_hn : 1 ≤ n) : ms n ≤ ms (n + 1) := by
  by_contra h
  push Not at h
  have hl := lt_ms n (ms (n + 1)) h
  rcases ms_spec (n + 1) with h1 | h1
  · exact h1 (U_mono n _ hl.2 hl.1)
  · omega

lemma ms_succ_le (n : ℕ) (_hn : 1 ≤ n) : ms (n + 1) ≤ ms n + 1 := by
  apply Nat.find_min' (exP (n + 1))
  by_cases h : ms n < n
  · rcases ms_spec n with h1 | h1
    · exact Or.inl (U_shift n _ h h1)
    · omega
  · have := ms_le n
    exact Or.inr (by omega)

lemma ms_low (n : ℕ) : 2 * (n / 4) ≤ ms n := by
  by_contra h
  push Not at h
  rcases ms_spec n with h1 | h1
  · exact h1 (U_low n _ (by omega))
  · omega

theorem part2 : ∃ J K : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n →
        a n = (n - K n).choose (J n) * (n - J n).choose (K n) ∧
        n / 4 ≤ J n ∧ J n ≤ K n ∧ K n ≤ J n + 1 ∧ J n + K n ≤ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        (J n < J (n + 1) → J n = K n - 1) ∧ (K n < K (n + 1) → J n = K n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        J n ≤ J (n + 1) ∧ J (n + 1) ≤ J n + 1 ∧ K n ≤ K (n + 1) ∧ K (n + 1) ≤ K n + 1) := by
  refine ⟨fun n => ms n / 2, fun n => ms n - ms n / 2, ?_, ?_, ?_⟩
  · intro n hn
    have h1 := ms_le n
    have h2 := ms_low n
    dsimp only
    refine ⟨a_eq_g n hn, by omega, by omega, by omega, by omega⟩
  · intro n hn
    have h1 := ms_mono n hn
    have h2 := ms_succ_le n hn
    constructor <;> intro h <;> dsimp only at h ⊢ <;> omega
  · intro n hn
    have h1 := ms_mono n hn
    have h2 := ms_succ_le n hn
    dsimp only
    omega

end A094291C2Proof

/-! Part (iii): Fibonacci bounds and the limit. -/

namespace A094291C2Proof

open Filter Topology Real

lemma choose_le_fib (p q : ℕ) : p.choose q ≤ Nat.fib (p + q + 1) := by
  rw [Nat.fib_succ_eq_sum_choose]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => x.1.choose x.2)
    (fun _ _ => Nat.zero_le _) (a := (p, q)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)

lemma a_le_fib (n : ℕ) (hn : 1 ≤ n) : a n ≤ Nat.fib (n + 2) ^ 2 := by
  obtain ⟨j, k, hjk, hdom, hv⟩ := part1 n hn
  rw [← hv, value_eq_W n j k hdom]
  unfold W
  have h1 := (choose_le_fib (n - k) j).trans (Nat.fib_mono (show n - k + j + 1 ≤ n + 2 by omega))
  have h2 := (choose_le_fib (n - j) k).trans (Nat.fib_mono (show n - j + k + 1 ≤ n + 2 by omega))
  rw [sq]
  exact Nat.mul_le_mul h1 h2

lemma fib_le_a (n : ℕ) : Nat.fib (n + 1) ^ 2 ≤ (n + 1) ^ 2 * a n := by
  have hS : (Finset.HasAntidiagonal.antidiagonal n).Nonempty := ⟨(n, 0), by simp⟩
  obtain ⟨p, hp, hmax⟩ :=
    Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n) (fun x : ℕ × ℕ => x.1.choose x.2) hS
  have hsum : Nat.fib (n + 1) ≤ (n + 1) * p.1.choose p.2 := by
    rw [Nat.fib_succ_eq_sum_choose]
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, x.1.choose x.2
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, p.1.choose p.2 := Finset.sum_le_sum hmax
      _ = (n + 1) * p.1.choose p.2 := by simp [Finset.Nat.card_antidiagonal]
  have hfib : 0 < Nat.fib (n + 1) := Nat.fib_pos.2 (by omega)
  have hpos : 0 < p.1.choose p.2 := by
    rcases Nat.eq_zero_or_pos (p.1.choose p.2) with h | h
    · rw [h] at hsum; omega
    · exact h
  have hle : p.2 ≤ p.1 := by
    by_contra h
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos
    exact lt_irrefl _ hpos
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hW : p.1.choose p.2 ^ 2 ≤ a n := by
    have := W_le_a n p.2 p.2 (by omega)
    unfold W at this
    have e : n - p.2 = p.1 := by omega
    rw [e] at this
    simpa [sq] using this
  calc Nat.fib (n + 1) ^ 2 ≤ ((n + 1) * p.1.choose p.2) ^ 2 := Nat.pow_le_pow_left hsum 2
    _ = (n + 1) ^ 2 * p.1.choose p.2 ^ 2 := by ring
    _ ≤ (n + 1) ^ 2 * a n := Nat.mul_le_mul_left _ hW

lemma phi_fib (n : ℕ) : goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧
    goldenRatio ^ (n + 1) ≤ (Nat.fib (n + 3) : ℝ) := by
  induction n with
  | zero =>
    norm_num [Nat.fib_add_two]
    have : goldenRatio < 2 := Real.goldenRatio_lt_two
    linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : goldenRatio ^ (n + 1 + 1) = goldenRatio ^ n * goldenRatio ^ 2 := by ring
    rw [e, Real.goldenRatio_sq, show n + 1 + 3 = n + 2 + 2 by ring, Nat.fib_add_two]
    push_cast
    have : goldenRatio ^ n * (goldenRatio + 1) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by ring
    rw [this]
    have h3 : n + 2 + 1 = n + 3 := by ring
    rw [h3]
    linarith [ih.1, ih.2]

lemma fib_phi (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ goldenRatio ^ n ∧
    (Nat.fib (n + 2) : ℝ) ≤ goldenRatio ^ (n + 1) := by
  induction n with
  | zero =>
    norm_num [Nat.fib_add_two]
    exact le_of_lt Real.one_lt_goldenRatio
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : goldenRatio ^ (n + 1 + 1) = goldenRatio ^ n * goldenRatio ^ 2 := by ring
    rw [e, Real.goldenRatio_sq, show n + 1 + 2 = n + 1 + 2 by ring, Nat.fib_add_two]
    push_cast
    have : goldenRatio ^ n * (goldenRatio + 1) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by ring
    rw [this]
    linarith [ih.1, ih.2]

lemma log_a_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (a n) ≤ 2 * (n + 1) * Real.log goldenRatio := by
  have hpos : (0 : ℝ) < a n := by
    have := fib_le_a n
    have hf : 0 < Nat.fib (n + 1) := Nat.fib_pos.2 (by omega)
    have : 0 < a n := by
      rcases Nat.eq_zero_or_pos (a n) with h | h
      · rw [h] at this; simp at this
      · exact h
    exact_mod_cast this
  have h1 : (a n : ℝ) ≤ (goldenRatio ^ (n + 1)) ^ 2 := by
    have := a_le_fib n hn
    have h2 : ((Nat.fib (n + 2) ^ 2 : ℕ) : ℝ) ≤ (goldenRatio ^ (n + 1)) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (fib_phi n).2 2
    exact le_trans (by exact_mod_cast this) h2
  calc Real.log (a n) ≤ Real.log ((goldenRatio ^ (n + 1)) ^ 2) := Real.log_le_log hpos h1
    _ = 2 * (n + 1) * Real.log goldenRatio := by
      rw [← pow_mul, Real.log_pow]; push_cast; ring

lemma a_pos (n : ℕ) : (0 : ℝ) < a n := by
  have := fib_le_a n
  have hf : 0 < Nat.fib (n + 1) := Nat.fib_pos.2 (by omega)
  have : 0 < a n := by
    rcases Nat.eq_zero_or_pos (a n) with h | h
    · rw [h] at this; simp at this
    · exact h
  exact_mod_cast this

lemma log_a_lower (k : ℕ) :
    2 * k * Real.log goldenRatio - 2 * Real.log ((k + 1 : ℕ) + 1 : ℝ) ≤ Real.log (a (k + 1)) := by
  have hpos := a_pos (k + 1)
  have h1 : (goldenRatio ^ k) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * a (k + 1) := by
    have := fib_le_a (k + 1)
    have h2 : (goldenRatio ^ k) ^ 2 ≤ ((Nat.fib (k + 2) ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (phi_fib k).1 2
    refine le_trans h2 ?_
    exact_mod_cast this
  have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hpos.ne', ← pow_mul, Real.log_pow, Real.log_pow] at this
  push_cast at this ⊢
  linarith

lemma log_div_tendsto : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine (h.comp h2).congr ?_
  intro n
  simp

theorem part3 : Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / n)) atTop
    (𝓝 ((3 + Real.sqrt 5) / 2)) := by
  set L := Real.log goldenRatio
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlog : Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (2 * L)) := by
    have hlow : Tendsto (fun n : ℕ => 2 * L - 2 * L * (1 / (n : ℝ)) -
        2 * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (2 * L)) := by
      have := ((tendsto_const_nhds (x := 2 * L)).sub ((tendsto_const_nhds (x := 2 * L)).mul hinv)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul log_div_tendsto)
      simpa using this
    have hup : Tendsto (fun n : ℕ => 2 * L + 2 * L * (1 / (n : ℝ))) atTop (𝓝 (2 * L)) := by
      have := (tendsto_const_nhds (x := 2 * L)).add ((tendsto_const_nhds (x := 2 * L)).mul hinv)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have := log_a_lower k
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hk]
      have e : (2 * L - 2 * L * (1 / ((k + 1 : ℕ) : ℝ)) -
          2 * (Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))) * ((k + 1 : ℕ) : ℝ)
          = 2 * k * L - 2 * Real.log (((k + 1 : ℕ) : ℝ) + 1) := by
        field_simp
        push_cast
        ring
      rw [e]
      exact this
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := log_a_upper n hn
      have hk : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hk]
      have e : (2 * L + 2 * L * (1 / (n : ℝ))) * n = 2 * (n + 1) * L := by
        field_simp
      rw [e]
      exact this
  have hexp := (Real.continuous_exp.tendsto (2 * L)).comp hlog
  have hval : Real.exp (2 * L) = (3 + Real.sqrt 5) / 2 := by
    have : 2 * L = Real.log (goldenRatio ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [this, Real.exp_log (by positivity), Real.goldenRatio_sq]
    unfold goldenRatio
    ring
  rw [hval] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos (a_pos n)]
  congr 1
  ring

end A094291C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a094291_c2.main :=
  ⟨A094291C2Proof.part1, A094291C2Proof.part2, A094291C2Proof.part3⟩
