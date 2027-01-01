import OMAStatements.S_oeis_a298113_c2
import Mathlib

namespace A298113c2

open OMA.S_oeis_a298113_c2

variable {a b : ℕ → ℕ}

/-- The equation, in natural numbers: a(k+2) + b(k+1) = 2 b(k+2) + 4 (k+2). -/
theorem eqn (h : IsSolution a b) (k : ℕ) : a (k + 2) + b (k + 1) = 2 * b (k + 2) + 4 * (k + 2) := by
  obtain ⟨ha0, ha1, -, -, -, heq, -, -, -⟩ := h
  have e := heq (k + 2) (by omega)
  rw [ha0, ha1, show k + 2 - 1 = k + 1 by omega] at e
  push_cast at e
  omega

theorem b_lt (h : IsSolution a b) (n : ℕ) : b n < b (n + 1) :=
  h.2.2.2.2.2.2.2.1 (Nat.lt_succ_self n)

theorem b_ge (h : IsSolution a b) (n : ℕ) : n + 3 ≤ b n := by
  induction n with
  | zero => have := h.2.2.1; omega
  | succ n ih => have := b_lt h n; omega

theorem a_lt (h : IsSolution a b) (n : ℕ) : a n < a (n + 1) :=
  h.2.2.2.2.2.2.1 (Nat.lt_succ_self n)

/-- A value of b is not a value of a. -/
theorem b_not_a (h : IsSolution a b) (n m : ℕ) : a m ≠ b n := by
  intro e
  have hb := b_ge h n
  exact (h.2.2.2.2.2.2.2.2 (b n) (by omega)).mp ⟨n, rfl⟩ ⟨m, e⟩

/-- If b(n) + 1 is not a value of a, it is the next value of b. -/
theorem next1 (h : IsSolution a b) (n : ℕ) (hn : b n + 1 ∉ Set.range a) : b (n + 1) = b n + 1 := by
  have hB : StrictMono b := h.2.2.2.2.2.2.2.1
  obtain ⟨j, hj⟩ := (h.2.2.2.2.2.2.2.2 (b n + 1) (by omega)).mpr hn
  have h1 : n < j := hB.lt_iff_lt.mp (by omega)
  have h2 : b (n + 1) ≤ b j := hB.monotone (by omega)
  have h3 := b_lt h n
  omega

/-- Consecutive values of b differ by at most 2. -/
theorem gap2 (h : IsSolution a b) (n : ℕ) : b (n + 1) ≤ b n + 2 := by
  have hA : StrictMono a := h.2.2.2.2.2.2.1
  have hB : StrictMono b := h.2.2.2.2.2.2.2.1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : b n + 1 ∈ Set.range a
    · obtain ⟨m, hm⟩ := hn
      have hbn := b_ge h n
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have : a m ≤ a 1 := hA.monotone (by omega)
        have := h.2.1
        omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have e1 := eqn h k
      have e2 : a (k + 3) + b (k + 2) = 2 * b (k + 3) + 4 * (k + 3) := eqn h (k + 1)
      have l1 : b (k + 1) < b (k + 2) := b_lt h (k + 1)
      have l2 : b (k + 2) < b (k + 3) := b_lt h (k + 2)
      have hk : k + 2 ≤ n := hB.le_iff_le.mp (by omega)
      have g : b (k + 2) ≤ b (k + 1) + 2 := ih (k + 1) (by omega)
      have hn2 : b n + 2 ∉ Set.range a := by
        rintro ⟨j, hj⟩
        have hj1 : k + 2 < j := hA.lt_iff_lt.mp (by omega)
        have hj2 : a (k + 3) ≤ a j := hA.monotone (by omega)
        omega
      obtain ⟨j, hj⟩ := (h.2.2.2.2.2.2.2.2 (b n + 2) (by omega)).mpr hn2
      have h1 : n < j := hB.lt_iff_lt.mp (by omega)
      have h2 : b (n + 1) ≤ b j := hB.monotone (by omega)
      omega
    · rw [next1 h n hn]; omega

/-- If b(n) + 1 is a value of a, the next value of b is b(n) + 2. -/
theorem next2 (h : IsSolution a b) (n : ℕ) (hn : b n + 1 ∈ Set.range a) : b (n + 1) = b n + 2 := by
  have h1 := b_lt h n
  have h2 := gap2 h n
  have h3 : b (n + 1) ≠ b n + 1 := by
    intro e
    obtain ⟨m, hm⟩ := hn
    exact b_not_a h (n + 1) m (by omega)
  omega

/-- Counting: b(n) = n + 1 + K, where K = k + 2 is the number of values of a below b(n). -/
theorem count (h : IsSolution a b) (n : ℕ) :
    ∃ k, a (k + 1) < b n ∧ b n < a (k + 2) ∧ b n = n + 3 + k := by
  have hA : StrictMono a := h.2.2.2.2.2.2.1
  induction n with
  | zero =>
    have e0 : a 2 + b 1 = 2 * b 2 + 4 * 2 := eqn h 0
    have := h.2.1; have := h.2.2.1; have := h.2.2.2.1; have := h.2.2.2.2.1
    exact ⟨0, show a 1 < b 0 by omega, show b 0 < a 2 by omega, by omega⟩
  | succ n ih =>
    obtain ⟨k, h1, h2, h3⟩ := ih
    by_cases hn : b n + 1 ∈ Set.range a
    · have hb := next2 h n hn
      obtain ⟨m, hm⟩ := hn
      have hm1 : k + 1 < m := hA.lt_iff_lt.mp (by omega)
      have hm2 : m ≤ k + 2 := hA.le_iff_le.mp (by omega)
      obtain rfl : m = k + 2 := by omega
      have h4 : a (k + 2) < a (k + 3) := a_lt h (k + 2)
      have h5 : a (k + 3) ≠ b (n + 1) := b_not_a h (n + 1) (k + 3)
      exact ⟨k + 1, show a (k + 2) < b (n + 1) by omega, show b (n + 1) < a (k + 3) by omega, by omega⟩
    · have hb := next1 h n hn
      have h5 : a (k + 2) ≠ b n + 1 := fun e => hn ⟨k + 2, e⟩
      exact ⟨k, by omega, by omega, by omega⟩

theorem b3 (h : IsSolution a b) : b 3 = 6 := by
  have hA : StrictMono a := h.2.2.2.2.2.2.1
  have e : a 2 + b 1 = 2 * b 2 + 4 * 2 := eqn h 0
  have := h.2.1; have := h.2.2.2.1; have hb2 := h.2.2.2.2.1
  have hn : b 2 + 1 ∉ Set.range a := by
    rintro ⟨j, hj⟩
    have h1 : 1 < j := hA.lt_iff_lt.mp (by omega)
    have h2 : j < 2 := hA.lt_iff_lt.mp (by omega)
    omega
  have : b 3 = b 2 + 1 := next1 h 2 hn
  omega

theorem b4 (h : IsSolution a b) : b 4 = 7 := by
  have hA : StrictMono a := h.2.2.2.2.2.2.1
  have e : a 2 + b 1 = 2 * b 2 + 4 * 2 := eqn h 0
  have := h.2.1; have := h.2.2.2.1; have hb2 := h.2.2.2.2.1
  have hb3 := b3 h
  have hn : b 3 + 1 ∉ Set.range a := by
    rintro ⟨j, hj⟩
    have h1 : 1 < j := hA.lt_iff_lt.mp (by omega)
    have h2 : j < 2 := hA.lt_iff_lt.mp (by omega)
    omega
  have : b 4 = b 3 + 1 := next1 h 3 hn
  omega

theorem sqrt5_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.25 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  constructor <;> nlinarith

/-- The bounds, with the sharper upper bound 2 from n = 5 on, by strong induction. -/
theorem bounds (h : IsSolution a b) (n : ℕ) :
    (1 : ℝ) / 2 < (b n : ℝ) - n * (Real.sqrt 5 - 1) ∧
    (5 ≤ n → (b n : ℝ) - n * (Real.sqrt 5 - 1) < 2) ∧
    (1 ≤ n → (b n : ℝ) - n * (Real.sqrt 5 - 1) < 3) := by
  obtain ⟨hs1, hs2⟩ := sqrt5_bounds
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  set s := Real.sqrt 5 with hsdef
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, h1, h2, h3⟩ := count h n
    have hbn : (b n : ℝ) = n + 3 + k := by exact_mod_cast h3
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hv0 := h.2.1
    have hv1 := h.2.2.2.1
    have hv2 := h.2.2.2.2.1
    have hv3 := b3 h
    have hv4 := b4 h
    have e0 : a 2 + b 1 = 2 * b 2 + 4 * 2 := eqn h 0
    have e1 : a 3 + b 2 = 2 * b 3 + 4 * 3 := eqn h 1
    have e2 : a 4 + b 3 = 2 * b 4 + 4 * 4 := eqn h 2
    -- the upper bounds
    have up : (5 ≤ n → (b n : ℝ) - n * (s - 1) < 2) ∧ (1 ≤ n → (b n : ℝ) - n * (s - 1) < 3) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        constructor
        · intro h5
          have h5' : (5 : ℝ) ≤ n := by exact_mod_cast h5
          rw [hbn]; push_cast; nlinarith
        · intro h5
          have h5' : (1 : ℝ) ≤ n := by exact_mod_cast h5
          rw [hbn]; push_cast; nlinarith
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have e := eqn h i
        have h1' : a (i + 2) < b n := h1
        have l : b (i + 1) < b (i + 2) := b_lt h (i + 1)
        have g := b_ge h (i + 2)
        have hlow : b (i + 2) + 3 * (i + 2) ≤ n := by omega
        have hlow' : (b (i + 2) : ℝ) + 3 * ((i : ℝ) + 2) ≤ n := by exact_mod_cast hlow
        have hih := (ih (i + 2) (by omega)).1
        push_cast at hih
        have p1 := mul_le_mul_of_nonneg_left hlow' (show (0 : ℝ) ≤ s - 2 by linarith)
        have p2 := mul_lt_mul_of_pos_left hih (show (0 : ℝ) < s - 2 by linarith)
        have key : (b n : ℝ) - n * (s - 1) < 2 := by
          rw [hbn]; push_cast; nlinarith
        exact ⟨fun _ => key, fun _ => by linarith⟩
    refine ⟨?_, up.1, up.2⟩
    -- the lower bound
    rcases Nat.lt_or_ge k 3 with hk | hk
    · have hn : (n : ℝ) ≤ 4 * k + 10 := by
        have : n ≤ 4 * k + 10 := by
          interval_cases k <;> (try simp only [Nat.zero_add, Nat.reduceAdd] at h1 h2) <;> omega
        exact_mod_cast this
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [hbn]; nlinarith
    · have e := eqn h k
      have g : b (k + 2) ≤ b (k + 1) + 2 := gap2 h (k + 1)
      have hup : n ≤ b (k + 2) + 3 * (k + 2) := by omega
      have hup' : (n : ℝ) ≤ (b (k + 2) : ℝ) + 3 * ((k : ℝ) + 2) := by exact_mod_cast hup
      have hkn : k + 2 < n := by
        obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have e' := eqn h i
        have h1' : a (i + 2) < b n := h1
        have l : b (i + 1) < b (i + 2) := b_lt h (i + 1)
        have g' := b_ge h (i + 2)
        omega
      have hih := (ih (k + 2) hkn).2.1 (by omega)
      push_cast at hih
      have p1 := mul_le_mul_of_nonneg_left hup' (show (0 : ℝ) ≤ s - 2 by linarith)
      have p2 := mul_lt_mul_of_pos_left hih (show (0 : ℝ) < s - 2 by linarith)
      rw [hbn]; nlinarith

end A298113c2

/-! ### Existence: construction of the pair

The rule used here (b(n+1) = b(n) + 1, plus 1 more when b(n) + 1 is one of the values a(m), 2 <= m <= n) is the
natural one and is also the rule described in the header of the parent's disproof upstream
(proofs/oeis-a298113.lean, credited there to @agchua), which we had read; the Lean development below is new. -/

namespace A298113c2

open OMA.S_oeis_a298113_c2

open Classical in
/-- b(0) = 3; b(n+1) = b(n) + 2 if b(n) + 1 = 2 b(m) - b(m-1) + 4 m for some 2 <= m <= n, else b(n) + 1.
(`min m n` is `m`; it is written so that the recursion is visibly well-founded.) -/
noncomputable def sB : ℕ → ℕ
  | 0 => 3
  | n + 1 =>
    if ∃ m, m ≤ n ∧ 2 ≤ m ∧ 2 * sB (min m n) + 4 * m = sB n + 1 + sB (min m n - 1) then sB n + 2
    else sB n + 1
termination_by n => n
decreasing_by all_goals omega

noncomputable def sA (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else 2 * sB n + 4 * n - sB (n - 1)

theorem sB_zero : sB 0 = 3 := by rw [sB]

theorem sB_cases (n : ℕ) :
    (sB (n + 1) = sB n + 2 ∧ ∃ m, m ≤ n ∧ 2 ≤ m ∧ 2 * sB m + 4 * m = sB n + 1 + sB (m - 1)) ∨
    (sB (n + 1) = sB n + 1 ∧ ∀ m, m ≤ n → 2 ≤ m → 2 * sB m + 4 * m ≠ sB n + 1 + sB (m - 1)) := by
  by_cases hh : ∃ m, m ≤ n ∧ 2 ≤ m ∧ 2 * sB (min m n) + 4 * m = sB n + 1 + sB (min m n - 1)
  · left
    refine ⟨by rw [sB, if_pos hh], ?_⟩
    obtain ⟨m, hm, h2, e⟩ := hh
    rw [min_eq_left hm] at e
    exact ⟨m, hm, h2, e⟩
  · right
    exact ⟨by rw [sB, if_neg hh], fun m hm h2 e => hh ⟨m, hm, h2, by rw [min_eq_left hm]; exact e⟩⟩

theorem sB_lt (n : ℕ) : sB n < sB (n + 1) := by
  rcases sB_cases n with h | h <;> omega

theorem sB_le (n : ℕ) : sB (n + 1) ≤ sB n + 2 := by
  rcases sB_cases n with h | h <;> omega

theorem sB_mono : StrictMono sB := strictMono_nat_of_lt_succ sB_lt

theorem sB_ge (n : ℕ) : n + 3 ≤ sB n := by
  induction n with
  | zero => rw [sB_zero]
  | succ n ih => have := sB_lt n; omega

theorem sB_one : sB 1 = 4 := by
  have := sB_zero
  rcases sB_cases 0 with ⟨-, m, hm, h2, -⟩ | ⟨h, -⟩
  · omega
  · have h' : sB 1 = sB 0 + 1 := h
    omega

theorem sB_two : sB 2 = 5 := by
  have := sB_one
  rcases sB_cases 1 with ⟨-, m, hm, h2, -⟩ | ⟨h, -⟩
  · omega
  · have h' : sB 2 = sB 1 + 1 := h
    omega

theorem sA_eq (k : ℕ) : sA (k + 2) + sB (k + 1) = 2 * sB (k + 2) + 4 * (k + 2) := by
  have h := sB_lt (k + 1)
  have e : sA (k + 2) = 2 * sB (k + 2) + 4 * (k + 2) - sB (k + 1) := by
    simp [sA]
  have h' : sB (k + 1) < sB (k + 2) := h
  omega

theorem sA_step (k : ℕ) : sA (k + 2) + 4 ≤ sA (k + 3) := by
  have e1 := sA_eq k
  have e2 : sA (k + 3) + sB (k + 2) = 2 * sB (k + 3) + 4 * (k + 3) := sA_eq (k + 1)
  have h1 : sB (k + 2) < sB (k + 3) := sB_lt (k + 2)
  have h2 : sB (k + 2) ≤ sB (k + 1) + 2 := sB_le (k + 1)
  omega

theorem sA_zero : sA 0 = 1 := by simp [sA]

theorem sA_one : sA 1 = 2 := by simp [sA]

theorem sA_lt (n : ℕ) : sA n < sA (n + 1) := by
  match n with
  | 0 => rw [sA_zero, sA_one]; omega
  | 1 =>
    have e : sA 2 + sB 1 = 2 * sB 2 + 4 * 2 := sA_eq 0
    have := sB_one; have := sB_two; have := sA_one
    show sA 1 < sA 2
    omega
  | k + 2 => have := sA_step k; show sA (k + 2) < sA (k + 3); omega

theorem sA_mono : StrictMono sA := strictMono_nat_of_lt_succ sA_lt

/-- The two cases of the definition of `sB`, in terms of `sA`. -/
theorem step_hit (n : ℕ) :
    (sB (n + 1) = sB n + 2 ∧ ∃ k, k + 2 ≤ n ∧ sA (k + 2) = sB n + 1) ∨
    (sB (n + 1) = sB n + 1 ∧ ∀ k, k + 2 ≤ n → sA (k + 2) ≠ sB n + 1) := by
  rcases sB_cases n with ⟨h, m, hm, h2, e⟩ | ⟨h, hno⟩
  · left
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have e' := sA_eq k
    rw [show k + 2 - 1 = k + 1 by omega] at e
    exact ⟨h, k, hm, by omega⟩
  · right
    refine ⟨h, fun k hk e => ?_⟩
    have e' := sA_eq k
    have := hno (k + 2) hk (by omega)
    rw [show k + 2 - 1 = k + 1 by omega] at this
    omega

theorem no_consec (k k' : ℕ) : sA (k + 2) ≠ sA (k' + 2) + 1 := by
  rcases lt_trichotomy k k' with h | h | h
  · have : sA (k + 2) < sA (k' + 2) := sA_mono (by omega)
    omega
  · subst h; omega
  · have h1 : sA (k' + 3) ≤ sA (k + 2) := sA_mono.monotone (by omega)
    have h2 := sA_step k'
    omega

theorem disjoint (n m : ℕ) : sA m ≠ sB n := by
  intro e
  have hb := sB_ge n
  match m with
  | 0 => rw [sA_zero] at e; omega
  | 1 => rw [sA_one] at e; omega
  | k + 2 =>
    have e1 := sA_eq k
    have l1 : sB (k + 1) < sB (k + 2) := sB_lt (k + 1)
    have hkn : k + 2 < n := sB_mono.lt_iff_lt.mp (by omega)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rcases step_hit n' with ⟨h, k', hk', e'⟩ | ⟨h, hno⟩
    · exact no_consec k k' (by omega)
    · exact hno k (by omega) (by omega)

theorem locate (x : ℕ) (hx : 3 ≤ x) : ∃ n, sB n ≤ x ∧ x < sB (n + 1) := by
  induction x, hx using Nat.le_induction with
  | base => exact ⟨0, by rw [sB_zero], by have := sB_lt 0; have := sB_zero; omega⟩
  | succ x hx ih =>
    obtain ⟨n, h1, h2⟩ := ih
    by_cases hlt : x + 1 < sB (n + 1)
    · exact ⟨n, by omega, hlt⟩
    · exact ⟨n + 1, by omega, by have := sB_lt (n + 1); omega⟩

theorem sol : IsSolution sA sB := by
  refine ⟨sA_zero, sA_one, sB_zero, sB_one, sB_two, ?_, sA_mono, sB_mono, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have e := sA_eq k
    rw [sA_zero, sA_one, show k + 2 - 1 = k + 1 by omega]
    push_cast
    omega
  · intro m hm
    constructor
    · rintro ⟨n, hn⟩ ⟨j, hj⟩
      exact disjoint n j (by omega)
    · intro hnot
      have h1 : m ≠ 1 := fun e => hnot ⟨0, by rw [sA_zero, e]⟩
      have h2 : m ≠ 2 := fun e => hnot ⟨1, by rw [sA_one, e]⟩
      obtain ⟨n, hn1, hn2⟩ := locate m (by omega)
      by_cases hmn : sB n = m
      · exact ⟨n, hmn⟩
      · exfalso
        rcases step_hit n with ⟨h, k, hk, e⟩ | ⟨h, -⟩
        · exact hnot ⟨k + 2, by omega⟩
        · omega

end A298113c2

theorem OMA.solution : type_of% @OMA.S_oeis_a298113_c2.main := by
  refine ⟨⟨A298113c2.sA, A298113c2.sB, A298113c2.sol⟩, ?_⟩
  intro a b h n hn
  have := A298113c2.bounds h n
  exact ⟨this.1, this.2.2 hn⟩
