import OMAStatements.S_oeis_a188571_c2

/-!
Proof outline. Reduce the coordinate vectors of (1 + sqrt 2 + sqrt 3)^n modulo p. They
take finitely many values, so two of them agree, at indices i < j. For an odd prime p
multiplication by 1 + sqrt 2 + sqrt 3 is invertible modulo p, because its product with
-2 - sqrt 2 + sqrt 6 is -4; so the vectors at 0 and j - i agree, the reduced sequence
is periodic with period T = j - i from the start, and p divides a(k T) since a(0) = 0.
For p = 2 the vector at n = 2 is even, and so are all later ones. The recurrence holds
for the whole coordinate vector, by expanding four steps.
-/

namespace OMA.P_oeis_a188571_c2

open OMA.S_oeis_a188571_c2

/-- Multiplication by 1 + sqrt 2 + sqrt 3 over any commutative ring. -/
def stepR {R : Type} [CommRing R] (v : R × R × R × R) : R × R × R × R :=
  (v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + v.2.1 + 3 * v.2.2.2,
    v.1 + v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + v.2.2.2)

/-- Multiplication by -2 - sqrt 2 + sqrt 6 over any commutative ring. -/
def backR {R : Type} [CommRing R] (v : R × R × R × R) : R × R × R × R :=
  (-2 * v.1 - 2 * v.2.1 + 6 * v.2.2.2, -v.1 - 2 * v.2.1 + 3 * v.2.2.1,
    2 * v.2.1 - 2 * v.2.2.1 - 2 * v.2.2.2, v.1 - v.2.2.1 - 2 * v.2.2.2)

theorem back_step {R : Type} [CommRing R] (v : R × R × R × R) :
    backR (stepR v) = (-4 * v.1, -4 * v.2.1, -4 * v.2.2.1, -4 * v.2.2.2) := by
  unfold backR stepR
  ext <;> simp <;> ring

/-- The coordinate vector of the n-th power, reduced modulo p. -/
def S (p n : ℕ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (((quadPow n).1 : ZMod p), ((quadPow n).2.1 : ZMod p), ((quadPow n).2.2.1 : ZMod p),
    ((quadPow n).2.2.2 : ZMod p))

theorem S_succ (p n : ℕ) : S p (n + 1) = stepR (S p n) := by
  unfold S stepR
  rw [show quadPow (n + 1) = quadStep (quadPow n) from rfl]
  obtain ⟨c1, c2, c3, c6⟩ := quadPow n
  simp [quadStep]

theorem S_fwd (p i j : ℕ) (h : S p i = S p j) (m : ℕ) : S p (i + m) = S p (j + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, S_succ, S_succ, ih]

theorem dvd_iff (p n : ℕ) [NeZero p] : (p : ℤ) ∣ a n ↔ (S p n).2.1 = 0 := by
  unfold a S
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).symm

/-- From a repetition from index N on with a multiple at n0 ≥ N, both claims follow. -/
theorem finish (p N T n0 : ℕ) [NeZero p] (hT : 0 < T) (h : S p N = S p (N + T))
    (hn0 : N ≤ n0) (hz : (p : ℤ) ∣ a n0) :
    (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ (p : ℤ) ∣ a n) ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → ((p : ℤ) ∣ a (n + T) ↔ (p : ℤ) ∣ a n) := by
  have per : ∀ n, N ≤ n → S p (n + T) = S p n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := S_fwd p N (N + T) h m
    rw [this]
    congr 1
    omega
  have perk : ∀ k : ℕ, S p (n0 + k * T) = S p n0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n0 + (k + 1) * T = (n0 + k * T) + T by ring, per _ (by omega), ih]
  constructor
  · intro M
    refine ⟨n0 + M * T, ?_, ?_⟩
    · have : M ≤ M * T := Nat.le_mul_of_pos_right M hT
      omega
    · rw [dvd_iff, perk, ← dvd_iff]
      exact hz
  · refine ⟨N, T, hT, ?_⟩
    intro n hn
    rw [dvd_iff, dvd_iff, per n hn]

theorem S_back (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (i j : ℕ)
    (h : S p (i + 1) = S p (j + 1)) : S p i = S p j := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have hp := (Fact.out : p.Prime)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
      exact hp2 this
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hm4 : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4
  rw [S_succ, S_succ] at h
  have hb := congrArg backR h
  rw [back_step, back_step] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨e1, e2, e3, e4⟩ := hb
  ext
  · exact mul_left_cancel₀ hm4 e1
  · exact mul_left_cancel₀ hm4 e2
  · exact mul_left_cancel₀ hm4 e3
  · exact mul_left_cancel₀ hm4 e4

theorem S_zero_rep (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ i d : ℕ, S p i = S p (i + d) → S p 0 = S p d := by
  intro i
  induction i with
  | zero => intro d h; simpa using h
  | succ i ih =>
    intro d h
    apply ih
    apply S_back p hp2
    rw [h]
    congr 1
    omega

theorem both (p : ℕ) (hp : Nat.Prime p) : (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n) ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → ((p : ℤ) ∣ a (n + T) ↔ (p : ℤ) ∣ a n) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine finish 2 2 1 2 (by norm_num) ?_ (le_refl 2) ?_
    · unfold S
      simp only [quadPow, quadStep]
      decide
    · unfold a
      simp only [quadPow, quadStep]
      decide
  · obtain ⟨i, j, hij, hS⟩ := Finite.exists_ne_map_eq_of_infinite (S p)
    have key : ∃ T, 0 < T ∧ S p 0 = S p T := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨j - i, by omega, S_zero_rep p hp2 i (j - i) ?_⟩
        rw [hS]; congr 1; omega
      · refine ⟨i - j, by omega, S_zero_rep p hp2 j (i - j) ?_⟩
        rw [← hS]; congr 1; omega
    obtain ⟨T, hT, h0⟩ := key
    refine finish p 0 T 0 hT ?_ (le_refl 0) ?_
    · simpa using h0
    · unfold a
      simp [quadPow]

theorem rec (m : ℕ) :
    a (m + 4) = 4 * a (m + 3) + 4 * a (m + 2) - 16 * a (m + 1) + 8 * a m := by
  unfold a
  simp only [quadPow]
  obtain ⟨c1, c2, c3, c6⟩ := quadPow m
  simp only [quadStep]
  ring

theorem main' :
    (∀ p : ℕ, Nat.Prime p → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n) ∧
    (∀ n : ℕ, 4 ≤ n → a n = 4 * a (n - 1) + 4 * a (n - 2) - 16 * a (n - 3) + 8 * a (n - 4)) ∧
    ∀ p : ℕ, Nat.Prime p →
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → ((p : ℤ) ∣ a (n + T) ↔ (p : ℤ) ∣ a n) := by
  refine ⟨fun p hp => (both p hp).1, ?_, fun p hp => (both p hp).2⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := rec m
  rw [show 4 + m - 1 = m + 3 by omega, show 4 + m - 2 = m + 2 by omega,
    show 4 + m - 3 = m + 1 by omega, show 4 + m - 4 = m by omega, show 4 + m = m + 4 by omega]
  exact h

end OMA.P_oeis_a188571_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a188571_c2.main := OMA.P_oeis_a188571_c2.main'
