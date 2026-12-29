import OMAStatements.S_oeis_a377111_c2

/-!
Proof outline. Reduce the coordinate vectors of (2 + sqrt 2 + sqrt 3)^n modulo p. They
take finitely many values, so two of them agree, at indices i < j. For a prime p other
than 23 multiplication by 2 + sqrt 2 + sqrt 3 is invertible modulo p, because its
product with (-2) + (-5) sqrt 2 + (-3) sqrt 3 + (4) sqrt 6 is -23; so the vectors at 0 and
j - i agree, the reduced sequence is periodic from the start, and p divides a(k T) since
a(0) = 0. For p = 23 the reduced vectors are listed one by one until they repeat. In
both cases the indicator of p | a(n) is periodic from some point and holds there at least
once; `gap_core` turns this into infinitely many solutions and eventually periodic gaps,
by counting the solutions below n.
-/

namespace OMA.P_oeis_a377111_c2

open OMA.S_oeis_a377111_c2

/-- If the indicator of P repeats with period T from N on and P holds at some n0 ≥ N,
then P holds infinitely often and the gaps between consecutive solutions repeat with a
positive period c from some index on. -/
theorem gap_core (P : ℕ → Prop) [DecidablePred P] (N T n0 : ℕ) (hT : 0 < T)
    (hper : ∀ n, N ≤ n → (P (n + T) ↔ P n)) (hn0 : N ≤ n0) (h0 : P n0) :
    (setOf P).Infinite ∧ ∃ c M : ℕ, 0 < c ∧ ∀ j, M ≤ j →
      Nat.nth P (j + c + 1) - Nat.nth P (j + c) = Nat.nth P (j + 1) - Nat.nth P j := by
  have hits : ∀ k : ℕ, P (n0 + k * T) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := (hper (n0 + k * T) (by omega)).mpr ih
      rw [show n0 + (k + 1) * T = n0 + k * T + T by ring]
      exact this
  have hinf : (setOf P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨n0 + (b + 1) * T, hits (b + 1), ?_⟩
    have : b + 1 ≤ (b + 1) * T := Nat.le_mul_of_pos_right (b + 1) hT
    omega
  refine ⟨hinf, ?_⟩
  have hmono : Nat.count P N ≤ Nat.count P (N + T) := Nat.count_monotone P (by omega)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hmono
  have hcount : ∀ m : ℕ, Nat.count P (N + m + T) = Nat.count P (N + m) + c := by
    intro m
    induction m with
    | zero => simpa using hc
    | succ m ih =>
      have e1 : N + (m + 1) + T = (N + m + T) + 1 := by omega
      have e2 : N + (m + 1) = (N + m) + 1 := by omega
      rw [e1, e2, Nat.count_succ, Nat.count_succ, ih]
      have := hper (N + m) (by omega)
      by_cases hP : P (N + m)
      · rw [if_pos hP, if_pos (this.mpr hP)]; omega
      · rw [if_neg hP, if_neg (fun h => hP (this.mp h))]; omega
  have hcpos : 0 < c := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn0
    have h1 := hcount m
    have h2 : Nat.count P (N + m + 1) ≤ Nat.count P (N + m + T) :=
      Nat.count_monotone P (by omega)
    rw [Nat.count_succ, if_pos h0] at h2
    omega
  have shift : ∀ j, Nat.count P N ≤ j → Nat.nth P (j + c) = Nat.nth P j + T := by
    intro j hj
    have hx : P (Nat.nth P j) := Nat.nth_mem_of_infinite hinf j
    have hcx : Nat.count P (Nat.nth P j) = j := Nat.count_nth_of_infinite hinf j
    have hNx : N ≤ Nat.nth P j := by
      by_contra hlt
      have h2 : Nat.count P (Nat.nth P j + 1) ≤ Nat.count P N :=
        Nat.count_monotone P (by omega)
      rw [Nat.count_succ, if_pos hx] at h2
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hNx
    have hxT : P (Nat.nth P j + T) := (hper _ hNx).mpr hx
    have h3 : Nat.count P (Nat.nth P j + T) = j + c := by
      rw [hm, hcount m, ← hm, hcx]
    have h4 := Nat.nth_count hxT
    rw [h3] at h4
    exact h4
  refine ⟨c, Nat.count P N, hcpos, ?_⟩
  intro j hj
  have s1 := shift j hj
  have s2 := shift (j + 1) (by omega)
  rw [show j + c + 1 = j + 1 + c by omega, s1, s2]
  omega

/-- Multiplication by 2 + sqrt 2 + sqrt 3 over a commutative ring. -/
def stepR {R : Type} [CommRing R] (v : R × R × R × R) : R × R × R × R :=
  (2 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 2 * v.2.1 + 3 * v.2.2.2,
    v.1 + 2 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 2 * v.2.2.2)

/-- Multiplication by (-2) + (-5) sqrt 2 + (-3) sqrt 3 + (4) sqrt 6 over a commutative ring. -/
def backR {R : Type} [CommRing R] (v : R × R × R × R) : R × R × R × R :=
  ((-2) * v.1 + 2 * (-5) * v.2.1 + 3 * (-3) * v.2.2.1 + 6 * (4) * v.2.2.2,
    (-2) * v.2.1 + (-5) * v.1 + 3 * ((-3) * v.2.2.2 + (4) * v.2.2.1),
    (-2) * v.2.2.1 + (-3) * v.1 + 2 * ((-5) * v.2.2.2 + (4) * v.2.1),
    (-2) * v.2.2.2 + (4) * v.1 + (-5) * v.2.2.1 + (-3) * v.2.1)

theorem back_step {R : Type} [CommRing R] (v : R × R × R × R) :
    backR (stepR v) = ((-23) * v.1, (-23) * v.2.1, (-23) * v.2.2.1, (-23) * v.2.2.2) := by
  unfold backR stepR
  ext <;> simp <;> ring

/-- The coordinate vector of the n-th power, reduced modulo p. -/
def S (p n : ℕ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (((coords n).1 : ZMod p), ((coords n).2.1 : ZMod p), ((coords n).2.2.1 : ZMod p),
    ((coords n).2.2.2 : ZMod p))

theorem S_succ (p n : ℕ) : S p (n + 1) = stepR (S p n) := by
  simp only [S, coords]
  obtain ⟨c1, c2, c3, c6⟩ := coords n
  simp [stepR]

theorem S_fwd (p i j : ℕ) (h : S p i = S p j) (m : ℕ) : S p (i + m) = S p (j + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, S_succ, S_succ, ih]

theorem dvd_iff (p n : ℕ) : p ∣ a n ↔ (S p n).2.2.1 = 0 := by
  unfold a S
  exact (ZMod.natCast_eq_zero_iff _ p).symm

/-- From a repetition from index N on with a multiple at n0 ≥ N, the claim for p follows. -/
theorem finish (p N T n0 : ℕ) (hT : 0 < T) (h : S p N = S p (N + T))
    (hn0 : N ≤ n0) (hz : p ∣ a n0) :
    ∃ k : ℕ → ℕ,
    StrictMono k ∧ (∀ n : ℕ, p ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
    (∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j) := by
  have per : ∀ n, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := S_fwd p N (N + T) h m
    rw [dvd_iff, dvd_iff, show N + m + T = N + T + m by omega, this]
  obtain ⟨hinf, c, M, hc, hgap⟩ := gap_core (fun n => p ∣ a n) N T n0 hT per hn0 hz
  refine ⟨Nat.nth (fun n => p ∣ a n), Nat.nth_strictMono hinf, ?_, M, c, hc, ?_⟩
  · intro n
    constructor
    · intro h
      exact ⟨Nat.count (fun n => p ∣ a n) n, Nat.nth_count h⟩
    · rintro ⟨j, rfl⟩
      exact Nat.nth_mem_of_infinite hinf j
  · intro j hj
    unfold gap
    exact hgap j hj

theorem S_back (p : ℕ) [Fact p.Prime] (hpb : p ≠ 23) (i j : ℕ)
    (h : S p (i + 1) = S p (j + 1)) : S p i = S p j := by
  have hp := (Fact.out : p.Prime)
  have hN : ((-23 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((23 : ℕ) : ZMod p) = 0 := by
      have : ((-23 : ℤ) : ZMod p) = -((23 : ℕ) : ZMod p) := by push_cast; ring
      rw [this] at h0
      exact neg_eq_zero.mp h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hpb ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1)
  have hN' : ((-23) : ZMod p) ≠ 0 := by
    have : ((-23) : ZMod p) = ((-23 : ℤ) : ZMod p) := by push_cast; ring
    rw [this]; exact hN
  rw [S_succ, S_succ] at h
  have hb := congrArg backR h
  rw [back_step, back_step] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨e1, e2, e3, e4⟩ := hb
  ext
  · exact mul_left_cancel₀ hN' e1
  · exact mul_left_cancel₀ hN' e2
  · exact mul_left_cancel₀ hN' e3
  · exact mul_left_cancel₀ hN' e4

theorem S_zero_rep (p : ℕ) [Fact p.Prime] (hpb : p ≠ 23) :
    ∀ i d : ℕ, S p i = S p (i + d) → S p 0 = S p d := by
  intro i
  induction i with
  | zero => intro d h; simpa using h
  | succ i ih =>
    intro d h
    apply ih
    apply S_back p hpb
    rw [h]
    congr 1
    omega

theorem st_0 : S 23 0 = (1, 0, 0, 0) := by
  simp [S, coords]

theorem st_1 : S 23 1 = (2, 1, 1, 0) := by
  rw [S_succ, st_0]
  decide

theorem st_2 : S 23 2 = (9, 4, 4, 2) := by
  rw [S_succ, st_1]
  decide

theorem st_3 : S 23 3 = (15, 0, 21, 12) := by
  rw [S_succ, st_2]
  decide

theorem st_4 : S 23 4 = (1, 5, 12, 22) := by
  rw [S_succ, st_3]
  decide

theorem st_5 : S 23 5 = (2, 8, 0, 15) := by
  rw [S_succ, st_4]
  decide

theorem st_6 : S 23 6 = (20, 17, 9, 15) := by
  rw [S_succ, st_5]
  decide

theorem st_7 : S 23 7 = (9, 7, 22, 10) := by
  rw [S_succ, st_6]
  decide

theorem st_8 : S 23 8 = (6, 7, 4, 3) := by
  rw [S_succ, st_7]
  decide

theorem st_9 : S 23 9 = (15, 6, 20, 17) := by
  rw [S_succ, st_8]
  decide

theorem st_10 : S 23 10 = (10, 9, 20, 14) := by
  rw [S_succ, st_9]
  decide

theorem st_11 : S 23 11 = (6, 1, 9, 11) := by
  rw [S_succ, st_10]
  decide

theorem st_12 : S 23 12 = (18, 18, 0, 9) := by
  rw [S_succ, st_11]
  decide

theorem st_13 : S 23 13 = (3, 12, 13, 13) := by
  rw [S_succ, st_12]
  decide

theorem st_14 : S 23 14 = (0, 20, 9, 5) := by
  rw [S_succ, st_13]
  decide

theorem st_15 : S 23 15 = (21, 9, 5, 16) := by
  rw [S_succ, st_14]
  decide

theorem st_16 : S 23 16 = (6, 18, 17, 0) := by
  rw [S_succ, st_15]
  decide

theorem st_17 : S 23 17 = (7, 19, 17, 12) := by
  rw [S_succ, st_16]
  decide

theorem st_18 : S 23 18 = (11, 12, 19, 14) := by
  rw [S_succ, st_17]
  decide

theorem st_19 : S 23 19 = (11, 8, 8, 13) := by
  rw [S_succ, st_18]
  decide

theorem st_20 : S 23 20 = (16, 20, 7, 19) := by
  rw [S_succ, st_19]
  decide

theorem st_21 : S 23 21 = (1, 21, 22, 19) := by
  rw [S_succ, st_20]
  decide

theorem st_22 : S 23 22 = (18, 8, 14, 12) := by
  rw [S_succ, st_21]
  decide

theorem st_23 : S 23 23 = (2, 1, 1, 0) := by
  rw [S_succ, st_22]
  decide

theorem main' : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ → ℕ,
    StrictMono k ∧ (∀ n : ℕ, p ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
    (∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j) := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  by_cases hpb : p = 23
  · subst hpb
    refine finish 23 1 22 5 (by norm_num) ?_ (by norm_num) ?_
    · rw [st_1, st_23]
    · rw [dvd_iff, st_5]
  · obtain ⟨i, j, hij, hS⟩ := Finite.exists_ne_map_eq_of_infinite (S p)
    have key : ∃ T, 0 < T ∧ S p 0 = S p T := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨j - i, by omega, S_zero_rep p hpb i (j - i) ?_⟩
        rw [hS]; congr 1; omega
      · refine ⟨i - j, by omega, S_zero_rep p hpb j (i - j) ?_⟩
        rw [← hS]; congr 1; omega
    obtain ⟨T, hT, h0⟩ := key
    refine finish p 0 T 0 hT ?_ (le_refl 0) ?_
    · simpa using h0
    · unfold a
      simp [coords]

end OMA.P_oeis_a377111_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a377111_c2.main := OMA.P_oeis_a377111_c2.main'
