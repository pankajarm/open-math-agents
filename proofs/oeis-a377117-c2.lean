import OMAStatements.S_oeis_a377117_c2
import Mathlib

/-!
Proof outline. For n ≥ 2 the term a(n) is the first coordinate of the state at n - 1,
and the states follow u -> (u2, u3, 6 (u1 + u2)) from (0, 4, 6). Reduce the states modulo
p. They take finitely many values, so two of them agree, at indices i < j. For a prime p
other than 2 and 3 the step is invertible modulo p (6 is invertible), so the states at 0
and T = j - i agree; the first coordinate of the state at 0 is 0, hence p divides
a(T + 1), and the reduced states are periodic. For p = 2 the states at 1 and 2 are zero,
for p = 3 the states at 2 and 3 are zero. In all cases the indicator of p | a(n) is
periodic from some point and holds there at least once; `gap_core` turns this into
infinitely many solutions and eventually periodic gaps, by counting the solutions below n.
-/

namespace OMA.P_oeis_a377117_c2

open OMA.S_oeis_a377117_c2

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

/-- Six times the inverse of the step, over a commutative ring. -/
def backR {R : Type} [CommRing R] (v : R × R × R) : R × R × R :=
  (v.2.2 - 6 * v.1, 6 * v.1, 6 * v.2.1)

theorem back_step {R : Type} [CommRing R] (v : R × R × R) :
    backR (advance v) = (6 * v.1, 6 * v.2.1, 6 * v.2.2) := by
  unfold backR advance
  ext <;> simp <;> ring

/-- The state at index n, reduced modulo p. -/
def S (p n : ℕ) : ZMod p × ZMod p × ZMod p :=
  (((state ℕ n).1 : ZMod p), ((state ℕ n).2.1 : ZMod p), ((state ℕ n).2.2 : ZMod p))

theorem S_succ (p n : ℕ) : S p (n + 1) = advance (S p n) := by
  unfold S
  rw [show state ℕ (n + 1) = advance (state ℕ n) from Function.iterate_succ_apply' _ _ _]
  obtain ⟨c0, c1, c2⟩ := state ℕ n
  simp [advance]

theorem S_fwd (p i j : ℕ) (h : S p i = S p j) (m : ℕ) : S p (i + m) = S p (j + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, S_succ, S_succ, ih]

theorem dvd_iff (p k : ℕ) (hk : 1 ≤ k) : p ∣ a (k + 1) ↔ (S p k).1 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show a (1 + j + 1) = (state ℕ (1 + j)).1 by rw [show 1 + j + 1 = j + 2 by omega, show 1 + j = j + 1 by omega]; rfl]
  unfold S
  exact (ZMod.natCast_eq_zero_iff _ p).symm

/-- From a repetition of the states from index K ≥ 1 on with a zero first coordinate at
k0 ≥ K, the claim for p follows. -/
theorem finish (p K T k0 : ℕ) (hK : 1 ≤ K) (hT : 0 < T) (h : S p K = S p (K + T))
    (hk0 : K ≤ k0) (hz : (S p k0).1 = 0) :
    {n : ℕ | p ∣ a n}.Infinite ∧
    ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K, gap p (i + L) = gap p i := by
  have per : ∀ n, K + 1 ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := S_fwd p K (K + T) h m
    rw [show K + 1 + m + T = (K + T + m) + 1 by omega, show K + 1 + m = (K + m) + 1 by omega,
      dvd_iff p _ (by omega), dvd_iff p _ (by omega), this]
  have hz' : p ∣ a (k0 + 1) := (dvd_iff p k0 (by omega)).mpr hz
  obtain ⟨hinf, c, M, hc, hgap⟩ :=
    gap_core (fun n => p ∣ a n) (K + 1) T (k0 + 1) hT per (by omega) hz'
  refine ⟨hinf, M, c, hc, ?_⟩
  intro i hi
  unfold gap
  exact hgap i hi

theorem S_back (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (i j : ℕ)
    (h : S p (i + 1) = S p (j + 1)) : S p i = S p j := by
  have hp := (Fact.out : p.Prime)
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h0
    have : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have h23 : p ∣ 2 * 3 := by simpa using this
    rcases (Nat.Prime.dvd_mul hp).mp h23 with h2 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  rw [S_succ, S_succ] at h
  have hb := congrArg backR h
  rw [back_step, back_step] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨e1, e2, e3⟩ := hb
  ext
  · exact mul_left_cancel₀ h6 e1
  · exact mul_left_cancel₀ h6 e2
  · exact mul_left_cancel₀ h6 e3

theorem S_zero_rep (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∀ i d : ℕ, S p i = S p (i + d) → S p 0 = S p d := by
  intro i
  induction i with
  | zero => intro d h; simpa using h
  | succ i ih =>
    intro d h
    apply ih
    apply S_back p hp2 hp3
    rw [h]
    congr 1
    omega

theorem S_zero (p : ℕ) : S p 0 = (0, 4, 6) := by
  simp [S, state]

theorem st2_0 : S 2 0 = (0, 0, 0) := by
  rw [S_zero]
  decide

theorem st2_1 : S 2 1 = (0, 0, 0) := by
  rw [S_succ, st2_0]
  decide

theorem st2_2 : S 2 2 = (0, 0, 0) := by
  rw [S_succ, st2_1]
  decide

theorem st3_0 : S 3 0 = (0, 1, 0) := by
  rw [S_zero]
  decide

theorem st3_1 : S 3 1 = (1, 0, 0) := by
  rw [S_succ, st3_0]
  decide

theorem st3_2 : S 3 2 = (0, 0, 0) := by
  rw [S_succ, st3_1]
  decide

theorem st3_3 : S 3 3 = (0, 0, 0) := by
  rw [S_succ, st3_2]
  decide

theorem main' : primeGaps := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine finish 2 1 1 1 (le_refl 1) (by norm_num) ?_ (le_refl 1) ?_
    · rw [st2_1, st2_2]
    · rw [st2_1]
  by_cases hp3 : p = 3
  · subst hp3
    refine finish 3 2 1 2 (by norm_num) (by norm_num) ?_ (le_refl 2) ?_
    · rw [st3_2, st3_3]
    · rw [st3_2]
  · obtain ⟨i, j, hij, hS⟩ := Finite.exists_ne_map_eq_of_infinite (S p)
    have key : ∃ T, 0 < T ∧ S p 0 = S p T := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨j - i, by omega, S_zero_rep p hp2 hp3 i (j - i) ?_⟩
        rw [hS]; congr 1; omega
      · refine ⟨i - j, by omega, S_zero_rep p hp2 hp3 j (i - j) ?_⟩
        rw [← hS]; congr 1; omega
    obtain ⟨T, hT, h0⟩ := key
    have hTT : S p T = S p (T + T) := by
      have := S_fwd p 0 T h0 T
      simpa using this
    refine finish p T T T (by omega) hT hTT (le_refl T) ?_
    rw [← h0, S_zero]

end OMA.P_oeis_a377117_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a377117_c2.main := OMA.P_oeis_a377117_c2.main'
