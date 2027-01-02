import OMAStatements.S_oeis_a158793_c2
import Mathlib

-- Part (i) is proved by the proof on upstream main, proofs/oeis-a158793.lean (credit @mbilenko03), namespace renamed.
/-! Proof of Mathar's conjecture for A158793 (known-result formalization of an OEIS conjecture).
2 T(n,1) = Sum_k (-1)^(n-k) C(n,k) C(2k,k) - (-1)^n; that alternating sum equals the central trinomial
coefficient t(n) (both satisfy the same order-2 recurrence, Zeilberger certificates). With m = n - 1,
t(m+1) = P(m) + Q(m) by Pascal, and P(m) - Q(m) = (-1)^m by a telescoping recurrence, where
P(m) = Sum_i C(m+1,i) C(m-i,i) is A113682(m) after reflecting the sum. -/

namespace A158793C2Aux

open OMA.S_oeis_a158793_c2

open Finset

lemma L1 (N j : ℕ) : (N.choose j : ℚ) = ((N + 1).choose j : ℚ) * ((N : ℚ) + 1 - j) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.choose_mul_succ_eq N j
  rcases le_or_gt j (N + 1) with hj | hj
  · have e : (((N + 1 - j : ℕ)) : ℚ) = (N : ℚ) + 1 - j := by push_cast [hj]; ring
    rw [← e]; exact_mod_cast h
  · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- `C(n+1,k+1) = (n+1) C(n,k)/(k+1)` -/
lemma L3 (n k : ℕ) : ((n + 1).choose (k + 1) : ℚ) = ((n : ℚ) + 1) * (n.choose k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.add_one_mul_choose_eq n k
  exact_mod_cast h.symm

lemma cbS (k : ℕ) : ((k + 1).centralBinom : ℚ) = 2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have h := Nat.succ_mul_centralBinom_succ k
  have : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) = 2 * (2 * (k : ℕ) + 1) * (k.centralBinom : ℚ) := by
    exact_mod_cast h
  push_cast at this; linarith

lemma cb1 : Nat.centralBinom 1 = 2 := by decide

/-! ### the alternating sum `a(n) = Σ (-1)^k C(n,k) C(2k,k)` -/
noncomputable def fa (n k : ℕ) : ℚ := (-1) ^ k * (n.choose k : ℚ) * (k.centralBinom : ℚ)
noncomputable def ga (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => (-1) ^ k * ((k : ℚ) + 1) * (n.choose k : ℚ) * ((k + 1).centralBinom : ℚ)

lemma ptA (p k : ℕ) : ((p : ℚ) + 2) * fa (p + 2) k + (2 * (p : ℚ) + 3) * fa (p + 1) k - 3 * ((p : ℚ) + 1) * fa p k
    = ga (p + 1) (k + 1) - ga (p + 1) k := by
  rcases k with _ | j
  · simp [fa, ga, cb1]; ring
  · simp only [fa, ga]
    have e1 : ((p + 1).choose (j + 1) : ℚ) = ((p + 2).choose (j + 1) : ℚ) * ((p : ℚ) + 1 - j) / ((p : ℚ) + 2) := by
      rw [L1 (p + 1) (j + 1)]; push_cast; ring_nf
    have e2 : (p.choose (j + 1) : ℚ) = ((p + 1).choose (j + 1) : ℚ) * ((p : ℚ) - j) / ((p : ℚ) + 1) := by
      rw [L1 p (j + 1)]; push_cast; ring_nf
    have e3 : ((p + 1).choose j : ℚ) = ((p + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) / ((p : ℚ) + 2) := by
      rw [L3 (p + 1) j]; push_cast; field_simp; ring
    rw [cbS (j + 1), e2, e1, e3]
    push_cast
    field_simp
    ring

noncomputable def sa (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), fa n k

lemma sa_ext (n M : ℕ) (h : n + 1 ≤ M) : ∑ k ∈ range M, fa n k = sa n := by
  unfold sa; symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'; simp at hx hx'; unfold fa; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma recA (p : ℕ) : ((p : ℚ) + 2) * sa (p + 2) + (2 * (p : ℚ) + 3) * sa (p + 1) - 3 * ((p : ℚ) + 1) * sa p = 0 := by
  rw [← sa_ext (p + 2) (p + 3) (by omega), ← sa_ext (p + 1) (p + 3) (by omega), ← sa_ext p (p + 3) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [ptA]
  rw [Finset.sum_range_sub (fun k => ga (p + 1) k)]
  simp only [ga]
  rw [Nat.choose_eq_zero_of_lt (by omega : p + 1 < p + 2)]; simp

/-! ### trinomial `τ(n) = Σ C(n,2i) C(2i,i)` -/
noncomputable def ft (n i : ℕ) : ℚ := (n.choose (2 * i) : ℚ) * (i.centralBinom : ℚ)
noncomputable def gt (p : ℕ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => -4 * ((p : ℚ) + 1) * (p.choose (2 * i) : ℚ) * (i.centralBinom : ℚ)

lemma ptT (p i : ℕ) : ((p : ℚ) + 2) * ft (p + 2) i - (2 * (p : ℚ) + 3) * ft (p + 1) i - 3 * ((p : ℚ) + 1) * ft p i
    = gt p (i + 1) - gt p i := by
  rcases i with _ | j
  · simp [ft, gt]; ring
  · simp only [ft, gt]
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    have e1 : ((p + 1).choose (2 * (j + 1)) : ℚ) = ((p + 2).choose (2 * (j + 1)) : ℚ) * ((p : ℚ) - 2 * j) / ((p : ℚ) + 2) := by
      rw [L1 (p + 1) (2 * (j + 1))]; push_cast; ring_nf
    have e2 : (p.choose (2 * (j + 1)) : ℚ) = ((p + 1).choose (2 * (j + 1)) : ℚ) * ((p : ℚ) - 1 - 2 * j) / ((p : ℚ) + 1) := by
      rw [L1 p (2 * (j + 1))]; push_cast; ring_nf
    have e3 : ((p + 2).choose (2 * (j + 1)) : ℚ) = ((p : ℚ) + 2) * ((p : ℚ) + 1) * (p.choose (2 * j) : ℚ)
        / ((2 * (j : ℚ) + 2) * (2 * (j : ℚ) + 1)) := by
      rw [h2, L3 (p + 1) (2 * j + 1), L3 p (2 * j)]; push_cast; field_simp; ring
    rw [cbS j, e2, e1, e3]
    push_cast
    field_simp
    ring

noncomputable def tau (n : ℕ) : ℚ := ∑ i ∈ range (n + 1), ft n i

lemma tau_ext (n M : ℕ) (h : n + 1 ≤ M) : ∑ i ∈ range M, ft n i = tau n := by
  unfold tau; symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'; simp at hx hx'; unfold ft; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma recT (p : ℕ) : ((p : ℚ) + 2) * tau (p + 2) - (2 * (p : ℚ) + 3) * tau (p + 1) - 3 * ((p : ℚ) + 1) * tau p = 0 := by
  rw [← tau_ext (p + 2) (p + 3) (by omega), ← tau_ext (p + 1) (p + 3) (by omega), ← tau_ext p (p + 3) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [ptT]
  rw [Finset.sum_range_sub (fun i => gt p i)]
  simp only [gt]
  rw [Nat.choose_eq_zero_of_lt (by omega : p < 2 * (p + 2))]; simp

lemma sa_tau : ∀ n : ℕ, (-1) ^ n * sa n = tau n
  | 0 => by simp [sa, tau, fa, ft]
  | 1 => by simp [sa, tau, fa, ft, Finset.sum_range_succ, cb1]; norm_num
  | p + 2 => by
      have h0 := sa_tau p
      have h1 := sa_tau (p + 1)
      have hA := recA p
      have hT := recT p
      have hne : ((p : ℚ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      have e1 : ((-1 : ℚ) ^ (p + 2)) = (-1) ^ p := by ring
      have e2 : ((-1 : ℚ) ^ (p + 1)) = -(-1) ^ p := by ring
      rw [e2] at h1; rw [e1]
      linear_combination (-1 : ℚ) ^ p * hA - hT + (2 * (p : ℚ) + 3) * h1 + 3 * ((p : ℚ) + 1) * h0

/-! ### the signed sum `σ(m) = P(m) - Q(m) = (-1)^m` -/
noncomputable def bt (m i : ℕ) : ℚ := ((m + 1).choose i : ℚ) * ((m - i).choose i : ℚ)
noncomputable def qt (m j : ℕ) : ℚ := ((m + 1).choose (j + 1) : ℚ) * ((m - (j + 1)).choose j : ℚ)
noncomputable def Fs (m : ℕ) : ℕ → ℚ
  | 0 => bt m 0
  | j + 1 => if j + 1 ≤ m then bt m (j + 1) - qt m j else 0
noncomputable def Gs (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => 2 * bt m i

lemma ptS (m i : ℕ) : Fs (m + 1) i + Fs m i = Gs m (i + 1) - Gs m i := by
  rcases i with _ | j
  · simp [Fs, Gs, bt]; norm_num
  · simp only [Fs, Gs]
    rcases lt_trichotomy (j + 1) (m + 1) with h | h | h
    · obtain ⟨r, rfl⟩ : ∃ r, m = j + 1 + r := ⟨m - (j + 1), by omega⟩
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [bt, qt]
      rw [show j + 1 + r + 1 + 1 = j + r + 2 + 1 by ring, show j + 1 + r + 1 = j + r + 2 by ring]
      rw [show j + r + 2 - (j + 1) = r + 1 by omega, show j + 1 + r - (j + 1) = r by omega,
        show j + 1 + r - j = r + 1 by omega]
      have P1 : ((j + r + 2 + 1).choose (j + 1) : ℚ) = ((j + r + 2).choose j : ℚ) + ((j + r + 2).choose (j + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' (j + r + 2) j
      have P2 : ((r + 1).choose (j + 1) : ℚ) = (r.choose j : ℚ) + (r.choose (j + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' r j
      have P3 : ((r + 2).choose (j + 1) : ℚ) = ((r + 1).choose j : ℚ) + ((r + 1).choose (j + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' (r + 1) j
      have S1 : ((j + r + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((j + r + 2).choose j : ℚ) * ((r : ℚ) + 2) := by
        have h := Nat.choose_succ_right_eq (j + r + 2) j
        rw [show j + r + 2 - j = r + 2 by omega] at h
        exact_mod_cast h
      have S2 : ((r + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((r : ℚ) + 2) * ((r + 1).choose j : ℚ) := by
        have h : (((r + 1 + 1 : ℕ) : ℚ)) * ((r + 1).choose j : ℚ) = ((r + 1 + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq (r + 1) j
        push_cast at h ⊢; linarith
      have Sym : ((j + r + 2).choose j : ℚ) * ((r + 2).choose (j + 1) : ℚ)
          = ((j + r + 2).choose (j + 1) : ℚ) * ((r + 1).choose j : ℚ) := by
        have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
        apply mul_right_cancel₀ hj
        linear_combination ((j + r + 2).choose j : ℚ) * S2 - ((r + 1).choose j : ℚ) * S1
      rw [P1, P2]
      linear_combination Sym - ((j + r + 2).choose j : ℚ) * P3 - ((j + r + 2).choose j : ℚ) * P2
    · have hj : j = m := by omega
      subst hj
      rw [if_pos (by omega), if_neg (by omega)]
      simp only [bt, qt]
      rcases j with _ | m
      · simp
      · simp [Nat.choose_eq_zero_of_lt]
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [bt]
      rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1), show m - j = 0 by omega,
        Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
      simp

noncomputable def sig (m : ℕ) : ℚ := ∑ i ∈ range (m + 2), Fs m i

lemma sig_ext (m M : ℕ) (h : m + 2 ≤ M) : ∑ i ∈ range M, Fs m i = sig m := by
  unfold sig; symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
    simp only [Fs]; rw [if_neg (by omega)]

lemma recS (m : ℕ) : sig (m + 1) + sig m = 0 := by
  rw [← sig_ext (m + 1) (m + 3) (by omega), ← sig_ext m (m + 3) (by omega), ← Finset.sum_add_distrib]
  simp_rw [ptS]
  rw [Finset.sum_range_sub (fun i => Gs m i)]
  simp only [Gs, bt]
  rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2)]; simp

lemma sig_val : ∀ m : ℕ, sig m = (-1) ^ m
  | 0 => by simp [sig, Fs, bt, Finset.sum_range_succ]
  | m + 1 => by
      have h := recS m
      rw [sig_val m] at h
      rw [pow_succ]; linarith

noncomputable def PP (m : ℕ) : ℚ := ∑ i ∈ range (m + 1), bt m i
noncomputable def QQ (m : ℕ) : ℚ := ∑ j ∈ range m, qt m j

lemma sig_PQ (m : ℕ) : sig m = PP m - QQ m := by
  unfold sig PP QQ
  rw [Finset.sum_range_succ (fun i => Fs m i) (m + 1), Finset.sum_range_succ' (fun i => Fs m i) m,
    Finset.sum_range_succ' (fun i => bt m i) m]
  have h0 : Fs m (m + 1) = 0 := by simp only [Fs]; rw [if_neg (by omega)]
  have h1 : Fs m 0 = bt m 0 := rfl
  have : ∀ j ∈ range m, Fs m (j + 1) = bt m (j + 1) - qt m j := by
    intro j hj; simp at hj; simp only [Fs]; rw [if_pos (by omega)]
  rw [h0, h1, Finset.sum_congr rfl this, Finset.sum_sub_distrib]; ring

lemma tau_PQ (m : ℕ) : tau (m + 1) = PP m + QQ m := by
  have hterm : ∀ i ∈ range (m + 1 + 1), ft (m + 1) i = ((m + 1).choose i : ℚ) * ((m + 1 - i).choose i : ℚ) := by
    intro i _
    unfold ft
    rw [Nat.centralBinom_eq_two_mul_choose]
    rcases le_or_gt (2 * i) (m + 1) with h | h
    · have := Nat.choose_mul (n := m + 1) (k := 2 * i) (s := i) (by omega)
      rw [show 2 * i - i = i by omega] at this
      exact_mod_cast this
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m + 1 - i < i)]; simp
  unfold tau PP QQ
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_succ' (fun i => ((m + 1).choose i : ℚ) * ((m + 1 - i).choose i : ℚ)) (m + 1),
    Finset.sum_range_succ (fun j => ((m + 1).choose (j + 1) : ℚ) * ((m + 1 - (j + 1)).choose (j + 1) : ℚ)) m,
    Finset.sum_range_succ' (fun i => bt m i) m]
  rw [show m + 1 - (m + 1) = 0 by omega, Nat.choose_eq_zero_of_lt (by omega : 0 < m + 1)]
  have : ∀ j ∈ range m, ((m + 1).choose (j + 1) : ℚ) * ((m + 1 - (j + 1)).choose (j + 1) : ℚ) = bt m (j + 1) + qt m j := by
    intro j hj; simp at hj
    unfold bt qt
    rw [show m + 1 - (j + 1) = (m - (j + 1)) + 1 by omega]
    rw [Nat.choose_succ_succ' (m - (j + 1)) j]; push_cast; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  simp [bt]; ring

theorem solution_main : ∀ n : ℕ, 1 ≤ n → T n 1 = A113682 (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- 2 T = Σ (-1)^(m+1-k) C(m+1,k) C(2k,k) - (-1)^(m+1)  (in ℤ)
  have h2 : 2 * T (m + 1) 1 = ∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * ((2 * k).choose k : ℤ)
      - (-1) ^ (m + 1) := by
    unfold T A130595 A092392
    rw [Finset.mul_sum, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
    have : ∀ j ∈ range (m + 1), 2 * ((-1 : ℤ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℤ)
        * (if 1 ≤ j + 1 then ((2 * (j + 1) - 1).choose (j + 1) : ℤ) else 0))
        = (-1 : ℤ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ) := by
      intro j _
      rw [if_pos (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
        Nat.choose_succ_succ' (2 * j + 1) j, Nat.choose_symm_half j]
      push_cast; ring
    rw [Finset.sum_congr rfl this]
    simp
  have hsum : (∑ k ∈ range (m + 1 + 1), (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * ((2 * k).choose k : ℤ) : ℚ)
      = (-1) ^ (m + 1) * sa (m + 1) := by
    unfold sa fa
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    obtain ⟨d, hd⟩ : ∃ d, m + 1 = k + d := ⟨m + 1 - k, by omega⟩
    rw [Nat.centralBinom_eq_two_mul_choose, hd, show k + d - k = d by omega, pow_add]
    have : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(-1 : ℚ) ^ d * ((k + d).choose k : ℚ) * ((2 * k).choose k : ℚ)) * this
  have hA : (A113682 m : ℚ) = PP m := by
    unfold A113682 PP bt
    push_cast
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    rw [show m + 1 - 1 - k = m - k by omega, show m - k + 1 = m + 1 - k by omega,
      Nat.choose_symm (by omega : k ≤ m + 1), show m - (m - k) = k by omega]
  have key : (2 * T (m + 1) 1 : ℚ) = 2 * (A113682 m : ℚ) := by
    have h2' : ((2 * T (m + 1) 1 : ℤ) : ℚ) = _ := congrArg (fun z : ℤ => (z : ℚ)) h2
    push_cast at h2'
    rw [h2', hA]
    have := hsum; push_cast at this; rw [this, sa_tau, tau_PQ]
    have hs := sig_val m; rw [sig_PQ] at hs
    rw [pow_succ]; linarith
  have : (T (m + 1) 1 : ℚ) = (A113682 m : ℚ) := by linarith
  exact_mod_cast this

end A158793C2Aux

-- The square root tool, a binomial series substituted at -2x - 3x^2.
namespace A158793C2Sqrt

open PowerSeries

noncomputable def sqrtOnePlus (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst f

lemma sq_sqrtOnePlus (f : PowerSeries ℚ) (hf : constantCoeff f = 0) :
    sqrtOnePlus f ^ 2 = 1 + f := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hB : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      binomialSeries_nat, pow_one]
  rw [sqrtOnePlus, ← subst_pow hs, hB, subst_add hs, subst_X hs]
  have h1 : (1 : PowerSeries ℚ).subst f = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1]

lemma constantCoeff_sqrtOnePlus (f : PowerSeries ℚ) (hf : constantCoeff f = 0) :
    constantCoeff (sqrtOnePlus f) = 1 := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
      = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  rw [sqrtOnePlus, h, subst_add hs]
  have h1 : (1 : PowerSeries ℚ).subst f = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1, map_add, map_one]
  have h2 := constantCoeff_subst_eq_zero (a := f) hf
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst f) = 0 := h2
  rw [this, add_zero]

end A158793C2Sqrt

namespace A158793C2GF

open PowerSeries Finset A158793C2Aux OMA.S_oeis_a158793_c2

noncomputable def W : PowerSeries ℚ := PowerSeries.mk (fun n => tau n)

lemma tau0 : tau 0 = 1 := by simp [tau, ft]

lemma coeff_X2 (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X ^ 2 * f) = if 2 ≤ n then coeff (n - 2) f else 0 :=
  coeff_X_pow_mul' f 2 n

lemma coeff_X1 (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  rw [← pow_one X]; exact coeff_X_pow_mul' f 1 n

lemma two_eq : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat (C (R := ℚ)) 2).symm
lemma three_eq : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat (C (R := ℚ)) 3).symm

lemma tau1 : tau 1 = 1 := by simp [tau, ft, Finset.sum_range_succ]

lemma DW : disc * d⁄dX ℚ W = (1 + 3 * X) * W := by
  ext n
  have e1 : disc * d⁄dX ℚ W = d⁄dX ℚ W - C (2 : ℚ) * (X * d⁄dX ℚ W)
      - C (3 : ℚ) * (X ^ 2 * d⁄dX ℚ W) := by
    unfold disc; rw [two_eq, three_eq]; ring
  have e2 : (1 + 3 * X) * W = W + C (3 : ℚ) * (X * W) := by rw [three_eq]; ring
  rw [e1, e2]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X1, coeff_X2, coeff_derivative, W, coeff_mk]
  rcases n with _ | _ | p
  · simp
    rw [tau1, tau0]
  · simp
    have h := recT 0
    have h0 := tau0
    simp only [Nat.cast_zero] at h
    norm_num
    linear_combination h
  · have h := recT (p + 1)
    simp only [show 1 ≤ p + 2 from by omega, show 2 ≤ p + 2 from by omega, if_true,
      show p + 2 - 1 = p + 1 from rfl, show p + 2 - 2 = p from rfl]
    push_cast at h ⊢
    linear_combination h

lemma Wsq : W ^ 2 * disc = 1 := by
  apply derivative.ext
  · have d2 : d⁄dX ℚ (2 : PowerSeries ℚ) = 0 := by rw [two_eq]; exact derivative_C
    have d3 : d⁄dX ℚ (3 : PowerSeries ℚ) = 0 := by rw [three_eq]; exact derivative_C
    have hd : d⁄dX ℚ disc = -2 - 6 * X := by
      unfold disc
      simp only [map_sub, derivative_one, Derivation.leibniz, derivative_pow, derivative_X,
        d2, d3, smul_eq_mul]
      norm_num
      ring
    rw [Derivation.leibniz, derivative_pow, hd, derivative_one, smul_eq_mul, smul_eq_mul]
    have := DW
    linear_combination (2 * W) * this
  · simp [W, tau0, disc]

lemma Ws (s : PowerSeries ℚ) (hs : s ^ 2 = disc) (hc : constantCoeff s = 1) : W * s = 1 := by
  have h1 : (W * s - 1) * (W * s + 1) = 0 := by
    have := Wsq
    rw [← hs] at this
    linear_combination this
  rcases mul_eq_zero.mp h1 with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    simp [hc, W, tau0] at this

noncomputable def E : PowerSeries ℚ := PowerSeries.mk (fun m => (-1 : ℚ) ^ m)

noncomputable def B : PowerSeries ℚ := PowerSeries.mk (fun n => (A113682 n : ℚ))

lemma hE : (1 + X) * E = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X1]
  rcases n with _ | m
  · simp [E]
  · simp [E, coeff_one, pow_succ]

lemma barry (m : ℕ) : 2 * (A113682 m : ℚ) = tau (m + 1) + (-1) ^ m := by
  have hA : (A113682 m : ℚ) = PP m := by
    unfold A113682 PP bt
    push_cast
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    simp at hk
    rw [show m + 1 - 1 - k = m - k by omega, show m - k + 1 = m + 1 - k by omega,
      Nat.choose_symm (by omega : k ≤ m + 1), show m - (m - k) = k by omega]
  have hs := sig_val m
  rw [sig_PQ] at hs
  rw [hA, tau_PQ]
  linarith

lemma hB : C (2 : ℚ) * (X * B) = W - 1 + X * E := by
  ext n
  rw [coeff_C_mul, map_add, map_sub, coeff_X1, coeff_X1]
  rcases n with _ | m
  · simp [W, tau0]
  · simp only [show 1 ≤ m + 1 from by omega, if_true, show m + 1 - 1 = m from rfl, B, E, W,
      coeff_mk, coeff_one]
    simp only [show m + 1 ≠ 0 from by omega, if_false, sub_zero]
    exact barry m

lemma key (s : PowerSeries ℚ) (hs : s ^ 2 = disc) (hc : constantCoeff s = 1) :
    B * (s * (1 + X + s)) = 2 := by
  have hW := Ws s hs hc
  have hne : 2 * X * (1 + X) ≠ (0 : PowerSeries ℚ) := by
    rw [two_eq]
    refine mul_ne_zero (mul_ne_zero ?_ X_ne_zero) ?_
    · simp
    · intro h
      have := congrArg constantCoeff h
      simp at this
  apply mul_left_cancel₀ hne
  have hB' : 2 * X * B = W - 1 + X * E := by rw [two_eq]; linear_combination hB
  have hE' := hE
  unfold disc at hs
  linear_combination (1 + X) * s * (1 + X + s) * hB' + (1 + X) * (1 + X + s) * hW
    + X * s * (1 + X + s) * hE' - hs

lemma exp_eq (s : PowerSeries ℚ) (hs : s ^ 2 = disc) (hc : constantCoeff s = 1) :
    expansion s = B := by
  unfold expansion
  symm
  rw [eq_mul_inv_iff_mul_eq (by simp [hc])]
  exact key s hs hc

end A158793C2GF

namespace A158793C2Pascal

open Finset

lemma reindex (n j : ℕ) (g : ℕ → ℤ) :
    ∑ k ∈ range (n + 1), g k * (n.choose k : ℤ) * (k.choose j : ℤ) =
      if j ≤ n then (n.choose j : ℤ) * ∑ i ∈ range (n - j + 1), g (j + i) * ((n - j).choose i : ℤ)
      else 0 := by
  split_ifs with h
  · rw [show n + 1 = j + (n - j + 1) by omega, sum_range_add, mul_sum]
    have h0 : ∑ k ∈ range j, g k * (n.choose k : ℤ) * (k.choose j : ℤ) = 0 := by
      apply sum_eq_zero
      intro k hk
      simp at hk
      rw [Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, zero_add]
    apply sum_congr rfl
    intro i hi
    have := Nat.choose_mul (n := n) (k := j + i) (s := j) (by omega)
    rw [show j + i - j = i by omega] at this
    have hz : ((n.choose (j + i) * (j + i).choose j : ℕ) : ℤ) = ((n.choose j * (n - j).choose i : ℕ) : ℤ) := by
      rw [this]
    push_cast at hz
    linear_combination g (j + i) * hz
  · apply sum_eq_zero
    intro k hk
    simp at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : k < j)]; simp

lemma alt (N : ℕ) : ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) = if N = 0 then 1 else 0 :=
  Int.alternating_sum_range_choose

lemma alt' (N : ℕ) : ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (N - i) * (N.choose i : ℤ) =
    if N = 0 then 1 else 0 := by
  rw [← alt N, ← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  simp at hi
  rw [show N + 1 - 1 - i = N - i by omega, show N - (N - i) = i by omega, Nat.choose_symm (by omega)]

end A158793C2Pascal

open A158793C2GF A158793C2Pascal OMA.S_oeis_a158793_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a158793_c2.main := by
  refine ⟨A158793C2Aux.solution_main, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨A158793C2Sqrt.sqrtOnePlus (-(2 * PowerSeries.X) - 3 * PowerSeries.X ^ 2), ?_, ?_⟩
    · rw [A158793C2Sqrt.sq_sqrtOnePlus _ (by simp)]
      unfold disc; ring
    · exact A158793C2Sqrt.constantCoeff_sqrtOnePlus _ (by simp)
  · intro s hs hc n
    rw [exp_eq s hs hc]
    simp [B]
  · intro s hs hc n hn
    rw [A158793C2Aux.solution_main n hn, exp_eq s hs hc]
    simp [B]
  · intro n j
    have := reindex n j (fun k => (-1 : ℤ) ^ (n - k))
    unfold A130595
    rw [Finset.sum_congr rfl (fun k _ => by ring : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ) =
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k.choose j : ℤ)), this]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Finset.sum_congr rfl (fun i hi => by rw [show n - (j + i) = n - j - i by omega]), alt',
        if_neg (by omega)]; simp
    · omega
    · rfl
  · intro n j
    have := reindex n j (fun k => (-1 : ℤ) ^ (k - j))
    unfold A130595
    rw [Finset.sum_congr rfl (fun k _ => by ring : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℤ) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) =
      (-1 : ℤ) ^ (k - j) * (n.choose k : ℤ) * (k.choose j : ℤ)), this]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Finset.sum_congr rfl (fun i hi => by rw [show j + i - j = i by omega]), alt,
        if_neg (by omega)]; simp
    · omega
    · rfl
