import OMAStatements.S_oeis_a110711_c2
import Mathlib

/-! Proof of oeis-a110711-c2. Part (i) is the proof on upstream main by @vavo (PR #204863), copied with
renamed namespaces (its ratio lemmas and the Franel recurrence certificate). Part (ii): the words that
begin and end with green are counted by a recursion on the first letter (`D_succ`), solved in closed
form through the arrays `Nz` and `Fz` (coefficients of (x+y+2xy)^a (1-xy)^(-e)); the two other end
colors are reduced to green by a color swap; the diagonal value is the sum `s`, which satisfies
Mathar's recurrence by a creative-telescoping certificate (`term`, `s_rec`); an induction from n = 1, 2
then gives numArr n = a n. Part (iii) follows from (i) and (ii).
-/

namespace OMA.S_oeis_a110711_c2

/- Ratio lemmas for creative-telescoping term proofs (paste inside the helper namespace; needs `import Mathlib`).
   All in ℚ.  Atoms: x = C(N,k).  Typical use: express every binomial of the sum as (rational function)*x, then field_simp; ring. -/
lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :   -- C(N,k)*(N+1) = C(N+1,k)*(N+1-k)
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_mul_succ_eq N k)

lemma ch_right (N k : ℕ) (hk : k ≤ N) :      -- C(N,k+1)*(k+1) = (N-k)*C(N,k)
    (Nat.choose N (k + 1) : ℚ) * ((k : ℚ) + 1) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, mul_comm] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_succ_right_eq N k)

/-- C(N,k) = C(N+1,k)*(N+1-k)/(N+1), for all k (both sides vanish for k > N+1). -/
lemma ch_down (N k : ℕ) :
    (Nat.choose N k : ℚ) = (Nat.choose (N + 1) k : ℚ) * (((N : ℚ) + 1) - k) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := ch_succ N k h
    linarith

/-- C(N,k+1) = (N-k)*C(N,k)/(k+1), for all k. -/
lemma ch_next (N k : ℕ) :
    (Nat.choose N (k + 1) : ℚ) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge N k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · exact ch_right N k h

/-- support extension: sum over range N of a term that vanishes for k > n equals the sum over range (n+1). -/
lemma sum_ext {f : ℕ → ℚ} (n N : ℕ) (hN : n + 1 ≤ N) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro k _ hk
  exact hf k (by simp at hk; omega)

/- Franel numbers: f(n) = Σ_k C(n,k)^3 satisfies 8(n+1)^2 f(n) + (7n^2+21n+16) f(n+1) - (n+2)^2 f(n+2) = 0.
   Certificate found by zeil.py (F = binomial(n,k)^3, order 2).  Needs ratio_lemmas.lean above it. -/
def PF (m k : ℚ) : ℚ := 4 * k ^ 3 - 18 * k ^ 2 * m - 30 * k ^ 2 + 27 * k * m ^ 2 + 93 * k * m + 78 * k
  - 14 * m ^ 3 - 74 * m ^ 2 - 128 * m - 72
noncomputable def GF (m k : ℕ) : ℚ :=
  -((k : ℚ) ^ 3 * PF m k * (Nat.choose (m + 2) k : ℚ) ^ 3) / (((m : ℚ) + 1) * ((m : ℚ) + 2) ^ 3)

lemma franel_term (m k : ℕ) :
    8 * ((m : ℚ) + 1) ^ 2 * (Nat.choose m k : ℚ) ^ 3
    + (7 * (m : ℚ) ^ 2 + 21 * m + 16) * (Nat.choose (m + 1) k : ℚ) ^ 3
    - ((m : ℚ) + 2) ^ 2 * (Nat.choose (m + 2) k : ℚ) ^ 3 = GF m (k + 1) - GF m k := by
  unfold GF PF
  rw [ch_down m k, ch_down (m + 1) k, ch_next (m + 2) k]
  push_cast
  field_simp (disch := positivity)
  ring

noncomputable def fq (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) ^ 3

lemma franel_rec (m : ℕ) :
    8 * ((m : ℚ) + 1) ^ 2 * fq m + (7 * (m : ℚ) ^ 2 + 21 * m + 16) * fq (m + 1)
      - ((m : ℚ) + 2) ^ 2 * fq (m + 2) = 0 := by
  have h (n : ℕ) (hn : n ≤ m + 2) :
      fq n = ∑ k ∈ Finset.range (m + 3), (Nat.choose n k : ℚ) ^ 3 := by
    symm
    apply sum_ext n (m + 3) (by omega)
    intro k hk
    simp [Nat.choose_eq_zero_of_lt hk]
  rw [h m (by omega), h (m + 1) (by omega), h (m + 2) le_rfl,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun k _ => franel_term m k)]
  rw [Finset.sum_range_sub (fun k => GF m k)]
  have h0 : GF m 0 = 0 := by simp [GF]
  have h1 : GF m (m + 3) = 0 := by
    simp [GF]
  rw [h0, h1]; ring

lemma franel_cast (n : ℕ) : (franel n : ℚ) = fq n := by
  simp [franel, fq, Nat.cast_sum]

lemma rec_q (m : ℕ) :
    -(((m + 3 : ℕ) : ℚ) + 1) * (((m + 3 : ℕ) : ℚ) - 2) * a (m + 3)
      + (7 * ((m + 3 : ℕ) : ℚ) ^ 2 - 13 * ((m + 3 : ℕ) : ℚ) + 4) * a (m + 2)
      + 8 * (((m + 3 : ℕ) : ℚ) - 2) ^ 2 * a (m + 1) = 0 := by
  have r0 := franel_rec m
  have r1 := franel_rec (m + 1)
  push_cast at r1 ⊢
  simp only [a, show m + 3 - 1 = m + 2 from rfl, show m + 2 - 1 = m + 1 from rfl,
    show m + 1 - 1 = m from rfl, franel_cast]
  push_cast
  linear_combination (norm := (field_simp (disch := positivity); ring))
    (((m : ℚ) - 2) / ((m : ℚ) + 2)) * r0 + (((m : ℚ) + 1) / ((m : ℚ) + 3)) * r1

end OMA.S_oeis_a110711_c2

namespace A110711Count

lemma ch_succ (N k : ℕ) (hk : k ≤ N + 1) :
    (Nat.choose N k : ℚ) * ((N : ℚ) + 1) = Nat.choose (N + 1) k * (((N : ℚ) + 1) - k) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_mul_succ_eq N k)

lemma ch_right (N k : ℕ) (hk : k ≤ N) :
    (Nat.choose N (k + 1) : ℚ) * ((k : ℚ) + 1) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, mul_comm] using
    congrArg (fun m : ℕ => (m : ℚ)) (Nat.choose_succ_right_eq N k)

lemma ch_down (N k : ℕ) :
    (Nat.choose N k : ℚ) = (Nat.choose (N + 1) k : ℚ) * (((N : ℚ) + 1) - k) / ((N : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := ch_succ N k h
    linarith

lemma ch_next (N k : ℕ) :
    (Nat.choose N (k + 1) : ℚ) = ((N : ℚ) - k) * (Nat.choose N k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge N k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · exact ch_right N k h

lemma ch_up (N k : ℕ) :
    (Nat.choose (N + 1) (k + 1) : ℚ) = ((N : ℚ) + 1) * (Nat.choose N k : ℚ) / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.add_one_mul_choose_eq N k
  exact_mod_cast this.symm

lemma ch_cen (j : ℕ) :
    (Nat.choose (2 * (j + 1)) (j + 1) : ℚ) = 2 * (2 * (j : ℚ) + 1) * (Nat.choose (2 * j) j : ℚ) / ((j : ℚ) + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.succ_mul_centralBinom_succ j
  simp only [Nat.centralBinom] at this
  rw [show 2 * (j + 1) = 2 * j + 2 by ring]
  have h2 : (((j + 1) * (2 * j + 2).choose (j + 1) : ℕ) : ℚ) = ((2 * (2 * j + 1) * (2 * j).choose j : ℕ) : ℚ) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring]; exact_mod_cast this
  push_cast at h2; linarith

lemma sum_ext {f : ℕ → ℚ} (n N : ℕ) (hN : n + 1 ≤ N) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro k _ hk
  exact hf k (by simp at hk; omega)

/-- the summand: C(m,2j) C(2j,j) C(m+j,j+1) 2^(m-2j) -/
noncomputable def T (m j : ℕ) : ℚ :=
  (Nat.choose m (2 * j) : ℚ) * (Nat.choose (2 * j) j : ℚ) * (Nat.choose (m + j) (j + 1) : ℚ) *
    (2 : ℚ) ^ ((m : ℤ) - 2 * j)

noncomputable def G (m j : ℕ) : ℚ :=
  6 * (j : ℚ) ^ 2 * ((j : ℚ) + 1) * ((m : ℚ) + 1) * (3 * (m : ℚ) + 4) /
    (((m : ℚ) + 2) * ((m : ℚ) + j + 1) * ((m : ℚ) + j + 2)) * T (m + 2) j

lemma term (m j : ℕ) :
    8 * ((m : ℚ) + 1) ^ 2 * T m j + (7 * ((m : ℚ) + 3) ^ 2 - 13 * ((m : ℚ) + 3) + 4) * T (m + 1) j
      - ((m : ℚ) + 4) * ((m : ℚ) + 1) * T (m + 2) j = G m (j + 1) - G m j := by
  unfold G T
  have e1 : (2 : ℚ) ^ ((m : ℤ) - 2 * j) = (2 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 2 * j) / 4 := by
    rw [eq_div_iff (by norm_num), show (4 : ℚ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have e2 : (2 : ℚ) ^ (((m + 1 : ℕ) : ℤ) - 2 * j) = (2 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 2 * j) / 2 := by
    rw [eq_div_iff (by norm_num), show (2 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 2 * j) = 2 ^ (((m + 1 : ℕ) : ℤ) - 2 * j) * 2 ^ (1 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring]
    simp
  have e3 : (2 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) = (2 : ℚ) ^ (((m + 2 : ℕ) : ℤ) - 2 * j) / 4 := by
    rw [eq_div_iff (by norm_num), show (4 : ℚ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have c1 : (Nat.choose m (2 * j) : ℚ) = (Nat.choose (m + 2) (2 * j) : ℚ) * ((m : ℚ) + 2 - 2 * j) * ((m : ℚ) + 1 - 2 * j) / (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
    rw [ch_down m (2 * j), ch_down (m + 1) (2 * j)]; push_cast
    field_simp; ring
  have c2 : (Nat.choose (m + 1) (2 * j) : ℚ) = (Nat.choose (m + 2) (2 * j) : ℚ) * ((m : ℚ) + 2 - 2 * j) / ((m : ℚ) + 2) := by
    rw [ch_down (m + 1) (2 * j)]; push_cast; ring_nf
  have c3 : (Nat.choose (m + 2) (2 * (j + 1)) : ℚ) = (Nat.choose (m + 2) (2 * j) : ℚ) * ((m : ℚ) + 2 - 2 * j) * ((m : ℚ) + 1 - 2 * j) / ((2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 2)) := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, ch_next (m + 2) (2 * j + 1), ch_next (m + 2) (2 * j)]; push_cast
    field_simp; ring
  have c4 : (Nat.choose (m + j) (j + 1) : ℚ) = (Nat.choose (m + 2 + j) (j + 1) : ℚ) * ((m : ℚ) + 1) * (m : ℚ) / (((m : ℚ) + j + 2) * ((m : ℚ) + j + 1)) := by
    rw [ch_down (m + j) (j + 1), show m + j + 1 = (m + 1 + j) by ring, ch_down (m + 1 + j) (j + 1),
      show m + 1 + j + 1 = m + 2 + j by ring]; push_cast
    field_simp; ring
  have c5 : (Nat.choose (m + 1 + j) (j + 1) : ℚ) = (Nat.choose (m + 2 + j) (j + 1) : ℚ) * ((m : ℚ) + 1) / ((m : ℚ) + j + 2) := by
    rw [ch_down (m + 1 + j) (j + 1), show m + 1 + j + 1 = m + 2 + j by ring]; push_cast
    field_simp; ring
  have c6 : (Nat.choose (m + 2 + (j + 1)) (j + 1 + 1) : ℚ) = ((m : ℚ) + j + 3) * (Nat.choose (m + 2 + j) (j + 1) : ℚ) / ((j : ℚ) + 2) := by
    rw [show m + 2 + (j + 1) = (m + 2 + j) + 1 by ring, ch_up (m + 2 + j) (j + 1)]; push_cast; ring_nf
  rw [e1, e2, e3, c1, c2, c3, c4, c5, c6, ch_cen j]
  push_cast
  field_simp
  ring


lemma T_zero (m j : ℕ) (h : m < j) : T m j = 0 := by
  unfold T; rw [Nat.choose_eq_zero_of_lt (by omega : m < 2 * j)]; simp

noncomputable def s (m : ℕ) : ℚ := ∑ j ∈ Finset.range (m + 1), T m j

lemma s_rec (m : ℕ) :
    8 * ((m : ℚ) + 1) ^ 2 * s m + (7 * ((m : ℚ) + 3) ^ 2 - 13 * ((m : ℚ) + 3) + 4) * s (m + 1)
      - ((m : ℚ) + 4) * ((m : ℚ) + 1) * s (m + 2) = 0 := by
  have h (n : ℕ) (hn : n ≤ m + 2) : s n = ∑ j ∈ Finset.range (m + 3), T n j := by
    unfold s; symm; apply sum_ext n (m + 3) (by omega); intro k hk; exact T_zero n k hk
  rw [h m (by omega), h (m + 1) (by omega), h (m + 2) le_rfl,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun k _ => term m k), Finset.sum_range_sub (fun k => G m k)]
  have h0 : G m 0 = 0 := by simp [G]
  have h1 : G m (m + 3) = 0 := by unfold G; rw [T_zero (m + 2) (m + 3) (by omega)]; simp
  rw [h0, h1]; ring


def Bz (n k : ℤ) : ℚ := if n < 0 ∨ k < 0 then 0 else (n.toNat.choose k.toNat : ℚ)

lemma Bz_pascal (n k : ℤ) (hn : 0 ≤ n) : Bz (n + 1) k = Bz n k + Bz n (k - 1) := by
  unfold Bz
  rcases lt_trichotomy k 0 with hk | hk | hk
  · simp [hk, show k - 1 < 0 by omega]
  · subst hk; simp [show ¬ n + 1 < 0 by omega, show ¬ n < 0 by omega]
  · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = (k' : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = (n' : ℤ) := ⟨n.toNat, by omega⟩
    have e1 : ((n' : ℤ) + 1).toNat = n' + 1 := by omega
    have e2 : ((k' : ℤ) + 1).toNat = k' + 1 := by omega
    simp only [show ¬ ((n' : ℤ) + 1 < 0 ∨ (k' : ℤ) + 1 < 0) by omega, show ¬ ((n' : ℤ) < 0 ∨ (k' : ℤ) + 1 < 0) by omega,
      if_false, e1, e2, add_sub_cancel_right, Int.toNat_natCast, show ¬ ((n' : ℤ) < 0 ∨ (k' : ℤ) < 0) by omega]
    rw [Nat.choose_succ_succ']; push_cast; ring

lemma Bz_negk (n k : ℤ) (hk : k < 0) : Bz n k = 0 := by simp [Bz, hk]
lemma Bz_negn (n k : ℤ) (hn : n < 0) : Bz n k = 0 := by simp [Bz, hn]
lemma Bz_big (n k : ℤ) (hk : n < k) : Bz n k = 0 := by
  unfold Bz; split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

noncomputable def Nz (a : ℕ) (x y : ℤ) : ℚ := Bz a y * Bz y (x + y - a) * (2 : ℚ) ^ (x + y - a)

lemma Nz_rec (a : ℕ) (x y : ℤ) :
    Nz (a + 1) x y = Nz a (x - 1) y + Nz a x (y - 1) + 2 * Nz a (x - 1) (y - 1) := by
  unfold Nz
  push_cast
  have ex1 : x - 1 + y - a = x + y - (a + 1) := by ring
  have ex2 : x + (y - 1) - a = x + y - (a + 1) := by ring
  have ex3 : x - 1 + (y - 1) - a = x + y - (a + 1) - 1 := by ring
  rw [ex1, ex2, ex3]
  set c := x + y - ((a : ℤ) + 1)
  have hz : (2 : ℚ) ^ c = 2 * (2 : ℚ) ^ (c - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]; ring
  rcases lt_trichotomy y 0 with hy | hy | hy
  · simp [Bz_negk _ _ hy, Bz_negk _ _ (show y - 1 < 0 by omega)]
  · subst hy
    simp
    rw [Bz_negk _ (-1) (by norm_num)]
    have h1 : Bz ((a : ℤ) + 1) 0 = 1 := by simp [Bz]; omega
    have h2 : Bz (a : ℤ) 0 = 1 := by simp [Bz]
    rw [h1, h2]; ring
  · have p1 := Bz_pascal (a : ℤ) y (by omega)
    have p2 := Bz_pascal (y - 1) c (by omega)
    rw [show y - 1 + 1 = y by ring] at p2
    rw [p1, p2, hz]; ring

lemma Nz_negx (a : ℕ) (x y : ℤ) (hx : x < 0) : Nz a x y = 0 := by
  unfold Nz
  rcases lt_or_ge (a : ℤ) y with h | h
  · rw [Bz_big _ _ h]; simp
  · rw [Bz_negk y (x + y - a) (by omega)]; simp

lemma Nz_negy (a : ℕ) (x y : ℤ) (hy : y < 0) : Nz a x y = 0 := by
  unfold Nz; rw [Bz_negk _ _ hy]; simp

noncomputable def Fz (a e : ℕ) (x y : ℤ) : ℚ :=
  ∑ t ∈ Finset.range (x.toNat + 1), Nz a (x - t) (y - t) * (Nat.multichoose e t : ℚ)

lemma Fz_ext (a e : ℕ) (x y : ℤ) (K : ℕ) (hK : x.toNat + 1 ≤ K) :
    Fz a e x y = ∑ t ∈ Finset.range K, Nz a (x - t) (y - t) * (Nat.multichoose e t : ℚ) := by
  unfold Fz; symm; apply sum_ext _ K hK
  intro t ht; rw [Nz_negx _ _ _ (by omega)]; simp

lemma Fz_negx (a e : ℕ) (x y : ℤ) (hx : x < 0) : Fz a e x y = 0 := by
  unfold Fz; apply Finset.sum_eq_zero; intro t _; rw [Nz_negx _ _ _ (by omega)]; simp

lemma Fz_negy (a e : ℕ) (x y : ℤ) (hy : y < 0) : Fz a e x y = 0 := by
  unfold Fz; apply Finset.sum_eq_zero; intro t _; rw [Nz_negy _ _ _ (by omega)]; simp

lemma Fz_a (a e : ℕ) (x y : ℤ) :
    Fz (a + 1) e x y = Fz a e (x - 1) y + Fz a e x (y - 1) + 2 * Fz a e (x - 1) (y - 1) := by
  rw [Fz_ext (a + 1) e x y (x.toNat + 1) le_rfl, Fz_ext a e (x - 1) y (x.toNat + 1) (by omega),
    Fz_ext a e x (y - 1) (x.toNat + 1) le_rfl, Fz_ext a e (x - 1) (y - 1) (x.toNat + 1) (by omega),
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  rw [Nz_rec]
  rw [show x - 1 - t = x - t - 1 by ring, show y - 1 - t = y - t - 1 by ring]; ring

lemma Fz_e (a e : ℕ) (x y : ℤ) :
    Fz a (e + 1) x y = Fz a e x y + Fz a (e + 1) (x - 1) (y - 1) := by
  rw [Fz_ext a (e + 1) x y (x.toNat + 1 + 1) (by omega), Fz_ext a e x y (x.toNat + 1 + 1) (by omega),
    Fz_ext a (e + 1) (x - 1) (y - 1) (x.toNat + 1) (by omega),
    Finset.sum_range_succ' _ (x.toNat + 1), Finset.sum_range_succ' _ (x.toNat + 1)]
  simp only [Nat.multichoose_zero_right, Nat.multichoose_succ_succ]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, show ∀ t : ℕ, x - 1 - (t : ℤ) = x - ((t : ℤ) + 1) from fun t => by ring,
    show ∀ t : ℕ, y - 1 - (t : ℤ) = y - ((t : ℤ) + 1) from fun t => by ring]
  ring


lemma Fz_00 (x y : ℤ) : Fz 0 0 x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Fz_negx _ _ _ _ hx, if_neg (by omega)]
  rw [Fz, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun t _ => by simp)]
  simp only [Nat.multichoose_zero_right, Nat.cast_one, mul_one, zero_add, Nat.cast_zero, sub_zero]
  by_cases hy : y = 0
  swap
  · rw [show (if x = 0 ∧ y = 0 then (1 : ℚ) else 0) = 0 from if_neg (by tauto)]
    unfold Nz Bz
    by_cases hy' : y < 0
    · simp [hy']
    · simp [Nat.choose_eq_zero_of_lt (show 0 < y.toNat by omega)]
  unfold Nz Bz
  push_cast
  · subst hy
    by_cases hx0 : x = 0
    · subst hx0; simp
    · simp [hx0, show ¬ x < 0 by omega]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma Fz_diag (m : ℕ) : Fz m m ((m : ℤ) + 1) ((m : ℤ) + 1) = s m := by
  rw [Fz, show ((m : ℤ) + 1).toNat = m + 1 by omega, Finset.sum_range_succ', s]
  have h0 : Nz m ((m : ℤ) + 1 - ((0 : ℕ) : ℤ)) ((m : ℤ) + 1 - ((0 : ℕ) : ℤ)) = 0 := by
    unfold Nz; rw [Bz_big _ _ (by push_cast; omega)]; simp
  rw [h0, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  unfold Nz T
  push_cast
  have ex : (m : ℤ) + 1 - ((j : ℤ) + 1) = ((m - j : ℕ) : ℤ) := by push_cast [show j ≤ m by omega]; ring
  rw [ex]
  have ez : (((m - j : ℕ) : ℤ) + ((m - j : ℕ) : ℤ) - m) = (m : ℤ) - 2 * j := by push_cast [show j ≤ m by omega]; ring
  rw [ez, Nat.multichoose_eq, show m + (j + 1) - 1 = m + j by omega]
  have b1 : Bz (m : ℤ) ((m - j : ℕ) : ℤ) = (m.choose j : ℚ) := by
    simp only [Bz, Int.toNat_natCast]; rw [if_neg (by omega), Nat.choose_symm (by omega)]
  rw [b1]
  by_cases h2 : 2 * j ≤ m
  · have b2 : Bz ((m - j : ℕ) : ℤ) ((m : ℤ) - 2 * j) = ((m - j).choose j : ℚ) := by
      simp only [Bz, Int.toNat_natCast]; rw [if_neg (by omega), show ((m : ℤ) - 2 * j).toNat = (m - j) - j by omega,
        Nat.choose_symm (by omega)]
    rw [b2]
    have hc := Nat.choose_mul (n := m) (k := 2 * j) (s := j) (by omega)
    rw [show 2 * j - j = j by omega] at hc
    have hc' : ((m.choose (2 * j) : ℕ) : ℚ) * ((2 * j).choose j : ℕ) = ((m.choose j : ℕ) : ℚ) * ((m - j).choose j : ℕ) := by
      exact_mod_cast hc
    rw [← hc']; ring
  · rw [Bz_negk _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega : m < 2 * j)]; simp


open Classical in
noncomputable def cnt {L : ℕ} (w : Fin L → Fin 3) (c : Fin 3) : ℕ := (Finset.univ.filter (fun i => w i = c)).card

def Good (L : ℕ) (k : Fin 3 → ℕ) (h : Fin 3) (w : Fin L → Fin 3) : Prop :=
  (∀ c, cnt w c = k c) ∧ (∀ i : Fin L, ∀ hi : i.val + 1 < L, w i ≠ w ⟨i.val + 1, hi⟩) ∧
  (∀ i : Fin L, i.val = 0 → w i = h) ∧ (∀ j : Fin L, j.val + 1 = L → w j = 2)

open Classical in
noncomputable def D (L : ℕ) (k : Fin 3 → ℕ) (h : Fin 3) : ℕ := (Finset.univ.filter (Good L k h)).card

lemma cnt_cons {L : ℕ} (c : Fin 3) (v : Fin (L + 1) → Fin 3) (d : Fin 3) :
    cnt (Fin.cons c v : Fin (L + 2) → Fin 3) d = cnt v d + if c = d then 1 else 0 := by
  classical
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma good_cons {L : ℕ} (k : Fin 3 → ℕ) (h c : Fin 3) (v : Fin (L + 1) → Fin 3) :
    Good (L + 2) k h (Fin.cons c v) ↔
      c = h ∧ 1 ≤ k c ∧ c ≠ v 0 ∧ Good (L + 1) (Function.update k c (k c - 1)) (v 0) v := by
  constructor
  · rintro ⟨hc, hch, hf, hl⟩
    have e1 : c = h := by simpa using hf 0 rfl
    have hk : 1 ≤ k c := by have := hc c; rw [cnt_cons] at this; simp at this; omega
    refine ⟨e1, hk, ?_, ?_, ?_, ?_, ?_⟩
    · have := hch 0 (by simp)
      simpa using this
    · intro d
      have := hc d; rw [cnt_cons] at this
      rw [Function.update_apply]; split_ifs with hd
      · subst hd; simp at this; omega
      · rw [if_neg (Ne.symm hd)] at this; omega
    · intro i hi
      have := hch i.succ (by simp; omega)
      have ee : (⟨i.succ.val + 1, by simp; omega⟩ : Fin (L + 2)) = Fin.succ ⟨i.val + 1, hi⟩ := Fin.ext (by simp)
      rw [ee, Fin.cons_succ, Fin.cons_succ] at this
      exact this
    · intro i hi; rw [show i = 0 from Fin.ext hi]
    · intro j hj
      have := hl j.succ (by simp; omega)
      rwa [Fin.cons_succ] at this
  · rintro ⟨e1, hk, hne, hc, hch, -, hl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d
      rw [cnt_cons, hc d, Function.update_apply]
      by_cases hd : d = c
      · subst hd; simp; omega
      · simp [hd, Ne.symm hd]
    · intro i hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have ee : (⟨(0 : Fin (L + 2)).val + 1, hi⟩ : Fin (L + 2)) = Fin.succ 0 := Fin.ext (by simp)
        rw [ee, Fin.cons_succ, Fin.cons_zero]; exact hne
      · have ee : (⟨i'.succ.val + 1, hi⟩ : Fin (L + 2)) = Fin.succ ⟨i'.val + 1, by simp at hi; omega⟩ :=
          Fin.ext (by simp)
        rw [ee, Fin.cons_succ, Fin.cons_succ]; exact hch i' _
    · intro i hi; rw [show i = 0 from Fin.ext hi, Fin.cons_zero]; exact e1
    · intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp at hj
      · rw [Fin.cons_succ]; exact hl j' (by simp at hj; omega)


lemma D_succ (L : ℕ) (k : Fin 3 → ℕ) (h : Fin 3) :
    D (L + 2) k h = if k h = 0 then 0 else
      ∑ h' : Fin 3, if h ≠ h' then D (L + 1) (Function.update k h (k h - 1)) h' else 0 := by
  classical
  unfold D
  have gw : ∀ w : Fin (L + 2) → Fin 3, Good (L + 2) k h w ↔
      w 0 = h ∧ 1 ≤ k (w 0) ∧ w 0 ≠ Fin.tail w 0 ∧
        Good (L + 1) (Function.update k (w 0) (k (w 0) - 1)) (Fin.tail w 0) (Fin.tail w) := by
    intro w
    conv_lhs => rw [← Fin.cons_self_tail w]
    exact good_cons k h (w 0) (Fin.tail w)
  split_ifs with hk
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    obtain ⟨e, h1, -⟩ := (gw w).1 hw
    rw [e] at h1; omega
  set k' := Function.update k h (k h - 1)
  have step : (Finset.univ.filter (Good (L + 2) k h)).card =
      (Finset.univ.filter (fun v : Fin (L + 1) → Fin 3 => h ≠ v 0 ∧ Good (L + 1) k' (v 0) v)).card := by
    apply Finset.card_nbij' (fun w => Fin.tail w) (fun v => Fin.cons h v)
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      obtain ⟨e, -, hne, hg⟩ := (gw w).1 hw
      rw [e] at hne hg
      exact ⟨hne, hg⟩
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact (good_cons k h h v).2 ⟨rfl, by omega, hv.1, hv.2⟩
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      obtain ⟨e, -⟩ := (gw w).1 hw
      simp only
      rw [← e, Fin.cons_self_tail]
    · intro v _
      simp
  rw [step, Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (L + 1) → Fin 3 => v 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro h' _
  split_ifs with hh
  · congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hg⟩, rfl⟩; exact hg
    · intro hg
      have e : v 0 = h' := hg.2.2.1 0 rfl
      subst e; exact ⟨⟨hh, hg⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rintro rfl; exact hv.1 (by simpa using hh)

lemma cnt_one (c d : Fin 3) : cnt (fun _ : Fin 1 => c) d = if c = d then 1 else 0 := by
  classical
  unfold cnt; rw [Finset.card_filter]; simp

lemma D_one (k : Fin 3 → ℕ) (h : Fin 3) :
    D 1 k h = if (2 = h ∧ ∀ d : Fin 3, (if (2 : Fin 3) = d then 1 else 0) = k d) then 1 else 0 := by
  classical
  unfold D
  rw [Finset.card_filter]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ (fun c => if Good 1 k h (fun _ => c) then 1 else 0)
    (by intro w; simp only [Equiv.funUnique_apply]; congr 2; funext i; rw [Subsingleton.elim i default])]
  rw [Fin.sum_univ_three]
  have g : ∀ c : Fin 3, Good 1 k h (fun _ => c) ↔ (c = h ∧ c = 2 ∧ ∀ d, (if c = d then 1 else 0) = k d) := by
    intro c
    simp only [Good, cnt_one]
    constructor
    · rintro ⟨h1, -, h3, h4⟩; exact ⟨h3 0 rfl, h4 0 rfl, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h3, fun i hi => by omega, fun _ _ => h1, fun _ _ => h2⟩
  simp only [g]
  simp


noncomputable def cl (b r g : ℕ) (h : Fin 3) : ℚ :=
  if g = 0 then 0 else
  if h = 2 then Fz (g - 1) (g - 1) b r
  else if h = 0 then Fz (g - 1) g ((b : ℤ) - 1) r + Fz (g - 1) g ((b : ℤ) - 1) ((r : ℤ) - 1)
  else Fz (g - 1) g b ((r : ℤ) - 1) + Fz (g - 1) g ((b : ℤ) - 1) ((r : ℤ) - 1)

lemma step2 (b r g : ℕ) (hg : 1 ≤ g) (hbr : g = 1 → 1 ≤ b + r) : cl b r g 2 = cl b r (g - 1) 0 + cl b r (g - 1) 1 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rcases g' with _ | g'
  · simp only [cl, Nat.add_one_sub_one, if_true, one_ne_zero, if_false]
    have := hbr rfl
    rw [Fz_00]; simp; omega
  · simp only [cl, show g' + 1 + 1 ≠ 0 by omega, show g' + 1 ≠ 0 by omega, if_false, Nat.add_one_sub_one,
      if_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide]
    rw [Fz_a]; ring

lemma step0 (b r g : ℕ) (hb : 1 ≤ b) : cl b r g 0 = cl (b - 1) r g 1 + cl (b - 1) r g 2 := by
  rcases g with _ | g'
  · simp [cl]
  · simp only [cl, show g' + 1 ≠ 0 by omega, if_false, Nat.add_one_sub_one,
      if_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide]
    rw [Nat.cast_sub hb, Fz_e g' g' ((b : ℤ) - 1) r]; push_cast; ring

lemma step1 (b r g : ℕ) (hr : 1 ≤ r) : cl b r g 1 = cl b (r - 1) g 0 + cl b (r - 1) g 2 := by
  rcases g with _ | g'
  · simp [cl]
  · simp only [cl, show g' + 1 ≠ 0 by omega, if_false, Nat.add_one_sub_one,
      if_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide]
    rw [Nat.cast_sub hr, Fz_e g' g' b ((r : ℤ) - 1)]; push_cast; ring

lemma zero0 (r g : ℕ) : cl 0 r g 0 = 0 := by
  simp only [cl, show (0 : Fin 3) ≠ 2 by decide, if_false, if_true]
  split_ifs
  · rfl
  · rw [Fz_negx _ _ _ _ (by simp), Fz_negx _ _ _ _ (by simp)]; simp

lemma zero1 (b g : ℕ) : cl b 0 g 1 = 0 := by
  simp only [cl, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, if_false]
  split_ifs
  · rfl
  · rw [Fz_negy _ _ _ _ (by simp), Fz_negy _ _ _ _ (by simp)]; simp

lemma D_cl : ∀ (L : ℕ) (k : Fin 3 → ℕ) (h : Fin 3), k 0 + k 1 + k 2 = L + 1 →
    (D (L + 1) k h : ℚ) = cl (k 0) (k 1) (k 2) h := by
  intro L
  induction L with
  | zero =>
    intro k h hk
    rw [D_one]
    have e : (∀ d : Fin 3, (if (2 : Fin 3) = d then 1 else 0) = k d) ↔ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1) := by
      constructor
      · intro H; exact ⟨(H 0).symm, (H 1).symm, (H 2).symm⟩
      · rintro ⟨h0, h1, h2⟩ d; fin_cases d <;> simp [h0, h1, h2]
    simp only [e]
    by_cases h2 : k 2 = 1
    · have h0 : k 0 = 0 := by omega
      have h1 : k 1 = 0 := by omega
      rw [h0, h1, h2]
      fin_cases h <;> simp [cl, Fz_00, Fz_negx, Fz_negy]
    · rw [if_neg (by tauto)]
      have : k 2 = 0 := by omega
      simp [cl, this]
  | succ L ih =>
    intro k h hk
    rw [D_succ]
    split_ifs with hkh
    · fin_cases h
      · simp at hkh; simp [hkh, zero0]
      · simp at hkh; simp [hkh, zero1]
      · simp at hkh; simp [hkh, cl]
    · push_cast
      have ih' := fun h' => ih (Function.update k h (k h - 1)) h' (by
        fin_cases h
        all_goals (simp only [Function.update_apply]; simp at hkh ⊢; omega))
      try simp only [apply_ite (fun x : ℕ => (x : ℚ)), Nat.cast_zero]
      simp only [ih']
      rw [Fin.sum_univ_three]
      fin_cases h
      · simp at hkh ⊢
        rw [step0 _ _ _ (by omega)]
      · simp at hkh ⊢
        rw [step1 _ _ _ (by omega)]
      · simp at hkh ⊢
        rw [step2 _ _ _ (by omega) (by omega)]

end A110711Count


namespace A110711Final

open OMA.S_oeis_a110711_c2 A110711Count

lemma isArr_perm (n : ℕ) (σ : Equiv.Perm (Fin 3)) (w : Fin (3 * n) → Fin 3) (hw : IsArrangement n w) :
    IsArrangement n (σ ∘ w) := by
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨fun c => ?_, fun i j hij => ?_, fun i j hi hj => ?_⟩
  · have e : (Finset.univ.filter (fun i => (σ ∘ w) i = c)) = Finset.univ.filter (fun i => w i = σ.symm c) := by
      ext i; simp [Equiv.apply_eq_iff_eq_symm_apply]
    rw [e]; exact h1 _
  · simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]; exact h2 i j hij
  · simp only [Function.comp_apply]; rw [h3 i j hi hj]

lemma count_eq (m : ℕ) : (numArr (m + 1) : ℚ) = 3 * s m := by
  classical
  have hpos : 0 < 3 * (m + 1) := by omega
  set z : Fin (3 * (m + 1)) := ⟨0, hpos⟩
  have e0 : numArr (m + 1) = (Finset.univ.filter (IsArrangement (m + 1))).card := by
    unfold numArr
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  rw [e0, Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (3 * (m + 1)) → Fin 3 => w z) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have sw : ∀ l : Fin 3, ((Finset.univ.filter (IsArrangement (m + 1))).filter (fun w => w z = l)).card =
      ((Finset.univ.filter (IsArrangement (m + 1))).filter (fun w => w z = 2)).card := by
    intro l
    apply Finset.card_nbij' (fun w => Equiv.swap l 2 ∘ w) (fun w => Equiv.swap l 2 ∘ w)
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨isArr_perm _ _ _ hw.1, by simp [hw.2]⟩
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨isArr_perm _ _ _ hw.1, by simp [hw.2]⟩
    · intro w _; funext i; simp
    · intro w _; funext i; simp
  simp only [sw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have eD : ((Finset.univ.filter (IsArrangement (m + 1))).filter (fun w => w z = 2)).card =
      D (3 * (m + 1)) (fun _ => m + 1) 2 := by
    unfold D
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good, IsArrangement, cnt]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨fun c => by convert h1 c, fun i hi => h2 i _ rfl, fun i hi => ?_, fun j hj => ?_⟩
      · rw [show i = z from Fin.ext hi]; exact h4
      · rw [← h3 z j rfl hj]; exact h4
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨fun c => by convert h1 c, fun i j hij => ?_, fun i j hi hj => ?_⟩, h3 z rfl⟩
      · have := h2 i (by omega); rwa [show (⟨i.val + 1, by omega⟩ : Fin (3 * (m + 1))) = j from Fin.ext hij] at this
      · rw [h3 i hi, h4 j hj]
  rw [eD, show 3 * (m + 1) = (3 * m + 2) + 1 by ring]
  push_cast
  rw [D_cl (3 * m + 2) (fun _ => m + 1) 2 (by ring)]
  simp only [cl, show m + 1 ≠ 0 by omega, if_false, if_true, Nat.add_one_sub_one]
  push_cast
  rw [Fz_diag]

lemma a_eq : ∀ n : ℕ, 1 ≤ n → a n = 3 * s (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · simp [a, franel, s, T, Finset.sum_range_succ]; norm_num
    · simp [a, franel, s, T, Finset.sum_range_succ]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have R := rec_q m
      have S := s_rec m
      have I2 := ih (m + 2) (by omega) (by omega)
      have I1 := ih (m + 1) (by omega) (by omega)
      simp only [show m + 3 - 1 = m + 2 from rfl, show m + 2 - 1 = m + 1 from rfl,
        show m + 1 - 1 = m from rfl] at I2 I1 ⊢
      push_cast at R
      have hne : ((m : ℚ) + 4) * ((m : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linear_combination (-1 : ℚ) * R + 3 * S + (7 * ((m : ℚ) + 3) ^ 2 - 13 * ((m : ℚ) + 3) + 4) * I2
        + 8 * ((m : ℚ) + 1) ^ 2 * I1

lemma num_eq (n : ℕ) (hn : 1 ≤ n) : (numArr n : ℚ) = a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [count_eq, a_eq (m + 1) hn]; rfl

end A110711Final

theorem OMA.solution : type_of% @OMA.S_oeis_a110711_c2.main := by
  have hi : ∀ n : ℕ, 3 ≤ n →
      -((n : ℚ) + 1) * ((n : ℚ) - 2) * OMA.S_oeis_a110711_c2.a n +
        (7 * (n : ℚ) ^ 2 - 13 * (n : ℚ) + 4) * OMA.S_oeis_a110711_c2.a (n - 1) +
        8 * ((n : ℚ) - 2) ^ 2 * OMA.S_oeis_a110711_c2.a (n - 2) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := OMA.S_oeis_a110711_c2.rec_q m
    rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl]
    exact h
  refine ⟨hi, A110711Final.num_eq, fun n hn => ?_⟩
  rw [A110711Final.num_eq n (by omega), A110711Final.num_eq (n - 1) (by omega),
    A110711Final.num_eq (n - 2) (by omega)]
  exact hi n hn
