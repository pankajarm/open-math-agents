import OMAStatements.S_oeis_a168314_c2
import Mathlib

/-!
Proof of oeis-a168314-c2. Part (i) is the proof on upstream main by @ishaanko (PR #63749),
copied with renamed namespaces; its text follows. Parts (ii) and (iii) are at the end.

Proof that a(n)/a(n-1) tends to 1 + sqrt 2 for OEIS A168314.

With L the 0-based list of the entry's program and S(n) = L(n/2) + ... + L(n-1),
L(n+1) = L(n) + 2 S(n). Comparing S(n+1) with S(n) gives
  L(n+2) + 2 d(n) = 2 L(n+1) + L(n),   d(n) = L(n/2) if n is odd, else 0.
So q(n) = L(n+1)/L(n) satisfies q(n+1) = 2 + 1/q(n) - e(n) with e(n) = 2 d(n)/L(n+1).
Since L(j+2) >= 3 L(j), e(n) <= 2/3^(n/4) tends to 0. With r = 1 + sqrt 2 = 2 + 1/r and
q(n) >= 1, |q(n+1) - r| <= |q(n) - r|/2 + e(n), and such a sequence tends to 0.
-/

namespace A168314C2

open OMA.S_oeis_a168314_c2 Filter Topology

theorem L_succ (n : ℕ) : L (n + 1) = L n + 2 * ∑ i ∈ Finset.Ico (n / 2) n, L i := by
  rw [L, Finset.sum_attach (Finset.Ico (n / 2) n) L]

theorem L_le_succ (n : ℕ) : L n ≤ L (n + 1) := by
  rw [L_succ]; omega

theorem L_mono : Monotone L := monotone_nat_of_le_succ L_le_succ

theorem L_pos (n : ℕ) : 0 < L n := by
  induction n with
  | zero => rw [L]; omega
  | succ n ih => exact lt_of_lt_of_le ih (L_le_succ n)

theorem L_three (j : ℕ) : 3 * L j ≤ L (j + 2) := by
  rw [L_succ (j + 1)]
  have h1 : L j ≤ ∑ i ∈ Finset.Ico ((j + 1) / 2) (j + 1), L i :=
    Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _)
      (by rw [Finset.mem_Ico]; omega)
  have h2 := L_le_succ j
  omega

theorem L_pow (m k : ℕ) : 3 ^ k * L m ≤ L (m + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := L_three (m + 2 * k)
    rw [show m + 2 * (k + 1) = m + 2 * k + 2 by ring, pow_succ]
    nlinarith

/-- The defect term of the second order recurrence. -/
def d (n : ℕ) : ℕ := if n % 2 = 1 then L (n / 2) else 0

theorem rec2 (n : ℕ) : L (n + 2) + 2 * d n = 2 * L (n + 1) + L n := by
  have e1 : L (n + 2) = L (n + 1) + 2 * ∑ i ∈ Finset.Ico ((n + 1) / 2) (n + 1), L i :=
    L_succ (n + 1)
  have e0 := L_succ n
  unfold d
  split_ifs with h
  · have hq : (n + 1) / 2 = n / 2 + 1 := by omega
    have hs : ∑ i ∈ Finset.Ico (n / 2) n, L i =
        L (n / 2) + ∑ i ∈ Finset.Ico (n / 2 + 1) n, L i :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) L
    have ht : ∑ i ∈ Finset.Ico (n / 2 + 1) (n + 1), L i =
        ∑ i ∈ Finset.Ico (n / 2 + 1) n, L i + L n :=
      Finset.sum_Ico_succ_top (by omega) L
    rw [hq, ht] at e1
    rw [hs] at e0
    omega
  · have hq : (n + 1) / 2 = n / 2 := by omega
    have ht : ∑ i ∈ Finset.Ico (n / 2) (n + 1), L i =
        ∑ i ∈ Finset.Ico (n / 2) n, L i + L n :=
      Finset.sum_Ico_succ_top (by omega) L
    rw [hq, ht] at e1
    omega

theorem d_bound (n : ℕ) : 3 ^ (n / 4) * d n ≤ L (n + 1) := by
  unfold d
  split_ifs
  · calc 3 ^ (n / 4) * L (n / 2) ≤ L (n / 2 + 2 * (n / 4)) := L_pow _ _
      _ ≤ L (n + 1) := L_mono (by omega)
  · simp

/-- If 0 ≤ u, u (n+1) ≤ u n / 2 + e n and e → 0 then u → 0. -/
theorem contract (u e : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hstep : ∀ n, u (n + 1) ≤ u n / 2 + e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := he (ε / 4) (by linarith)
  have key : ∀ k, u (N + k) ≤ u N / 2 ^ k + ε / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have h1 := hstep (N + k)
      have h2 := hN (N + k) (by omega)
      rw [Real.dist_eq, sub_zero] at h2
      have h3 : e (N + k) < ε / 4 := lt_of_le_of_lt (le_abs_self _) h2
      rw [show N + (k + 1) = N + k + 1 by ring, pow_succ]
      have h4 : u N / (2 ^ k * 2) = u N / 2 ^ k / 2 := by rw [div_div]
      rw [h4]
      linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (u N + 1)) by
    have := hu N; positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  have hk := key (K + k)
  rw [← add_assoc] at hk
  have hN0 := hu N
  have hpow : (1 / 2 : ℝ) ^ (K + k) ≤ (1 / 2) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hdiv : u N / 2 ^ (K + k) = u N * (1 / 2) ^ (K + k) := by
    rw [one_div_pow, mul_one_div]
  have hlt : u N * (1 / 2) ^ (K + k) < ε / 2 := by
    have h5 : u N * (1 / 2) ^ (K + k) ≤ (u N + 1) * (1 / 2) ^ K := by
      apply mul_le_mul (by linarith) hpow (by positivity) (by linarith)
    have h6 : (u N + 1) * (1 / 2) ^ K < (u N + 1) * (ε / (2 * (u N + 1))) :=
      mul_lt_mul_of_pos_left hK (by linarith)
    have h7 : (u N + 1) * (ε / (2 * (u N + 1))) = ε / 2 := by
      field_simp
    linarith
  linarith

/-- q n = L (n+1) / L n. -/
noncomputable def q (n : ℕ) : ℝ := (L (n + 1) : ℝ) / L n

/-- The error term 2 d n / L (n+1). -/
noncomputable def err (n : ℕ) : ℝ := 2 * (d n : ℝ) / L (n + 1)

theorem err_nonneg (n : ℕ) : 0 ≤ err n := by
  unfold err; have := L_pos (n + 1); positivity

theorem err_le (n : ℕ) : err n ≤ 2 * (1 / 3 : ℝ) ^ (n / 4) := by
  unfold err
  have hb := d_bound n
  have hL : (0 : ℝ) < L (n + 1) := by exact_mod_cast L_pos (n + 1)
  have hb' : (3 : ℝ) ^ (n / 4) * (d n : ℝ) ≤ L (n + 1) := by exact_mod_cast hb
  have h3 : (0 : ℝ) < 3 ^ (n / 4) := by positivity
  rw [div_le_iff₀ hL, one_div_pow]
  have : (d n : ℝ) ≤ L (n + 1) / 3 ^ (n / 4) := by
    rw [le_div_iff₀ h3]; linarith
  calc 2 * (d n : ℝ) ≤ 2 * (L (n + 1) / 3 ^ (n / 4)) := by linarith
    _ = 2 * (1 / 3 ^ (n / 4)) * L (n + 1) := by ring

theorem err_tendsto : Tendsto err atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => n / 4) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n / 4)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      (show (1 / 3 : ℝ) < 1 by norm_num)).comp h1
    simpa using this.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 err_nonneg err_le

theorem q_ge_one (n : ℕ) : 1 ≤ q n := by
  unfold q
  have hL : (0 : ℝ) < L n := by exact_mod_cast L_pos n
  rw [le_div_iff₀ hL, one_mul]
  exact_mod_cast L_le_succ n

theorem q_rec (n : ℕ) : q (n + 1) = 2 + 1 / q n - err n := by
  unfold q err
  have hL0 : (0 : ℝ) < L n := by exact_mod_cast L_pos n
  have hL1 : (0 : ℝ) < L (n + 1) := by exact_mod_cast L_pos (n + 1)
  have hr : (L (n + 2) : ℝ) + 2 * d n = 2 * L (n + 1) + L n := by exact_mod_cast rec2 n
  rw [one_div_div]
  field_simp
  linarith

noncomputable def r : ℝ := 1 + Real.sqrt 2

theorem r_fix : r = 2 + 1 / r := by
  unfold r
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp
  nlinarith

theorem r_ge_two : 2 ≤ r := by
  unfold r
  have : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

theorem step (n : ℕ) : |q (n + 1) - r| ≤ |q n - r| / 2 + err n := by
  rw [q_rec]
  have hq := q_ge_one n
  have hr := r_ge_two
  have hfix := r_fix
  have he := err_nonneg n
  have hqr : 0 < q n * r := by positivity
  have hdiff : 1 / q n - 1 / r = (r - q n) / (q n * r) := by
    field_simp
  have habs : |(r - q n) / (q n * r)| ≤ |q n - r| / 2 := by
    rw [abs_div, abs_of_pos hqr, abs_sub_comm, div_le_div_iff₀ hqr (by norm_num)]
    have h0 := abs_nonneg (q n - r)
    have h2 : 2 ≤ q n * r := by nlinarith
    exact mul_le_mul_of_nonneg_left h2 h0
  calc |2 + 1 / q n - err n - r| = |(1 / q n - 1 / r) - err n| := by
        congr 1; linarith
    _ ≤ |1 / q n - 1 / r| + |err n| := abs_sub _ _
    _ ≤ |q n - r| / 2 + err n := by
        rw [hdiff, abs_of_nonneg he]; linarith

theorem q_tendsto : Tendsto q atTop (𝓝 r) := by
  have h := contract (fun n => |q n - r|) err (fun n => abs_nonneg _) step err_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using h

end A168314C2

namespace A168314C2

open OMA.S_oeis_a168314_c2 Filter Topology

theorem part_one :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (𝓝 (1 + Real.sqrt 2)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have h := A168314C2.q_tendsto
  refine h.congr (fun n => ?_)
  simp [A168314C2.q, OMA.S_oeis_a168314_c2.a]

/-- Row `m + 1` of A168313 against `a` gives the program's step `L (m + 1)`. -/
theorem row_succ (m : ℕ) :
    L (m + 1) = ∑ k ∈ Finset.range (m + 2), A168313 (m + 1) k * a k := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hdiag : A168313 (m + 1) (m + 1) = 1 := by simp [A168313]
  have hzero : A168313 (m + 1) 0 = 0 := by simp [A168313]
  have hrow : ∀ i ∈ Finset.range m, A168313 (m + 1) (i + 1) * a (i + 1) =
      if i ∈ Finset.Ico (m / 2) m then 2 * L i else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [A168313, a, Nat.add_sub_cancel, Finset.mem_Ico]
    by_cases h : m / 2 ≤ i
    · rw [if_neg (by omega), if_pos (by omega), if_pos ⟨h, hi⟩]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, hdiag, hzero]
  have hfil : (Finset.range m).filter (fun i => i ∈ Finset.Ico (m / 2) m) = Finset.Ico (m / 2) m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfil, ← Finset.mul_sum, L_succ]
  simp [a]
  ring

theorem part_two : IsEigen (fun n => (a n : ℚ)) := by
  refine ⟨by simp [a, L], fun r => ?_⟩
  rcases r with _ | r
  · simp [M]
  · simp only [M]
    have h := row_succ r
    rcases r with _ | m
    · simp [A168313, a, L]
    · have h' : (a (m + 1 + 1) : ℚ) =
          ((∑ k ∈ Finset.range (m + 2), A168313 (m + 1) k * a k : ℕ) : ℚ) := by
        rw [show a (m + 1 + 1) = L (m + 1) by simp [a]]
        exact_mod_cast row_succ m
      rw [h', show m + 1 + 1 + 1 = (m + 2) + 1 by ring, Finset.sum_range_succ _ (m + 2)]
      have hz : A168313 (m + 1) (m + 2) = 0 := by simp [A168313]
      rw [hz]
      push_cast
      simp

theorem part_three : ∀ v : ℕ → ℚ, IsEigen v → ∀ n : ℕ, 1 ≤ n → v n = a n := by
  intro v hv
  have hall : ∀ n, v n = a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | r
      · rw [hv.1]; simp [a, L]
      · have e2 : (a (r + 1) : ℚ) = ∑ k ∈ Finset.range (r + 1 + 1), (M (r + 1) k : ℚ) * a k :=
          part_two.2 (r + 1)
        rw [hv.2 (r + 1), e2, Finset.sum_range_succ (fun k => (M (r + 1) k : ℚ) * v k),
          Finset.sum_range_succ (fun k => (M (r + 1) k : ℚ) * (a k : ℚ))]
        have hd : M (r + 1) (r + 1) = 0 := by simp [M, A168313]
        rw [hd]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ih k (by simp at hk; omega)]
  exact fun n _ => hall n

end A168314C2

theorem OMA.solution : type_of% @OMA.S_oeis_a168314_c2.main :=
  ⟨A168314C2.part_one, A168314C2.part_two, A168314C2.part_three⟩
