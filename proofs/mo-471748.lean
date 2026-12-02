import OMAStatements.S_mo_471748
import Mathlib

theorem OMA.rootBound471748 (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℤ) (H : ℝ)
    (hc : ∀ k, k ≤ n → |(c k : ℝ)| ≤ H) (hcn : 1 ≤ c n) (z : ℂ)
    (hz : ∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k = 0) :
    ‖z‖ ≤ Real.sqrt ((n : ℝ) + 1) * H := by
  have hH1 : 1 ≤ H := by
    have := hc n le_rfl
    have h1 : (1:ℝ) ≤ (c n : ℝ) := by exact_mod_cast hcn
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.one_le_sqrt]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  set r := ‖z‖ with hr
  by_cases hr1 : r ≤ 1
  · nlinarith
  push Not at hr1
  have hr0 : 0 ≤ r := norm_nonneg z
  -- key inequality
  have key : r ^ n ≤ H * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.sum_range_succ] at hz
    have e : (c n : ℂ) * z ^ n = -∑ k ∈ Finset.range n, (c k : ℂ) * z ^ k := by
      linear_combination hz
    have h1 : r ^ n ≤ ‖(c n : ℂ) * z ^ n‖ := by
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h1 : (1:ℝ) ≤ (c n : ℝ) := by exact_mod_cast hcn
      rw [abs_of_pos (by linarith)]
      have : 0 ≤ r ^ n := pow_nonneg hr0 n
      nlinarith
    rw [e, norm_neg] at h1
    refine h1.trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    have := hc k (Finset.mem_range.mp hk).le
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 k)
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · simp at key
      have : (1:ℝ) ≤ Real.sqrt ((1:ℕ) + 1) := hs1
      nlinarith
    · simp [Finset.sum_range_succ] at key
      have hs : Real.sqrt ((2:ℕ) + 1) ^ 2 = 3 := by
        rw [Real.sq_sqrt (by positivity)]; norm_num
      set s := Real.sqrt ((2:ℕ) + 1)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s < 7/4 := by nlinarith
      have hs3 : 17/10 < s := by nlinarith
      by_contra hcon
      push Not at hcon
      have a1 : r - H > (s - 1) * H := by linarith
      have a2 : r * (r - H) > s * H * ((s - 1) * H) := by
        apply mul_lt_mul'' hcon a1 (by nlinarith) (by nlinarith)
      nlinarith
  · have g := geom_sum_mul r n
    have hpos : 0 < r ^ n := pow_pos (by linarith) n
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, r ^ k :=
      Finset.sum_nonneg (fun k _ => pow_nonneg hr0 k)
    have k2 : r ^ n * (r - 1) ≤ H * (r ^ n - 1) := by
      rw [← g]; nlinarith
    have k3 : r - 1 < H := by
      by_contra hh; push Not at hh
      nlinarith
    have hs2 : 2 ≤ Real.sqrt ((n : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (3:ℝ) ≤ n := by exact_mod_cast h3
      linarith
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_471748.main := by
  intro a ha P hprim hlc hmap
  have hint : IsIntegral ℚ a := ha.isIntegral
  set p := minpoly ℚ a with hp
  set n := p.natDegree with hn
  have hn1 : 1 ≤ n := minpoly.natDegree_pos hint
  have hlc0 : (P.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hlc.ne'
  have hdeg : P.natDegree = n := by
    have := congrArg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      Polynomial.natDegree_C_mul hlc0] at this
    exact this
  -- coefficient bound
  have hcoef : ∀ k, k ≤ n → |((P.coeff k : ℤ) : ℝ)| ≤ (OMA.S_mo_471748.height P : ℝ) := by
    intro k hk
    have : (P.coeff k).natAbs ≤ OMA.S_mo_471748.height P := by
      unfold OMA.S_mo_471748.height
      exact Finset.le_sup (f := fun k => (P.coeff k).natAbs)
        (Finset.mem_range.mpr (by omega))
    have h2 : (((P.coeff k).natAbs : ℕ) : ℝ) = |((P.coeff k : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← h2]; exact_mod_cast this
  have hcn : 1 ≤ P.coeff n := by
    rw [← hdeg]; exact hlc
  -- roots of p are roots of P
  have hroot : ∀ z : ℂ, Polynomial.aeval z p = 0 → Polynomial.aeval z P = 0 := by
    intro z hz
    rw [← Polynomial.aeval_map_algebraMap ℚ z P]
    have : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
    rw [this, hmap, map_mul, Polynomial.aeval_C, hz, mul_zero]
  have hsum : ∀ z : ℂ, Polynomial.aeval z P = 0 →
      ∑ k ∈ Finset.range (n + 1), ((P.coeff k : ℤ) : ℂ) * z ^ k = 0 := by
    intro z hz
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg] at hz
    simpa using hz
  have hsq1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.one_le_sqrt]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hH0 : (0:ℝ) ≤ (OMA.S_mo_471748.height P : ℝ) := Nat.cast_nonneg _
  unfold OMA.S_mo_471748.size
  apply max_le
  · unfold OMA.S_mo_471748.house
    apply Real.sSup_le
    · rintro x ⟨z, hz, rfl⟩
      rw [Polynomial.mem_rootSet] at hz
      exact OMA.rootBound471748 n hn1 (fun k => P.coeff k) _ hcoef hcn z
        (hsum z (hroot z hz.2))
    · positivity
  · have hden : OMA.S_mo_471748.den a ≤ P.leadingCoeff.natAbs := by
      unfold OMA.S_mo_471748.den
      apply Nat.sInf_le
      refine ⟨Int.natAbs_pos.mpr hlc.ne', ?_⟩
      have hI := isIntegral_leadingCoeff_smul P a (hroot a (minpoly.aeval ℚ a))
      have e : ((P.leadingCoeff.natAbs : ℕ) : ℂ) = ((P.leadingCoeff : ℤ) : ℂ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hlc.le]
      rw [e, ← zsmul_eq_mul]
      exact hI
    have hlcH : |((P.coeff n : ℤ) : ℝ)| ≤ (OMA.S_mo_471748.height P : ℝ) := hcoef n le_rfl
    have e2 : ((P.leadingCoeff.natAbs : ℕ) : ℝ) = |((P.coeff n : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs, Polynomial.leadingCoeff, hdeg]
    have : ((OMA.S_mo_471748.den a : ℕ) : ℝ) ≤ (P.leadingCoeff.natAbs : ℝ) := by
      exact_mod_cast hden
    nlinarith
