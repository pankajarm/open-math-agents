import OMAStatements.S_mo_314646
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_314646

namespace OMA.P_mo_314646

/-! ### Part 1: Existence of a dyadic Littlewood-Paley partition of unity -/

lemma xiNormSq_nonneg {d : ℕ} (ξ : Fin d → ℝ) : 0 ≤ xiNormSq ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem part1_exists (d : ℕ) :
    ∃ (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ),
      IsLittlewoodPaleyPartition ψ0 ψ := by
  let φ : ℝ → ℝ := fun t => if t ≤ 1 then 1 else 0
  let ψ0 : (Fin d → ℝ) → ℝ := fun ξ => φ (xiNormSq ξ)
  let ψ : ℕ → (Fin d → ℝ) → ℝ := fun j ξ =>
    if 1 ≤ j then
      φ (xiNormSq ξ / ((2 : ℝ) ^ j) ^ 2) - φ (xiNormSq ξ / ((2 : ℝ) ^ (j - 1)) ^ 2)
    else 0
  refine ⟨ψ0, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ; dsimp only [ψ0, φ]; split_ifs <;> norm_num
  · intro j ξ
    dsimp only [ψ, φ]
    split_ifs with hj h1 h2 h3
    · norm_num
    · norm_num
    · exfalso
      have hpow : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by
        have hle : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le j 1)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j - 1)]
      have hdiv : xiNormSq ξ / ((2 : ℝ) ^ j) ^ 2 ≤ xiNormSq ξ / ((2 : ℝ) ^ (j - 1)) ^ 2 :=
        div_le_div_of_nonneg_left (xiNormSq_nonneg ξ) (by positivity) hpow
      linarith
    · norm_num
    · norm_num
  · intro ξ hξ
    dsimp only [ψ0, φ]
    rw [if_neg (by linarith)]
  · intro j ξ hj hsupp
    dsimp only [ψ, φ]
    rw [if_pos hj]
    rcases hsupp with hlt | hgt
    · have h1 : xiNormSq ξ / ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr hlt.le
      have hpow : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by
        have hle : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le j 1)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j - 1)]
      have h2 : xiNormSq ξ / ((2 : ℝ) ^ j) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_trans hlt.le hpow)
      rw [if_pos h2, if_pos h1, sub_self]
    · have hpow1 : ((2 : ℝ) ^ j) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by
        have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
      have hpow0 : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by
        have hle : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j - 1)]
      have h1 : ¬ (xiNormSq ξ / ((2 : ℝ) ^ j) ^ 2 ≤ 1) := by
        rw [not_le, one_lt_div (by positivity)]; linarith
      have h2 : ¬ (xiNormSq ξ / ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ 1) := by
        rw [not_le, one_lt_div (by positivity)]; linarith
      rw [if_neg h1, if_neg h2, sub_self]
  · intro ξ N hN
    have htele : ∀ n : ℕ, ψ0 ξ + ∑ j ∈ Finset.Icc 1 n, ψ j ξ =
        φ (xiNormSq ξ / ((2 : ℝ) ^ n) ^ 2) := by
      intro n
      induction n with
      | zero => simp [ψ0]
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hIcc, Finset.sum_insert hnotmem, add_left_comm, ih]
        dsimp only [ψ]
        rw [if_pos (by omega)]
        simp
    rw [htele N]
    dsimp only [φ]
    rw [if_pos ((div_le_one (by positivity)).mpr hN.le)]

/-! ### Part 2: Pointwise two-sided equivalence of Bessel and LP weights -/

lemma four_pi_sq_gt_one : (1 : ℝ) < 4 * Real.pi ^ 2 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

theorem part2_pointwise (d : ℕ) (s : ℝ) (hs : 0 < s)
    (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ)
    (hLP : IsLittlewoodPaleyPartition ψ0 ψ)
    (ξ : Fin d → ℝ) (N : ℕ) (hN : xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2) :
    ((4 : ℝ) ^ s)⁻¹ *
      (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) ≤
      (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ∧
    (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ≤
      3 * (1 + 16 * Real.pi ^ 2) ^ s *
      (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) := by
  rcases hLP with ⟨hψ0_bd, hψ_bd, hψ0_supp, hψ_supp, hsum1⟩
  have hξ_nn : 0 ≤ xiNormSq ξ := xiNormSq_nonneg ξ
  have hB_ge1 : 1 ≤ 1 + 4 * Real.pi ^ 2 * xiNormSq ξ := by
    have : 0 ≤ 4 * Real.pi ^ 2 * xiNormSq ξ := mul_nonneg (by positivity) hξ_nn
    linarith
  have hB_pos : 0 < 1 + 4 * Real.pi ^ 2 * xiNormSq ξ := by linarith
  have hsum := hsum1 ξ N hN
  constructor
  · -- Lower bound: (4^s)⁻¹ * A ≤ B, i.e., A ≤ 4^s * B
    rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) s)]
    have h4B_ge1 : 1 ≤ (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
      have h2 : (1 : ℝ) ≤ (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := Real.one_le_rpow hB_ge1 hs.le
      nlinarith
    have hterm0 : ψ0 ξ ^ 2 ≤ (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ0 ξ := by
      have h0 := hψ0_bd ξ
      have hsq : ψ0 ξ ^ 2 ≤ ψ0 ξ := by nlinarith
      nlinarith
    have htermj : ∀ j ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2 ≤
          (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ j ξ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjb := hψ_bd j ξ
      by_cases h0 : ψ j ξ = 0
      · simp [h0]
      · have hge : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ xiNormSq ξ := by
          by_contra hlt
          exact h0 (hψ_supp j ξ hj1 (Or.inl (lt_of_not_ge hlt)))
        have h2j : (2 : ℝ) ^ (2 * (j : ℝ) * s) = (((2 : ℝ) ^ j) ^ 2) ^ s := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hpow_le : ((2 : ℝ) ^ j) ^ 2 ≤ 4 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) := by
          have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 * ((2 : ℝ) ^ (j - 1)) ^ 2 := by
            have hj' : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hj']
            rw [pow_succ]; ring
          have hpi := four_pi_sq_gt_one
          nlinarith
        have hrpow : (2 : ℝ) ^ (2 * (j : ℝ) * s) ≤
            (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
          rw [h2j, ← Real.mul_rpow (by norm_num) hB_pos.le]
          exact Real.rpow_le_rpow (by positivity) hpow_le hs.le
        have hsq : ψ j ξ ^ 2 ≤ ψ j ξ := by nlinarith
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * (j : ℝ) * s)]
    calc ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2
        ≤ (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ0 ξ +
          ∑ j ∈ Finset.Icc 1 N, (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s * ψ j ξ :=
          add_le_add hterm0 (Finset.sum_le_sum htermj)
      _ = (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s *
          (ψ0 ξ + ∑ j ∈ Finset.Icc 1 N, ψ j ξ) := by
          rw [← Finset.mul_sum, mul_add]
      _ = (4 : ℝ) ^ s * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by rw [hsum, mul_one]
  · -- Upper bound: B ≤ 3 * (1 + 16 π²)^s * A
    -- Unify index 0 with 1..N: c 0 = ψ0 ξ, c j = ψ j ξ for j ≥ 1
    let c : ℕ → ℝ := fun j => if j = 0 then ψ0 ξ else ψ j ξ
    let w : ℕ → ℝ := fun j => if j = 0 then 1 else (2 : ℝ) ^ (2 * (j : ℝ) * s)
    let I : Finset ℕ := Finset.Icc 0 N
    have hI_split : I = insert 0 (Finset.Icc 1 N) := by
      ext j; simp only [I, Finset.mem_Icc, Finset.mem_insert]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
    have hsum_c : ∑ j ∈ I, c j = 1 := by
      rw [hI_split, Finset.sum_insert h0_not]
      have h1 : ∑ j ∈ Finset.Icc 1 N, c j = ∑ j ∈ Finset.Icc 1 N, ψ j ξ :=
        Finset.sum_congr rfl fun j hj => by
          have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          simp [c, this]
      simpa [c, h1] using hsum
    have hsum_A : ∑ j ∈ I, w j * c j ^ 2 =
        ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2 := by
      rw [hI_split, Finset.sum_insert h0_not]
      have h1 : ∑ j ∈ Finset.Icc 1 N, w j * c j ^ 2 =
          ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2 :=
        Finset.sum_congr rfl fun j hj => by
          have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          simp [c, w, this]
      rw [h1]; simp [c, w]
    -- Active set J = {j ∈ I | c j ≠ 0} has card ≤ 3
    let J : Finset ℕ := I.filter (fun j => c j ≠ 0)
    have hJ_card : J.card ≤ 3 := by
      by_cases hJne : J.Nonempty
      · let j0 := J.min' hJne
        have hj0_mem : j0 ∈ J := Finset.min'_mem J hJne
        have hJ_sub : J ⊆ Finset.Icc j0 (j0 + 2) := by
          intro j hj
          have hj_ge : j0 ≤ j := Finset.min'_le J j hj
          rw [Finset.mem_Icc]
          refine ⟨hj_ge, ?_⟩
          by_contra hgt
          have hgap : j0 + 3 ≤ j := by omega
          have hj_nz : c j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hj0_nz : c j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
          have hj1 : 1 ≤ j := by omega
          have hξ_ge : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ xiNormSq ξ := by
            by_contra hlt
            have h0 : ψ j ξ = 0 := hψ_supp j ξ hj1 (Or.inl (lt_of_not_ge hlt))
            exact hj_nz (by simp [c, show j ≠ 0 by omega, h0])
          have hξ_le : xiNormSq ξ ≤ ((2 : ℝ) ^ (j0 + 1)) ^ 2 := by
            by_cases hj00 : j0 = 0
            · rw [hj00]
              by_contra hgt4
              have h0 : ψ0 ξ = 0 := hψ0_supp ξ (by norm_num at hgt4; linarith)
              exact hj0_nz (by simp [c, hj00, h0])
            · by_contra hgt'
              have h0 : ψ j0 ξ = 0 := hψ_supp j0 ξ (by omega) (Or.inr (lt_of_not_ge hgt'))
              exact hj0_nz (by simp [c, hj00, h0])
          have hlt_pow : ((2 : ℝ) ^ (j0 + 1)) ^ 2 < ((2 : ℝ) ^ (j - 1)) ^ 2 := by
            have h1 : (2 : ℝ) ^ (j0 + 1) < (2 : ℝ) ^ (j - 1) :=
              pow_lt_pow_right₀ (by norm_num) (by omega)
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (j0 + 1)]
          linarith
        calc J.card ≤ (Finset.Icc j0 (j0 + 2)).card := Finset.card_le_card hJ_sub
          _ = 3 := by simp; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hJne]; simp
    -- Cauchy-Schwarz on J: 1 = (∑_{j ∈ J} c j)^2 ≤ J.card * ∑_{j ∈ J} c j ^ 2
    have hsum_J : ∑ j ∈ J, c j = 1 := by
      rw [← hsum_c]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      simp only [J, Finset.mem_filter, not_and, not_not] at hnot
      exact hnot hj
    have hcs : 1 ≤ 3 * ∑ j ∈ J, c j ^ 2 := by
      have h1 : (∑ j ∈ J, c j) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, c j ^ 2 := by
        have hnn : 0 ≤ ∑ i ∈ J, ∑ j ∈ J, (c i - c j) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i ∈ J, ∑ j ∈ J, (c i - c j) ^ 2 =
            2 * ((J.card : ℝ) * ∑ j ∈ J, c j ^ 2 - (∑ j ∈ J, c j) ^ 2) := by
          have hterm : ∀ i j, (c i - c j) ^ 2 = c i ^ 2 - 2 * (c i * c j) + c j ^ 2 := fun i j => by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        linarith
      rw [hsum_J, one_pow] at h1
      have hcard3 : (J.card : ℝ) ≤ 3 := by exact_mod_cast hJ_card
      have hsq_nn : 0 ≤ ∑ j ∈ J, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    -- For every active j ∈ J, B ≤ (1 + 16 π²)^s * w j
    have hB_le_w : ∀ j ∈ J,
        (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ≤ (1 + 16 * Real.pi ^ 2) ^ s * w j := by
      intro j hj
      have hj_nz : c j ≠ 0 := (Finset.mem_filter.mp hj).2
      by_cases hj0 : j = 0
      · subst hj0
        have hξ4 : xiNormSq ξ ≤ 4 := by
          by_contra hgt4
          exact hj_nz (by simp [c, hψ0_supp ξ (lt_of_not_ge hgt4)])
        simp only [w, ↓reduceIte, mul_one]
        exact Real.rpow_le_rpow hB_pos.le (by nlinarith [sq_nonneg Real.pi]) hs.le
      · have hj1 : 1 ≤ j := by omega
        have hξ_le : xiNormSq ξ ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by
          by_contra hgt
          exact hj_nz (by simp [c, hj0, hψ_supp j ξ hj1 (Or.inr (lt_of_not_ge hgt))])
        have h2j_ge1 : 1 ≤ ((2 : ℝ) ^ j) ^ 2 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        have hbase : 1 + 4 * Real.pi ^ 2 * xiNormSq ξ ≤
            (1 + 16 * Real.pi ^ 2) * ((2 : ℝ) ^ j) ^ 2 := by
          have h4 : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 := by rw [pow_succ]; ring
          nlinarith [sq_nonneg Real.pi]
        have hwj : w j = (((2 : ℝ) ^ j) ^ 2) ^ s := by
          simp only [w, hj0, ↓reduceIte]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hwj, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow hB_pos.le hbase hs.le
    rw [← hsum_A]
    have hBs_nn : 0 ≤ (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := Real.rpow_nonneg hB_pos.le s
    calc (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s
        ≤ (3 * ∑ j ∈ J, c j ^ 2) * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by nlinarith
      _ = 3 * ∑ j ∈ J, c j ^ 2 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ 3 * ∑ j ∈ J, c j ^ 2 * ((1 + 16 * Real.pi ^ 2) ^ s * w j) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (hB_le_w j hj) (sq_nonneg _)
      _ = 3 * (1 + 16 * Real.pi ^ 2) ^ s * ∑ j ∈ J, w j * c j ^ 2 := by
          rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 3 * (1 + 16 * Real.pi ^ 2) ^ s * ∑ j ∈ I, w j * c j ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_)
            (by positivity)
          have hw_nn : 0 ≤ w j := by
            dsimp only [w]; split_ifs
            · norm_num
            · positivity
          exact mul_nonneg hw_nn (sq_nonneg _)

/-! ### Part 3: Inhomogeneous vs homogeneous symbol and high-frequency factorization -/

theorem part3_symbol (d : ℕ) (s : ℝ) (hs : 0 < s) (ξ : Fin d → ℝ) :
    (1 / 2 : ℝ) * (1 + homogSymbol s ξ) ≤ besselSymbol s ξ ∧
    besselSymbol s ξ ≤ (2 : ℝ) ^ (s / 2) * (1 + homogSymbol s ξ) ∧
    ((1 / 4 : ℝ) ≤ xiNormSq ξ →
      besselSymbol s ξ =
        reductionMultiplier s (Real.sqrt (xiNormSq ξ)) * homogSymbol s ξ ∧
      homogSymbol s ξ =
        reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) * besselSymbol s ξ ∧
      1 ≤ reductionMultiplier s (Real.sqrt (xiNormSq ξ)) ∧
      reductionMultiplier s (Real.sqrt (xiNormSq ξ)) ≤ (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2) ∧
      (1 + (Real.pi ^ 2)⁻¹) ^ (-(s / 2)) ≤ reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) ∧
      reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) ≤ 1) := by
  set u : ℝ := 4 * Real.pi ^ 2 * xiNormSq ξ
  have hu_nn : 0 ≤ u := mul_nonneg (by positivity) (xiNormSq_nonneg ξ)
  have hs2 : 0 ≤ s / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold besselSymbol homogSymbol
    have h1 : (1 : ℝ) ≤ (1 + u) ^ (s / 2) := Real.one_le_rpow (by linarith) hs2
    have h2 : u ^ (s / 2) ≤ (1 + u) ^ (s / 2) := Real.rpow_le_rpow hu_nn (by linarith) hs2
    linarith
  · unfold besselSymbol homogSymbol
    by_cases hu1 : u ≤ 1
    · have h1 : (1 + u) ^ (s / 2) ≤ (2 : ℝ) ^ (s / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hs2
      have h2 : 0 ≤ u ^ (s / 2) := Real.rpow_nonneg hu_nn _
      have h2s : 0 ≤ (2 : ℝ) ^ (s / 2) := by positivity
      nlinarith
    · have h1 : 1 + u ≤ 2 * u := by linarith
      have h2 : (1 + u) ^ (s / 2) ≤ (2 : ℝ) ^ (s / 2) * u ^ (s / 2) := by
        rw [← Real.mul_rpow (by norm_num) hu_nn]
        exact Real.rpow_le_rpow (by linarith) h1 hs2
      have h2s : 0 ≤ (2 : ℝ) ^ (s / 2) := by positivity
      nlinarith
  · intro hξ
    have hsq : Real.sqrt (xiNormSq ξ) ^ 2 = xiNormSq ξ := Real.sq_sqrt (by linarith)
    have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hu_ge : Real.pi ^ 2 ≤ u := by
      dsimp only [u]; nlinarith
    have hu_pos : 0 < u := lt_of_lt_of_le hpi_pos hu_ge
    have hfact : 1 + u = (1 + u⁻¹) * u := by field_simp [hu_pos.ne']; ring
    have hm_eq : reductionMultiplier s (Real.sqrt (xiNormSq ξ)) = (1 + u⁻¹) ^ (s / 2) := by
      unfold reductionMultiplier; rw [hsq]
    have hm_neg_eq : reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) = (1 + u⁻¹) ^ (-(s / 2)) := by
      unfold reductionMultiplier; rw [hsq, neg_div]
    have h1u_pos : 0 < 1 + u⁻¹ := by positivity
    have h1u_ge1 : 1 ≤ 1 + u⁻¹ := by linarith [inv_pos.mpr hu_pos]
    have h1u_le : 1 + u⁻¹ ≤ 1 + (Real.pi ^ 2)⁻¹ := by
      have : u⁻¹ ≤ (Real.pi ^ 2)⁻¹ := inv_anti₀ hpi_pos hu_ge
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold besselSymbol homogSymbol
      rw [hm_eq, hfact, Real.mul_rpow h1u_pos.le hu_pos.le]
    · unfold besselSymbol homogSymbol
      rw [hm_neg_eq, hfact, Real.mul_rpow h1u_pos.le hu_pos.le, ← mul_assoc,
          ← Real.rpow_add h1u_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    · rw [hm_eq]; exact Real.one_le_rpow h1u_ge1 hs2
    · rw [hm_eq]; exact Real.rpow_le_rpow h1u_pos.le h1u_le hs2
    · rw [hm_neg_eq]
      exact Real.rpow_le_rpow_of_nonpos h1u_pos h1u_le (by linarith)
    · rw [hm_neg_eq]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1u_ge1 (by linarith)

/-! ### Part 4: Scale-invariant Mikhlin-Hörmander derivative bounds -/

lemma reductionMultiplier_hasDerivAt (t r : ℝ) (hr : 0 < r) :
    HasDerivAt (reductionMultiplier t)
      (-t * (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (t / 2 - 1) *
        (4 * Real.pi ^ 2 * r ^ 2)⁻¹ / r) r := by
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hc_pos : 0 < 4 * Real.pi ^ 2 * r ^ 2 := by positivity
  have hbase_pos : 0 < 1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹ := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2) (4 * Real.pi ^ 2 * (2 * r)) r := by
    have hp := hasDerivAt_pow 2 r
    simpa using hp.const_mul (4 * Real.pi ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => (4 * Real.pi ^ 2 * x ^ 2)⁻¹)
      (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2) r :=
    h1.inv hc_pos.ne'
  have h3 : HasDerivAt (fun x : ℝ => 1 + (4 * Real.pi ^ 2 * x ^ 2)⁻¹)
      (-(4 * Real.pi ^ 2 * (2 * r)) / (4 * Real.pi ^ 2 * r ^ 2) ^ 2) r :=
    h2.const_add 1
  have h4 := h3.rpow_const (p := t / 2) (Or.inl hbase_pos.ne')
  unfold reductionMultiplier
  convert h4 using 1
  field_simp [hr.ne', hc_pos.ne']

theorem part4_deriv (s r : ℝ) (hs : 0 < s) (hr : (1 / 2 : ℝ) ≤ r) :
    (∃ d1 : ℝ, HasDerivAt (reductionMultiplier s) d1 r ∧
      |r * d1| ≤ s * (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2)) ∧
    (∃ d2 : ℝ, HasDerivAt (reductionMultiplier (-s)) d2 r ∧
      |r * d2| ≤ s) := by
  have hr_pos : 0 < r := by linarith
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  set u : ℝ := 4 * Real.pi ^ 2 * r ^ 2
  have hu_ge : Real.pi ^ 2 ≤ u := by
    dsimp only [u]
    have hr2 : 1 ≤ 4 * r ^ 2 := by nlinarith
    nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le hpi_pos hu_ge
  have h1u_pos : 0 < 1 + u⁻¹ := by positivity
  have h1u_ge1 : 1 ≤ 1 + u⁻¹ := by linarith [inv_pos.mpr hu_pos]
  have h1u_le : 1 + u⁻¹ ≤ 1 + (Real.pi ^ 2)⁻¹ := by
    have : u⁻¹ ≤ (Real.pi ^ 2)⁻¹ := inv_anti₀ hpi_pos hu_ge
    linarith
  have hfrac : u⁻¹ / (1 + u⁻¹) ≤ 1 := (div_le_one h1u_pos).mpr (by linarith)
  constructor
  · refine ⟨_, reductionMultiplier_hasDerivAt s r hr_pos, ?_⟩
    have hrd : r * (-s * (1 + u⁻¹) ^ (s / 2 - 1) * u⁻¹ / r) =
        -s * (1 + u⁻¹) ^ (s / 2) * (u⁻¹ / (1 + u⁻¹)) := by
      have hrp : (1 + u⁻¹) ^ (s / 2) = (1 + u⁻¹) ^ (s / 2 - 1) * (1 + u⁻¹) := by
        rw [← Real.rpow_add_one h1u_pos.ne']; congr 1; ring
      rw [hrp]
      field_simp [hr_pos.ne', h1u_pos.ne']
    rw [hrd, abs_mul, abs_mul, abs_neg, abs_of_pos hs,
        abs_of_pos (Real.rpow_pos_of_pos h1u_pos _), abs_of_pos (div_pos (inv_pos.mpr hu_pos) h1u_pos)]
    have hpow : (1 + u⁻¹) ^ (s / 2) ≤ (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2) :=
      Real.rpow_le_rpow h1u_pos.le h1u_le (by linarith)
    calc s * (1 + u⁻¹) ^ (s / 2) * (u⁻¹ / (1 + u⁻¹))
        ≤ s * (1 + u⁻¹) ^ (s / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ s * (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2) := by nlinarith
  · refine ⟨_, reductionMultiplier_hasDerivAt (-s) r hr_pos, ?_⟩
    have hrd : r * (-(-s) * (1 + u⁻¹) ^ ((-s) / 2 - 1) * u⁻¹ / r) =
        s * (1 + u⁻¹) ^ (-(s / 2)) * (u⁻¹ / (1 + u⁻¹)) := by
      have hrp : (1 + u⁻¹) ^ (-(s / 2)) = (1 + u⁻¹) ^ ((-s) / 2 - 1) * (1 + u⁻¹) := by
        rw [← Real.rpow_add_one h1u_pos.ne']; congr 1; ring
      rw [hrp]
      field_simp [hr_pos.ne', h1u_pos.ne']
    rw [hrd, abs_mul, abs_mul, abs_of_pos hs,
        abs_of_pos (Real.rpow_pos_of_pos h1u_pos _), abs_of_pos (div_pos (inv_pos.mpr hu_pos) h1u_pos)]
    have hpow : (1 + u⁻¹) ^ (-(s / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1u_ge1 (by linarith)
    calc s * (1 + u⁻¹) ^ (-(s / 2)) * (u⁻¹ / (1 + u⁻¹))
        ≤ s * (1 + u⁻¹) ^ (-(s / 2)) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ s := by nlinarith

/-! ### Part 5: Exact `W^{s,2}` Plancherel fractional Sobolev norm equivalence -/

theorem part5_plancherel (d : ℕ) (s : ℝ) (hs : 0 < s)
    (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ)
    (hLP : IsLittlewoodPaleyPartition ψ0 ψ)
    (S : Finset (Fin d → ℝ)) (w F : (Fin d → ℝ) → ℝ) (N : ℕ)
    (hw : ∀ ξ ∈ S, 0 ≤ w ξ)
    (hS : ∀ ξ ∈ S, xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2) :
    (Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ *
      (lpLowL2Norm ψ0 S w F + lpHighL2Norm s ψ N S w F) ≤
      besselL2Norm s S w F ∧
    besselL2Norm s S w F ≤
      Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) *
      (lpLowL2Norm ψ0 S w F + lpHighL2Norm s ψ N S w F) := by
  set L : ℝ := ∑ ξ ∈ S, w ξ * (ψ0 ξ * F ξ) ^ 2
  set H : ℝ := ∑ j ∈ Finset.Icc 1 N,
    (2 : ℝ) ^ (2 * (j : ℝ) * s) * ∑ ξ ∈ S, w ξ * (ψ j ξ * F ξ) ^ 2
  set B : ℝ := ∑ ξ ∈ S, w ξ * (besselSymbol s ξ * F ξ) ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun ξ hξ => mul_nonneg (hw ξ hξ) (sq_nonneg _)
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ hξ => mul_nonneg (hw ξ hξ) (sq_nonneg _))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun ξ hξ => mul_nonneg (hw ξ hξ) (sq_nonneg _)
  -- Rewrite L + H as ∑ ξ ∈ S, w ξ * F ξ ^ 2 * (ψ0 ξ ^ 2 + ∑ j, 2^(2js) * ψ j ξ ^ 2)
  have hLH_eq : L + H = ∑ ξ ∈ S, w ξ * F ξ ^ 2 *
      (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) := by
    have hH_swap : H = ∑ ξ ∈ S, ∑ j ∈ Finset.Icc 1 N,
        w ξ * F ξ ^ 2 * ((2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) := by
      dsimp only [H]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun j _ => by ring
    dsimp only [L]
    rw [hH_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => by
      rw [← Finset.mul_sum]; ring
  have hB_eq : B = ∑ ξ ∈ S, w ξ * F ξ ^ 2 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold besselSymbol
    have hpos : 0 ≤ 1 + 4 * Real.pi ^ 2 * xiNormSq ξ := by positivity [xiNormSq_nonneg ξ]
    have hsq : ((1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ (s / 2)) ^ 2 =
        (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
      congr 1; ring
    calc w ξ * ((1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ (s / 2) * F ξ) ^ 2
        = w ξ * F ξ ^ 2 * ((1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ (s / 2)) ^ 2 := by ring
      _ = w ξ * F ξ ^ 2 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s := by rw [hsq]
  have hlow_sq : ((4 : ℝ) ^ s)⁻¹ * (L + H) ≤ B := by
    rw [hLH_eq, hB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hp := (part2_pointwise d s hs ψ0 ψ hLP ξ N (hS ξ hξ)).1
    have hwf : 0 ≤ w ξ * F ξ ^ 2 := mul_nonneg (hw ξ hξ) (sq_nonneg _)
    calc ((4 : ℝ) ^ s)⁻¹ * (w ξ * F ξ ^ 2 *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2))
        = w ξ * F ξ ^ 2 * (((4 : ℝ) ^ s)⁻¹ *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)) := by ring
      _ ≤ w ξ * F ξ ^ 2 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s :=
          mul_le_mul_of_nonneg_left hp hwf
  have hhigh_sq : B ≤ 3 * (1 + 16 * Real.pi ^ 2) ^ s * (L + H) := by
    rw [hLH_eq, hB_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    have hp := (part2_pointwise d s hs ψ0 ψ hLP ξ N (hS ξ hξ)).2
    have hwf : 0 ≤ w ξ * F ξ ^ 2 := mul_nonneg (hw ξ hξ) (sq_nonneg _)
    calc w ξ * F ξ ^ 2 * (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s
        ≤ w ξ * F ξ ^ 2 * (3 * (1 + 16 * Real.pi ^ 2) ^ s *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hp hwf
      _ = 3 * (1 + 16 * Real.pi ^ 2) ^ s * (w ξ * F ξ ^ 2 *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)) := by ring
  change (Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ * (Real.sqrt L + Real.sqrt H) ≤ Real.sqrt B ∧
    Real.sqrt B ≤ Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) * (Real.sqrt L + Real.sqrt H)
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    have hsum_sqrt : Real.sqrt L + Real.sqrt H ≤ Real.sqrt 2 * Real.sqrt (L + H) := by
      have hsq : (Real.sqrt L + Real.sqrt H) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (L + H)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (add_nonneg hL_nn hH_nn)]
        have h1 : (Real.sqrt L + Real.sqrt H) ^ 2 = L + H + 2 * (Real.sqrt L * Real.sqrt H) := by
          rw [add_sq, Real.sq_sqrt hL_nn, Real.sq_sqrt hH_nn]; ring
        have h2 : 2 * (Real.sqrt L * Real.sqrt H) ≤ L + H := by
          nlinarith [sq_nonneg (Real.sqrt L - Real.sqrt H), Real.sq_sqrt hL_nn, Real.sq_sqrt hH_nn]
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have h4s : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hB_ge : Real.sqrt (L + H) ≤ (2 : ℝ) ^ s * Real.sqrt B := by
      have h1 : L + H ≤ ((2 : ℝ) ^ s) ^ 2 * B := by
        rw [← h4s]; exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) s)).mp hlow_sq
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h2
      exact h2
    calc Real.sqrt L + Real.sqrt H
        ≤ Real.sqrt 2 * Real.sqrt (L + H) := hsum_sqrt
      _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ s * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left hB_ge (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (2 : ℝ) ^ s * Real.sqrt B := by ring
  · have hsqrt_sum : Real.sqrt (L + H) ≤ Real.sqrt L + Real.sqrt H := by
      have hsq : L + H ≤ (Real.sqrt L + Real.sqrt H) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hL_nn, Real.sq_sqrt hH_nn]
        nlinarith [Real.sqrt_nonneg L, Real.sqrt_nonneg H]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have h16s : (1 + 16 * Real.pi ^ 2) ^ s = ((1 + 16 * Real.pi ^ 2) ^ (s / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((1 + 16 * Real.pi ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hB_le : Real.sqrt B ≤ Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) * Real.sqrt (L + H) := by
      have h1 := Real.sqrt_le_sqrt hhigh_sq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h16s,
          Real.sqrt_sq (by positivity)] at h1
      exact h1
    exact le_trans hB_le (mul_le_mul_of_nonneg_left hsqrt_sum (by positivity))

end OMA.P_mo_314646

theorem OMA.solution : type_of% @OMA.S_mo_314646.main :=
  ⟨OMA.P_mo_314646.part1_exists,
   OMA.P_mo_314646.part2_pointwise,
   OMA.P_mo_314646.part3_symbol,
   OMA.P_mo_314646.part4_deriv,
   OMA.P_mo_314646.part5_plancherel⟩
