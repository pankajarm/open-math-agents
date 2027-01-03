import OMAStatements.S_mo_324095_c2
import Mathlib

/-!
# Proof of `mo-324095-c2`

Credit: @pankajarm; question asked on MathOverflow by James Baxter (25 February 2019); parent
statement `statements/mo-324095.lean` by @yhay81 (PR #66465); parent proof
`proofs/mo-324095.lean` by @yhay81 (PR #66477; no shorter-proof records on main).

Conjunct (1) reuses the proof of @yhay81 (PR #66477) for part (i).

Conjunct (2) refutes part (ii) with `c = 1` and `g 0 = 0` via the series
`s(ε, x) = ∑'_{n : ℕ} F_n(ε) * ψ_n(x)`, where for `d = n + 1`:
* `F_n(ε) = ε ^ d * (1 - ε) ^ (d ^ 2) = ∑_{k = d}^{d + d ^ 2} coeff n k * ε ^ k`;
* `h_n = (1 / 4) ^ (d ^ 2)`, `M_n = (F_n(1 / (d + 1)))⁻¹`, `ω_n = M_n / h_n`;
* `ψ_n(x) = h_n * sin(ω_n * (x - 1 / 2))`;
* `g_k(x) = ∑_{n < k} coeff n k * ψ_n(x)` (a finite sum of smooth functions, with `g_0 = 0`).

For every `k` and `x`, `|g_k(x)| ≤ ∑_{n < k} (1 / 2) ^ (n + 1) ≤ 1`, so `∑_{k=0}^i ε^k g_k(x)`
converges uniformly on `[0, 1]` to `s(ε, x)` for all `ε ∈ (0, 1)`. Moreover
`M_n ≤ ((d + 1) * e) ^ d`, so `∑_n F_n(ε) * M_n < ∞` for every `ε ∈ (0, 1)`, making `s(ε)`
continuously differentiable on `ℝ` with `s'(ε, 1 / 2) = ∑'_n F_n(ε) * M_n`. Evaluating at
`ε = 1 / (m + 2)` yields `s'(1 / (m + 2), 1 / 2) ≥ F_m(1 / (m + 2)) * M_m = 1`, whereas
`(g_0)'(1 / 2) = 0`, refuting uniform convergence of `s'(ε)` to `(g_0)'` as `ε → 0+`.
-/

namespace OMA.P324095C2

open Filter Set Topology

private theorem bound_terms (g : ℕ → ℝ → ℝ) (e : ℝ) (S : ℝ → ℝ)
    (hg : ∀ k, ContinuousOn (g k) (Icc 0 1))
    (hu : TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), e ^ k * g k x)
      S atTop (Icc 0 1)) :
    ∃ U : ℝ, 0 < U ∧ ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, |e ^ k * g k x| ≤ U := by
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu (1 / 2) (by norm_num))
  have hb : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |e ^ k * g k x| ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := (isCompact_Icc).exists_bound_of_continuousOn
      ((continuousOn_const.mul (hg k)) : ContinuousOn (fun x => e ^ k * g k x) (Icc 0 1))
    exact ⟨max M 0, le_max_right _ _, fun x hx => by
      have := hM x hx; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)⟩
  choose M hM0 hM using hb
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), M k, by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k := Finset.sum_nonneg (fun k _ => hM0 k)
    linarith, fun k x hx => ?_⟩
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k := Finset.sum_nonneg (fun k _ => hM0 k)
  by_cases hk : k ≤ N
  · have : M k ≤ ∑ k ∈ Finset.range (N + 1), M k :=
      Finset.single_le_sum (fun k _ => hM0 k) (Finset.mem_range.2 (by omega))
    have := hM k x hx
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := hN (j + 1) (by omega) x hx
    have h2 := hN j (by omega) x hx
    rw [Finset.sum_range_succ] at h1
    rw [Real.dist_eq] at h1 h2
    have := abs_sub_lt_iff.1 h1
    have := abs_sub_lt_iff.1 h2
    rw [abs_le]
    constructor <;> linarith

private theorem part1 :
    ∀ (g : ℕ → ℝ → ℝ) (c : ℝ) (s : ℝ → ℝ → ℝ),
      (∀ k, ContDiffOn ℝ 1 (g k) (Icc 0 1)) → 0 < c →
      (∀ ε ∈ Ioo 0 c,
        TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), ε ^ k * g k x)
          (s ε) atTop (Icc 0 1) ∧ ContDiffOn ℝ 1 (s ε) (Icc 0 1)) →
      TendstoUniformlyOn s (g 0) (nhdsWithin 0 (Ioi 0)) (Icc 0 1) := by
  intro g c s hg hc hs
  set e := c / 2 with he
  have he0 : 0 < e := by positivity
  have hmem : e ∈ Ioo 0 c := ⟨he0, by linarith⟩
  obtain ⟨U, hU0, hU⟩ := bound_terms g e (s e) (fun k => (hg k).continuousOn) (hs e hmem).1
  have key : ∀ d, 0 < d → d ≤ e / 2 → ∀ x ∈ Icc (0 : ℝ) 1, |s d x - g 0 x| ≤ 2 * U * d / e := by
    intro d hd0 hde x hx
    have hdmem : d ∈ Ioo 0 c := ⟨hd0, by linarith⟩
    have hlim := ((hs d hdmem).1).tendsto_at hx
    have hpart : ∀ i : ℕ,
        |∑ k ∈ Finset.range (i + 1), d ^ k * g k x - g 0 x| ≤ 2 * U * d / e := by
      intro i
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, add_sub_cancel_right]
      set r := d / e with hr
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ he0]; linarith
      have hterm : ∀ k ∈ Finset.range i, |d ^ (k + 1) * g (k + 1) x| ≤ r * (1 / 2) ^ k * U := by
        intro k _
        have hdk : d ^ (k + 1) = r ^ (k + 1) * e ^ (k + 1) := by
          rw [← mul_pow, hr, div_mul_cancel₀ _ he0.ne']
        rw [hdk, mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
        have h1 := hU (k + 1) x hx
        have h2 : r ^ (k + 1) ≤ r * (1 / 2) ^ k := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr1 k) hr0
        calc r ^ (k + 1) * |e ^ (k + 1) * g (k + 1) x| ≤ r ^ (k + 1) * U :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)
          _ ≤ r * (1 / 2) ^ k * U := mul_le_mul_of_nonneg_right h2 hU0.le
      calc |∑ k ∈ Finset.range i, d ^ (k + 1) * g (k + 1) x|
          ≤ ∑ k ∈ Finset.range i, |d ^ (k + 1) * g (k + 1) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range i, r * (1 / 2) ^ k * U := Finset.sum_le_sum hterm
        _ = r * U * ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ r * U * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le i) (by positivity)
        _ = 2 * U * d / e := by rw [hr]; ring
    have hlim' : Tendsto (fun i : ℕ => ∑ k ∈ Finset.range (i + 1), d ^ k * g k x - g 0 x)
        atTop (𝓝 (s d x - g 0 x)) := hlim.sub_const _
    exact le_of_tendsto' (continuous_abs.tendsto _ |>.comp hlim') hpart
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hpos : 0 < min (e / 2) (η * e / (4 * U)) := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), d ∈ Ioo 0 (min (e / 2) (η * e / (4 * U))) :=
    Ioo_mem_nhdsGT hpos
  filter_upwards [hev] with d hd x hx
  have hd1 : d ≤ e / 2 := le_trans hd.2.le (min_le_left _ _)
  have hd2 : d < η * e / (4 * U) := lt_of_lt_of_le hd.2 (min_le_right _ _)
  have := key d hd.1 hd1 x hx
  rw [Real.dist_eq, abs_sub_comm]
  have h3 : 2 * U * d / e < η := by
    rw [div_lt_iff₀ he0]
    rw [lt_div_iff₀ (by positivity)] at hd2
    nlinarith
  linarith

private noncomputable def F (n : ℕ) (ε : ℝ) : ℝ :=
  ε ^ (n + 1) * (1 - ε) ^ ((n + 1) ^ 2)

private noncomputable def hAmp (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ ((n + 1) ^ 2)

private noncomputable def Mslope (n : ℕ) : ℝ :=
  (F n (1 / ((n + 2 : ℕ) : ℝ)))⁻¹

private noncomputable def freq (n : ℕ) : ℝ :=
  Mslope n / hAmp n

private noncomputable def psi (n : ℕ) (x : ℝ) : ℝ :=
  hAmp n * Real.sin (freq n * (x - 1 / 2))

private def cCoeff (n k : ℕ) : ℝ :=
  if n + 1 ≤ k ∧ k ≤ (n + 1) + (n + 1) ^ 2 then
    (-1 : ℝ) ^ (k - (n + 1)) * (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ)
  else 0

private noncomputable def gFun (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range k, cCoeff n k * psi n x

private noncomputable def sFun (ε x : ℝ) : ℝ :=
  ∑' n : ℕ, F n ε * psi n x

private theorem F_pos {n : ℕ} {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : 0 < F n ε := by
  unfold F
  exact mul_pos (pow_pos hε.1 _) (pow_pos (sub_pos.mpr hε.2) _)

private theorem hAmp_pos (n : ℕ) : 0 < hAmp n := by
  unfold hAmp
  positivity

private theorem inv_succ_mem_Ioo (n : ℕ) : (1 / ((n + 2 : ℕ) : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < n + 2 by omega)
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr h1⟩

private theorem Mslope_pos (n : ℕ) : 0 < Mslope n :=
  inv_pos.mpr (F_pos (inv_succ_mem_Ioo n))

private theorem abs_psi_le (n : ℕ) (x : ℝ) : |psi n x| ≤ hAmp n := by
  unfold psi
  rw [abs_mul, abs_of_pos (hAmp_pos n)]
  exact mul_le_of_le_one_right (le_of_lt (hAmp_pos n)) (Real.abs_sin_le_one _)

private theorem F_eq_sum_cCoeff (n : ℕ) (ε : ℝ) :
    F n ε = ∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2), cCoeff n k * ε ^ k := by
  unfold F
  have hbin : (1 - ε) ^ ((n + 1) ^ 2) =
      ∑ j ∈ Finset.range ((n + 1) ^ 2 + 1),
        (-1 : ℝ) ^ j * (Nat.choose ((n + 1) ^ 2) j : ℝ) * ε ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hbin, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => k - (n + 1)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨n + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    unfold cCoeff
    rw [if_pos hk]
    have hpow : ε ^ k = ε ^ (n + 1) * ε ^ (k - (n + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hk.1]
    rw [hpow]
    ring

private theorem abs_cCoeff_mul_psi_le (n k : ℕ) (x : ℝ) :
    |cCoeff n k * psi n x| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold cCoeff
  split_ifs with h
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hch : (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) ≤ (2 : ℝ) ^ ((n + 1) ^ 2) := by
      exact_mod_cast Nat.choose_le_two_pow ((n + 1) ^ 2) (k - (n + 1))
    have hpow1 : (2 : ℝ) ^ ((n + 1) ^ 2) * (1 / 4 : ℝ) ^ ((n + 1) ^ 2) =
        (1 / 2 : ℝ) ^ ((n + 1) ^ 2) := by
      rw [← mul_pow]
      norm_num
    have hle_exp : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have hpow2 : (1 / 2 : ℝ) ^ ((n + 1) ^ 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
    calc (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) * |psi n x|
        ≤ (2 : ℝ) ^ ((n + 1) ^ 2) * hAmp n :=
          mul_le_mul hch (abs_psi_le n x) (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ ((n + 1) ^ 2) := hpow1
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := hpow2
  · simp only [zero_mul, abs_zero]
    positivity

private theorem abs_gFun_le_one (k : ℕ) (x : ℝ) : |gFun k x| ≤ 1 := by
  unfold gFun
  calc |∑ n ∈ Finset.range k, cCoeff n k * psi n x|
      ≤ ∑ n ∈ Finset.range k, |cCoeff n k * psi n x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum fun n _ => abs_cCoeff_mul_psi_le n k x
    _ = (1 / 2 : ℝ) * ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by rw [pow_succ']
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (by norm_num)
    _ = 1 := by norm_num

private theorem summable_row_norm (n : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    ∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2), |ε ^ k * cCoeff n k * psi n x| ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
  have hterm : ∀ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2),
      |ε ^ k * cCoeff n k * psi n x| ≤
        (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) * hAmp n := by
    intro k hk
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε.1 k)]
    have hεk : ε ^ k ≤ 1 := pow_le_one₀ (le_of_lt hε.1) (le_of_lt hε.2)
    have hc : |cCoeff n k| = (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) := by
      unfold cCoeff
      rw [if_pos (Finset.mem_Icc.mp hk), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hc]
    calc ε ^ k * (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) * |psi n x|
        ≤ 1 * (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) * hAmp n := by
          have h1 : ε ^ k * (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) ≤
              1 * (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) :=
            mul_le_mul_of_nonneg_right hεk (Nat.cast_nonneg _)
          exact mul_le_mul h1 (abs_psi_le n x) (abs_nonneg _) (by positivity)
      _ = (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) * hAmp n := by ring
  have hsum_ch :
      ∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2),
        (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) = (2 : ℝ) ^ ((n + 1) ^ 2) := by
    have hnat :
        ∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2),
          Nat.choose ((n + 1) ^ 2) (k - (n + 1)) = 2 ^ ((n + 1) ^ 2) := by
      rw [← Nat.sum_range_choose ((n + 1) ^ 2)]
      refine Finset.sum_bij (fun k _ => k - (n + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    exact_mod_cast hnat
  calc ∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2), |ε ^ k * cCoeff n k * psi n x|
      ≤ ∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2),
          (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ) * hAmp n := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2),
          (Nat.choose ((n + 1) ^ 2) (k - (n + 1)) : ℝ)) * hAmp n := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ ((n + 1) ^ 2) * (1 / 4 : ℝ) ^ ((n + 1) ^ 2) := by rw [hsum_ch]; rfl
    _ = (1 / 2 : ℝ) ^ ((n + 1) ^ 2) := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

private theorem tsum_gFun_eq_sFun {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    (∑' k : ℕ, ε ^ k * gFun k x) = sFun ε x := by
  let a : ℕ × ℕ → ℝ := fun p => ε ^ p.2 * cCoeff p.1 p.2 * psi p.1 x
  have hrow_supp : ∀ n k, k ∉ Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2) → a (n, k) = 0 := by
    intro n k hk
    change ε ^ k * cCoeff n k * psi n x = 0
    unfold cCoeff
    rw [if_neg (by simpa [Finset.mem_Icc] using hk)]
    ring
  have hcol_supp : ∀ k n, n ∉ Finset.range k → a (n, k) = 0 := by
    intro k n hn
    change ε ^ k * cCoeff n k * psi n x = 0
    unfold cCoeff
    rw [Finset.mem_range] at hn
    rw [if_neg (by omega)]
    ring
  have hrow_summable : ∀ n, Summable (fun k => ‖a (n, k)‖) := fun n =>
    summable_of_ne_finset_zero (s := Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2)) fun k hk => by
      rw [hrow_supp n k hk, norm_zero]
  have hrow_bound : ∀ n, ∑' k, ‖a (n, k)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    rw [tsum_eq_sum (s := Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2))]
    · simpa [Real.norm_eq_abs, a] using summable_row_norm n ε hε x
    · intro k hk
      rw [hrow_supp n k hk, norm_zero]
  have hsum_rows : Summable (fun n => ∑' k, ‖a (n, k)‖) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) hrow_bound
      ((summable_geometric_two).comp_injective Nat.succ_injective)
  have habs : Summable (fun p : ℕ × ℕ => ‖a p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow_summable, hsum_rows⟩
  have hsumm : Summable a := habs.of_norm
  have h1 : ∀ k, ε ^ k * gFun k x = ∑' n, a (n, k) := by
    intro k
    rw [tsum_eq_sum (s := Finset.range k) (fun n hn => hcol_supp k n hn)]
    unfold gFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change ε ^ k * (cCoeff n k * psi n x) = ε ^ k * cCoeff n k * psi n x
    ring
  have h2 : ∀ n, ∑' k, a (n, k) = F n ε * psi n x := by
    intro n
    rw [tsum_eq_sum (s := Finset.Icc (n + 1) ((n + 1) + (n + 1) ^ 2)) (fun k hk => hrow_supp n k hk)]
    rw [F_eq_sum_cCoeff n ε, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ε ^ k * cCoeff n k * psi n x = cCoeff n k * ε ^ k * psi n x
    ring
  simp_rw [h1]
  calc (∑' k : ℕ, ∑' n : ℕ, a (n, k))
      = ∑' n : ℕ, ∑' k : ℕ, a (n, k) :=
        Summable.tsum_comm' (f := fun n k => a (n, k)) hsumm
          (fun n => (hrow_summable n).of_norm)
          (fun k => summable_of_ne_finset_zero (s := Finset.range k) (hcol_supp k))
    _ = sFun ε x := by
        simp_rw [h2]
        rfl

private theorem tendstoUniformlyOn_sFun {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), ε ^ k * gFun k x)
      (sFun ε) atTop (Icc 0 1) := by
  have hsum_geom : Summable (fun k : ℕ => ε ^ k) :=
    summable_geometric_of_lt_one (le_of_lt hε.1) hε.2
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have htail : ∀ (i : ℕ) (x : ℝ),
      |sFun ε x - ∑ k ∈ Finset.range (i + 1), ε ^ k * gFun k x| ≤ ε ^ (i + 1) / (1 - ε) := by
    intro i x
    rw [← tsum_gFun_eq_sFun hε x]
    have hsumm_x : Summable (fun k : ℕ => ε ^ k * gFun k x) := by
      refine Summable.of_norm_bounded hsum_geom fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hε.1 k)]
      exact mul_le_of_le_one_right (le_of_lt (pow_pos hε.1 k)) (abs_gFun_le_one k x)
    have hsplit := hsumm_x.sum_add_tsum_nat_add (i + 1)
    have hsub : (∑' k : ℕ, ε ^ k * gFun k x) - ∑ k ∈ Finset.range (i + 1), ε ^ k * gFun k x =
        ∑' k : ℕ, ε ^ (k + (i + 1)) * gFun (k + (i + 1)) x := by
      linarith
    rw [hsub]
    have hshift_geom : Summable (fun k : ℕ => ε ^ (k + (i + 1))) :=
      hsum_geom.comp_injective (add_left_injective (i + 1))
    have hnorm_le : ∀ k : ℕ, ‖ε ^ (k + (i + 1)) * gFun (k + (i + 1)) x‖ ≤ ε ^ (k + (i + 1)) := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hε.1 _)]
      exact mul_le_of_le_one_right (le_of_lt (pow_pos hε.1 _)) (abs_gFun_le_one _ x)
    have hsumm_norm : Summable (fun k : ℕ => ‖ε ^ (k + (i + 1)) * gFun (k + (i + 1)) x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hshift_geom
    calc |∑' k : ℕ, ε ^ (k + (i + 1)) * gFun (k + (i + 1)) x|
        = ‖∑' k : ℕ, ε ^ (k + (i + 1)) * gFun (k + (i + 1)) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖ε ^ (k + (i + 1)) * gFun (k + (i + 1)) x‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' k : ℕ, ε ^ (k + (i + 1)) :=
          hsumm_norm.tsum_le_tsum hnorm_le hshift_geom
      _ = ∑' k : ℕ, ε ^ (i + 1) * ε ^ k := by
          congr 1; ext k; rw [pow_add, mul_comm]
      _ = ε ^ (i + 1) * ∑' k : ℕ, ε ^ k := tsum_mul_left
      _ = ε ^ (i + 1) * (1 - ε)⁻¹ := by
          rw [tsum_geometric_of_lt_one (le_of_lt hε.1) hε.2]
      _ = ε ^ (i + 1) / (1 - ε) := by rw [div_eq_mul_inv]
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have htend_tail : Tendsto (fun i : ℕ => ε ^ (i + 1) / (1 - ε)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i : ℕ => ε ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hε.1) hε.2
    have h1 := (h0.comp (tendsto_add_atTop_nat 1)).div_const (1 - ε)
    rw [zero_div] at h1
    exact h1.congr fun _ => rfl
  have hev := (tendsto_order.mp htend_tail).2 η hη
  filter_upwards [hev] with i hi x _
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (htail i x) hi

private theorem Mslope_le (n : ℕ) :
    Mslope n ≤ (((n + 2 : ℕ) : ℝ) * Real.exp 1) ^ (n + 1) := by
  unfold Mslope F
  set d : ℕ := n + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hsub : (1 : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) = (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    field_simp
    ring
  have hinv_eq :
      ((1 / ((d + 1 : ℕ) : ℝ)) ^ d * (1 - 1 / ((d + 1 : ℕ) : ℝ)) ^ (d ^ 2))⁻¹ =
        ((d + 1 : ℕ) : ℝ) ^ d * (1 + 1 / (d : ℝ)) ^ (d ^ 2) := by
    rw [hsub, mul_inv, ← inv_pow, ← inv_pow]
    have h1 : (1 / ((d + 1 : ℕ) : ℝ))⁻¹ = ((d + 1 : ℕ) : ℝ) := by field_simp
    have h2 : ((d : ℝ) / ((d + 1 : ℕ) : ℝ))⁻¹ = 1 + 1 / (d : ℝ) := by
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp
    rw [h1, h2]
  rw [show n + 2 = d + 1 by omega, hinv_eq]
  have hexp1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (d : ℝ))
  have hexp2 : (1 + 1 / (d : ℝ)) ^ (d ^ 2) ≤ (Real.exp 1) ^ d := by
    calc (1 + 1 / (d : ℝ)) ^ (d ^ 2)
        ≤ (Real.exp (1 / (d : ℝ))) ^ (d ^ 2) := pow_le_pow_left₀ (by positivity) hexp1 (d ^ 2)
      _ = Real.exp ((d ^ 2 : ℕ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((d : ℕ) * (1 : ℝ)) := by
          congr 1
          push_cast
          field_simp
      _ = (Real.exp 1) ^ d := Real.exp_nat_mul 1 d
  calc ((d + 1 : ℕ) : ℝ) ^ d * (1 + 1 / (d : ℝ)) ^ (d ^ 2)
      ≤ ((d + 1 : ℕ) : ℝ) ^ d * (Real.exp 1) ^ d :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = (((d + 1 : ℕ) : ℝ) * Real.exp 1) ^ d := (mul_pow _ _ _).symm

private theorem summable_F_mul_Mslope {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ => F n ε * Mslope n) := by
  have hbound : ∀ n : ℕ, F n ε * Mslope n ≤
      ((((n + 2 : ℕ) : ℝ) * Real.exp 1 * ε) * (1 - ε) ^ (n + 1)) ^ (n + 1) := by
    intro n
    have hM := Mslope_le n
    have hF_nonneg : 0 ≤ F n ε := le_of_lt (F_pos hε)
    calc F n ε * Mslope n
        ≤ F n ε * (((n + 2 : ℕ) : ℝ) * Real.exp 1) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hM hF_nonneg
      _ = ε ^ (n + 1) * ((1 - ε) ^ (n + 1)) ^ (n + 1) *
            (((n + 2 : ℕ) : ℝ) * Real.exp 1) ^ (n + 1) := by
          unfold F
          rw [sq, pow_mul]
      _ = ((((n + 2 : ℕ) : ℝ) * Real.exp 1 * ε) * (1 - ε) ^ (n + 1)) ^ (n + 1) := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
  set r : ℝ := 1 - ε
  have hr0 : 0 < r := sub_pos.mpr hε.2
  have hr1 : r < 1 := by linarith [hε.1]
  have htend0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * r ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 (le_of_lt hr0) hr1
    have h2 : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr0) hr1
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) * r ^ n + 2 * r ^ n) * r) atTop (𝓝 ((0 + 2 * 0) * r)) :=
      ((h1.add (h2.const_mul 2)).mul_const r)
    simp only [mul_zero, add_zero, zero_mul] at h3
    refine h3.congr fun n => ?_
    rw [pow_succ]
    ring
  have htend : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * Real.exp 1 * ε) * r ^ (n + 1))
      atTop (𝓝 0) := by
    have h4 := htend0.const_mul (Real.exp 1 * ε)
    simp only [mul_zero] at h4
    refine h4.congr fun n => ?_
    push_cast
    ring
  have hev : ∀ᶠ n : ℕ in atTop,
      (((n + 2 : ℕ) : ℝ) * Real.exp 1 * ε) * r ^ (n + 1) < 1 / 2 :=
    (tendsto_order.mp htend).2 (1 / 2) (by norm_num)
  have hsum_half : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two).comp_injective Nat.succ_injective
  refine Summable.of_norm_bounded_eventually_nat hsum_half ?_
  filter_upwards [hev] with n hn
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (F_pos hε) (Mslope_pos n))]
  refine le_trans (hbound n) ?_
  have hε0 : 0 < ε := hε.1
  exact pow_le_pow_left₀ (by positivity) (le_of_lt hn) (n + 1)

private theorem hasDerivAt_sFun {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (sFun ε)
      (∑' n : ℕ, F n ε * Mslope n * Real.cos (freq n * (x - 1 / 2))) x := by
  have hterm_deriv : ∀ n : ℕ, ∀ y : ℝ,
      HasDerivAt (fun z => F n ε * psi n z)
        (F n ε * Mslope n * Real.cos (freq n * (y - 1 / 2))) y := by
    intro n y
    have hlin : HasDerivAt (fun z : ℝ => freq n * (z - 1 / 2)) (freq n) y := by
      simpa using ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).const_mul (freq n)
    have hsin : HasDerivAt (fun z : ℝ => Real.sin (freq n * (z - 1 / 2)))
        (Real.cos (freq n * (y - 1 / 2)) * freq n) y :=
      (Real.hasDerivAt_sin _).comp y hlin
    have hmul := hsin.const_mul (F n ε * hAmp n)
    have hfun_eq : (fun z => F n ε * hAmp n * Real.sin (freq n * (z - 1 / 2))) =
        (fun z => F n ε * psi n z) := by
      ext z; unfold psi; ring
    have hval_eq : F n ε * hAmp n * (Real.cos (freq n * (y - 1 / 2)) * freq n) =
        F n ε * Mslope n * Real.cos (freq n * (y - 1 / 2)) := by
      unfold freq
      have hpos : hAmp n ≠ 0 := ne_of_gt (hAmp_pos n)
      field_simp
    rw [hfun_eq, hval_eq] at hmul
    exact hmul
  have hbound : ∀ n : ℕ, ∀ y : ℝ,
      ‖F n ε * Mslope n * Real.cos (freq n * (y - 1 / 2))‖ ≤ F n ε * Mslope n := by
    intro n y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (F_pos hε) (Mslope_pos n))]
    exact mul_le_of_le_one_right (le_of_lt (mul_pos (F_pos hε) (Mslope_pos n)))
      (Real.abs_cos_le_one _)
  have hsum0 : Summable (fun n : ℕ => F n ε * psi n 0) := by
    refine Summable.of_norm_bounded ((summable_geometric_two).comp_injective Nat.succ_injective)
      fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (F_pos hε)]
    have hF1 : F n ε ≤ 1 := by
      unfold F
      exact mul_le_one₀ (pow_le_one₀ (le_of_lt hε.1) (le_of_lt hε.2))
        (pow_nonneg (le_of_lt (sub_pos.mpr hε.2)) _)
        (pow_le_one₀ (le_of_lt (sub_pos.mpr hε.2)) (by linarith [hε.1]))
    have hA : hAmp n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      unfold hAmp
      have h1 : (1 / 4 : ℝ) ^ ((n + 1) ^ 2) ≤ (1 / 2 : ℝ) ^ ((n + 1) ^ 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact le_trans h1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
    calc F n ε * |psi n 0| ≤ 1 * hAmp n := mul_le_mul hF1 (abs_psi_le n 0) (abs_nonneg _) zero_le_one
      _ = hAmp n := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := hA
  exact hasDerivAt_tsum_of_isPreconnected (summable_F_mul_Mslope hε)
    isOpen_univ isPreconnected_univ (fun n y _ => hterm_deriv n y)
    (fun n y _ => hbound n y) (Set.mem_univ 0) hsum0 (Set.mem_univ x)

private theorem contDiffOn_sFun {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 1 (sFun ε) (Icc 0 1) := by
  have hdiff : Differentiable ℝ (sFun ε) := fun x => (hasDerivAt_sFun hε x).differentiableAt
  have hderiv_eq : deriv (sFun ε) =
      fun x => ∑' n : ℕ, F n ε * Mslope n * Real.cos (freq n * (x - 1 / 2)) :=
    funext fun x => (hasDerivAt_sFun hε x).deriv
  have hcont : Continuous (deriv (sFun ε)) := by
    rw [hderiv_eq]
    refine continuous_tsum ?_ (summable_F_mul_Mslope hε) ?_
    · intro n
      exact continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    · intro n x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (F_pos hε) (Mslope_pos n))]
      exact mul_le_of_le_one_right (le_of_lt (mul_pos (F_pos hε) (Mslope_pos n)))
        (Real.abs_cos_le_one _)
  exact (contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩).contDiffOn

private theorem derivWithin_sFun_half {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    derivWithin (sFun ε) (Icc 0 1) (1 / 2) = ∑' n : ℕ, F n ε * Mslope n := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) (1 / 2) :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) (1 / 2) hmem
  have hd := (hasDerivAt_sFun hε (1 / 2)).hasDerivWithinAt (s := Icc 0 1)
  rw [hd.derivWithin huniq]
  simp only [sub_self, mul_zero, Real.cos_zero, mul_one]

private theorem part2 :
    ∃ (g : ℕ → ℝ → ℝ) (c : ℝ) (s : ℝ → ℝ → ℝ),
      (∀ k, ContDiffOn ℝ 1 (g k) (Icc 0 1)) ∧ 0 < c ∧
      (∀ ε ∈ Ioo 0 c,
        TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), ε ^ k * g k x)
          (s ε) atTop (Icc 0 1) ∧ ContDiffOn ℝ 1 (s ε) (Icc 0 1)) ∧
      ¬ TendstoUniformlyOn (fun ε => derivWithin (s ε) (Icc 0 1))
          (derivWithin (g 0) (Icc 0 1)) (nhdsWithin 0 (Ioi 0)) (Icc 0 1) := by
  refine ⟨gFun, 1, sFun, ?_, by norm_num, ?_, ?_⟩
  · intro k
    have hc : ContDiff ℝ 1 (gFun k) := by
      unfold gFun
      refine ContDiff.sum fun n _ => ?_
      unfold psi
      exact contDiff_const.mul (contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    exact hc.contDiffOn
  · intro ε hε
    exact ⟨tendstoUniformlyOn_sFun hε, contDiffOn_sFun hε⟩
  · intro hu
    rw [Metric.tendstoUniformlyOn_iff] at hu
    have hev := hu (1 / 2) (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ (by norm_num : (0 : ℝ) < 1))
    set ε : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
    have hε_Ioo : ε ∈ Ioo (0 : ℝ) 1 := inv_succ_mem_Ioo m
    have hε_lt : ε < δ := by
      have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        exact_mod_cast (show m + 1 < m + 2 by omega)
      have h2 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < min δ 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hm
      exact lt_of_lt_of_le (lt_trans h1 h2) (min_le_left _ _)
    have hdist_lt : dist ε (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_Ioo.1]
      exact hε_lt
    have hdist := hball hdist_lt hε_Ioo.1 (1 / 2) ⟨by norm_num, by norm_num⟩
    have hg0 : derivWithin (gFun 0) (Icc 0 1) (1 / 2) = 0 := by
      have hzero : gFun 0 = fun _ => 0 := by ext x; simp [gFun]
      rw [hzero]
      exact (hasDerivWithinAt_const (1 / 2 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) (1 / 2) ⟨by norm_num, by norm_num⟩)
    have hs_ge : 1 ≤ derivWithin (sFun ε) (Icc 0 1) (1 / 2) := by
      rw [derivWithin_sFun_half hε_Ioo]
      have hterm : F m ε * Mslope m = 1 := by
        unfold Mslope
        exact mul_inv_cancel₀ (ne_of_gt (F_pos hε_Ioo))
      rw [← hterm]
      exact (summable_F_mul_Mslope hε_Ioo).le_tsum m fun j _ =>
        le_of_lt (mul_pos (F_pos hε_Ioo) (Mslope_pos j))
    rw [hg0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hdist
    linarith

end OMA.P324095C2

theorem OMA.solution : type_of% @OMA.S_mo_324095_c2.main :=
  ⟨OMA.P324095C2.part1, OMA.P324095C2.part2⟩
