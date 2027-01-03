import OMAStatements.S_mo_71632_c2
import Mathlib

/-!
# Proof for `mo-71632-c2`: Boundary behavior of a holomorphic function on D (Questions A and B)

Credit: @pankajarm (corrected edition and proof of Questions A and B); extending parent statement
`mo-71632` (PR #94129, blob `82eb4a5bee4c`) and first and sole proof on upstream `main`
(PR #94153, blob `4f1672b7e862`) by `@xor2k`.

We construct a single lacunary power series `F(z) = ∑' n, c_n * z^(k_n)` converging locally
uniformly on the open unit disc `Metric.ball 0 1`, such that on every annulus
`a n ≤ ‖z‖ ≤ b n` (with `a n = 1 - 2^-(n+1)` and `b n = 1 - (3/4) * 2^-(n+1)`),
`‖F z‖ ≥ 2^(2*n+8) = 1 / ρ_n^2`, where `ρ_n = (b n - a n) / 2`.
This single holomorphic function simultaneously witnesses Question A (along `x n = a n * q`)
and Question B for every `1 ≤ p ≤ ∞` (via pairwise disjoint open balls
`B_n = Metric.ball ((a n + b n)/2 * q) ρ_n ⊆ U ∩ Metric.ball 0 1` of area `π * ρ_n^2`).
-/

namespace OMA_mo_71632_c2_Proof

open Filter Topology MeasureTheory

private noncomputable def aRad (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)
private noncomputable def bRad (n : ℕ) : ℝ := 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
private noncomputable def rPrev (n : ℕ) : ℝ := if n = 0 then 0 else bRad (n - 1)

private lemma aRad_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ aRad n := by
  unfold aRad
  have h : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith [pow_one (1 / 2 : ℝ)]

private lemma aRad_pos (n : ℕ) : 0 < aRad n := by
  linarith [aRad_ge_half n]

private lemma aRad_lt_bRad (n : ℕ) : aRad n < bRad n := by
  unfold aRad bRad
  have h : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

private lemma bRad_lt_one (n : ℕ) : bRad n < 1 := by
  unfold bRad
  have h : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

private lemma bRad_lt_aRad_succ (n : ℕ) : bRad n < aRad (n + 1) := by
  unfold aRad bRad
  have hpow : (1 / 2 : ℝ) ^ (n + 1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; ring
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

private lemma bRad_mono : Monotone bRad := by
  intro m n hmn
  unfold bRad
  have h : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma rPrev_nonneg (n : ℕ) : 0 ≤ rPrev n := by
  unfold rPrev
  split_ifs with h
  · exact le_rfl
  · linarith [aRad_pos (n - 1), aRad_lt_bRad (n - 1)]

private lemma rPrev_lt_aRad (n : ℕ) : rPrev n < aRad n := by
  unfold rPrev
  split_ifs with h
  · exact aRad_pos n
  · have h1 : n - 1 + 1 = n := by omega
    simpa [h1] using bRad_lt_aRad_succ (n - 1)

private lemma bRad_le_rPrev_of_lt {m n : ℕ} (h : m < n) : bRad m ≤ rPrev n := by
  unfold rPrev
  rw [if_neg (by omega)]
  exact bRad_mono (by omega)

private lemma exists_exp_bound (n : ℕ) (B : ℝ) :
    ∃ k : ℕ, B * (rPrev n / aRad n) ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hq0 : 0 ≤ rPrev n / aRad n := div_nonneg (rPrev_nonneg n) (le_of_lt (aRad_pos n))
  have hq1 : rPrev n / aRad n < 1 := (div_lt_one (aRad_pos n)).mpr (rPrev_lt_aRad n)
  have ht : Tendsto (fun k : ℕ => B * (rPrev n / aRad n) ^ k) atTop (𝓝 (B * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  rw [mul_zero] at ht
  have hev := (tendsto_order.mp ht).2 ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
  exact ⟨k, le_of_lt (hk k le_rfl)⟩

private noncomputable def chooseExp (n : ℕ) (B : ℝ) : ℕ :=
  Classical.choose (exists_exp_bound n B)

private lemma chooseExp_spec (n : ℕ) (B : ℝ) :
    B * (rPrev n / aRad n) ^ (chooseExp n B) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  Classical.choose_spec (exists_exp_bound n B)

/-- Structural recursion building `(S_n, c_n, k_n)` where `S_n = ∑_{j < n} c_j`. -/
private noncomputable def state : ℕ → ℝ × ℝ × ℕ
  | 0 =>
    let B : ℝ := max ((2 : ℝ) ^ 9) 4
    let k : ℕ := chooseExp 0 B
    (0, B / (aRad 0) ^ k, k)
  | n + 1 =>
    let prev := state n
    let S : ℝ := prev.1 + prev.2.1
    let B : ℝ := max ((2 : ℝ) ^ (2 * (n + 1) + 9)) (4 * S + 4)
    let k : ℕ := chooseExp (n + 1) B
    (S, B / (aRad (n + 1)) ^ k, k)

private noncomputable def sVal (n : ℕ) : ℝ := (state n).1
private noncomputable def cVal (n : ℕ) : ℝ := (state n).2.1
private noncomputable def kVal (n : ℕ) : ℕ := (state n).2.2
private noncomputable def bVal (n : ℕ) : ℝ := max ((2 : ℝ) ^ (2 * n + 9)) (4 * sVal n + 4)

private lemma sVal_eq_sum (n : ℕ) : sVal n = ∑ j ∈ Finset.range n, cVal j := by
  induction n with
  | zero => simp [sVal, state]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma kVal_eq (n : ℕ) : kVal n = chooseExp n (bVal n) := by
  cases n with
  | zero => simp [kVal, bVal, sVal, state]
  | succ n => rfl

private lemma cVal_eq (n : ℕ) : cVal n = bVal n / (aRad n) ^ (kVal n) := by
  cases n with
  | zero => simp [cVal, kVal, bVal, sVal, state]
  | succ n => rfl

private lemma bVal_ge_pow (n : ℕ) : (2 : ℝ) ^ (2 * n + 9) ≤ bVal n :=
  le_max_left _ _

private lemma bVal_ge_lin (n : ℕ) : 4 * sVal n + 4 ≤ bVal n :=
  le_max_right _ _

private lemma bVal_pos (n : ℕ) : 0 < bVal n :=
  lt_of_lt_of_le (by positivity) (bVal_ge_pow n)

private lemma cVal_pos (n : ℕ) : 0 < cVal n := by
  rw [cVal_eq]
  exact div_pos (bVal_pos n) (pow_pos (aRad_pos n) _)

private lemma sVal_nonneg (n : ℕ) : 0 ≤ sVal n := by
  rw [sVal_eq_sum]
  exact Finset.sum_nonneg fun j _ => le_of_lt (cVal_pos j)

private lemma term_le_half_pow {n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ rPrev n) :
    ‖(cVal n : ℂ) * z ^ (kVal n)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cVal_pos n), norm_pow, cVal_eq]
  have ha : 0 < (aRad n) ^ (kVal n) := pow_pos (aRad_pos n) _
  calc bVal n / (aRad n) ^ (kVal n) * ‖z‖ ^ (kVal n)
      ≤ bVal n / (aRad n) ^ (kVal n) * (rPrev n) ^ (kVal n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _)
          (le_of_lt (div_pos (bVal_pos n) ha))
    _ = bVal n * (rPrev n / aRad n) ^ (kVal n) := by
        rw [div_pow]; ring
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        rw [kVal_eq]; exact chooseExp_spec n (bVal n)

private noncomputable def F (z : ℂ) : ℂ := ∑' n : ℕ, (cVal n : ℂ) * z ^ (kVal n)

private lemma summable_F_on_ball {r : ℝ} (hr : r < 1) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ r → ‖(cVal n : ℂ) * z ^ (kVal n)‖ ≤ M n := by
  have ht : Tendsto bRad atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) atTop
        (𝓝 (1 - (3 / 4 : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
    rw [mul_zero, sub_zero] at h2
    exact h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).1 r hr)
  have hrN : r ≤ bRad N := le_of_lt (hN N le_rfl)
  let M : ℕ → ℝ := fun n => if n ≤ N then cVal n else (1 / 2 : ℝ) ^ (n + 1)
  have hsum_half : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (add_left_injective 1)
  have hsumM : Summable M := by
    rw [← summable_nat_add_iff (N + 1)]
    refine (hsum_half.comp_injective (add_left_injective (N + 1))).congr fun k => ?_
    simp only [M, Function.comp_apply]
    rw [if_neg (by omega)]
  refine ⟨M, hsumM, fun n z hz => ?_⟩
  dsimp only [M]
  split_ifs with hn
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cVal_pos n), norm_pow]
    have hz1 : ‖z‖ ≤ 1 := le_trans hz (le_of_lt hr)
    calc cVal n * ‖z‖ ^ (kVal n) ≤ cVal n * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz1) (le_of_lt (cVal_pos n))
      _ = cVal n := mul_one _
  · exact term_le_half_pow (le_trans hz (le_trans hrN (bRad_le_rPrev_of_lt (by omega))))

private lemma summable_F {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (cVal n : ℂ) * z ^ (kVal n)) := by
  obtain ⟨M, hM, hbd⟩ := summable_F_on_ball hz
  exact Summable.of_norm_bounded hM fun n => hbd n z le_rfl

private lemma differentiableOn_F : DifferentiableOn ℂ F (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r : ℝ := (‖z‖ + 1) / 2
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith
  obtain ⟨M, hM, hbd⟩ := summable_F_on_ball hr1
  have hd : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hM
      (fun n => (differentiable_const _ |>.mul (differentiable_pow _)).differentiableOn)
      Metric.isOpen_ball ?_
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hbd n w (le_of_lt hw)
  have hmem : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hzr
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

/-- Lower bound on `‖F z‖` on every full annulus `aRad n ≤ ‖z‖ ≤ bRad n`. -/
private lemma norm_F_ge_on_annulus (n : ℕ) {z : ℂ} (hlo : aRad n ≤ ‖z‖) (hhi : ‖z‖ ≤ bRad n) :
    (2 : ℝ) ^ (2 * n + 8) ≤ ‖F z‖ := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hhi (bRad_lt_one n)
  let g : ℕ → ℂ := fun m => (cVal m : ℂ) * z ^ (kVal m)
  have hsum : Summable g := summable_F hz1
  have hsplit : F z = (∑ j ∈ Finset.range n, g j) + g n + ∑' m : ℕ, g (m + (n + 1)) := by
    unfold F
    rw [← Summable.sum_add_tsum_nat_add (n + 1) hsum, Finset.sum_range_succ]
  -- Main term g n
  have hmain : bVal n ≤ ‖g n‖ := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cVal_pos n), norm_pow, cVal_eq]
    have ha : (aRad n) ^ (kVal n) ≤ ‖z‖ ^ (kVal n) :=
      pow_le_pow_left₀ (le_of_lt (aRad_pos n)) hlo _
    have hmul := mul_le_mul_of_nonneg_left ha
      (le_of_lt (div_pos (bVal_pos n) (pow_pos (aRad_pos n) (kVal n))))
    have hcancel : bVal n / (aRad n) ^ (kVal n) * (aRad n) ^ (kVal n) = bVal n :=
      div_mul_cancel₀ _ (ne_of_gt (pow_pos (aRad_pos n) _))
    linarith
  -- Earlier terms j < n
  have hhead : ‖∑ j ∈ Finset.range n, g j‖ ≤ sVal n := by
    calc ‖∑ j ∈ Finset.range n, g j‖
        ≤ ∑ j ∈ Finset.range n, ‖g j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n, cVal j := Finset.sum_le_sum fun j _ => by
          dsimp only [g]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cVal_pos j), norm_pow]
          calc cVal j * ‖z‖ ^ (kVal j) ≤ cVal j * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) (le_of_lt hz1))
                  (le_of_lt (cVal_pos j))
            _ = cVal j := mul_one _
      _ = sVal n := (sVal_eq_sum n).symm
  -- Later terms m + (n + 1)
  have htail_le : ∀ m : ℕ, ‖g (m + (n + 1))‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    have hz_prev : ‖z‖ ≤ rPrev (m + (n + 1)) :=
      le_trans hhi (bRad_le_rPrev_of_lt (by omega))
    calc ‖g (m + (n + 1))‖ ≤ (1 / 2 : ℝ) ^ (m + (n + 1) + 1) := term_le_half_pow hz_prev
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (add_left_injective 1)
  have htail_sum_norm : Summable (fun m : ℕ => ‖g (m + (n + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_le hgeom
  have hgeom_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
    have h1 : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) = fun m => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      funext m; rw [pow_succ]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have htail : ‖∑' m : ℕ, g (m + (n + 1))‖ ≤ 1 := by
    calc ‖∑' m : ℕ, g (m + (n + 1))‖
        ≤ ∑' m : ℕ, ‖g (m + (n + 1))‖ := norm_tsum_le_tsum_norm htail_sum_norm
      _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := Summable.tsum_le_tsum htail_le htail_sum_norm hgeom
      _ = 1 := hgeom_val
  -- Combine via triangle inequality
  have htri : ‖g n‖ ≤ ‖F z‖ + ‖∑ j ∈ Finset.range n, g j‖ + ‖∑' m : ℕ, g (m + (n + 1))‖ := by
    have heq : g n = F z - (∑ j ∈ Finset.range n, g j) - ∑' m : ℕ, g (m + (n + 1)) := by
      rw [hsplit]; ring
    rw [heq]
    calc ‖F z - (∑ j ∈ Finset.range n, g j) - ∑' m : ℕ, g (m + (n + 1))‖
        ≤ ‖F z - (∑ j ∈ Finset.range n, g j)‖ + ‖∑' m : ℕ, g (m + (n + 1))‖ := norm_sub_le _ _
      _ ≤ (‖F z‖ + ‖∑ j ∈ Finset.range n, g j‖) + ‖∑' m : ℕ, g (m + (n + 1))‖ := by
          gcongr; exact norm_sub_le _ _
  have hB1 := bVal_ge_pow n
  have hB2 := bVal_ge_lin n
  have hS0 := sVal_nonneg n
  have hpow2 : (2 : ℝ) ^ (2 * n + 9) = 2 * (2 : ℝ) ^ (2 * n + 8) := by
    rw [show 2 * n + 9 = (2 * n + 8) + 1 by omega, pow_succ]; ring
  linarith

/-- Question A witness for `F`. -/
private lemma questionA_F (q : ℂ) (hq : ‖q‖ = 1) :
    ∃ x : ℕ → ℂ, (∀ n, x n ∈ Metric.ball (0 : ℂ) 1) ∧ Tendsto x atTop (𝓝 q) ∧
      Tendsto (fun n => ‖F (x n)‖) atTop atTop := by
  refine ⟨fun n => (aRad n : ℂ) * q, fun n => ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, hq, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (aRad_pos n)]
    exact lt_trans (aRad_lt_bRad n) (bRad_lt_one n)
  · have ha_lim : Tendsto (fun n : ℕ => (aRad n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have h2 : Tendsto aRad atTop (𝓝 1) := by
        have h2' : Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h1
        rw [sub_zero] at h2'
        exact h2'
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).comp h2
    simpa [one_mul] using ha_lim.mul tendsto_const_nhds
  · refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 8) by
        have h1 : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
        have h2 : 2 ^ n ≤ 2 ^ (2 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast le_trans h1 h2) tendsto_natCast_atTop_atTop)
    have hnorm : ‖(aRad n : ℂ) * q‖ = aRad n := by
      rw [norm_mul, hq, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aRad_pos n)]
    exact norm_F_ge_on_annulus n (le_of_eq hnorm.symm) (by rw [hnorm]; exact le_of_lt (aRad_lt_bRad n))

/-- Question B witness for `F`: for every `1 ≤ p ≤ ∞`, `q ∈ S^1`, and `U ∈ 𝓝 q`,
`F ∉ L^p(U ∩ D)`. -/
private lemma questionB_F (p : ENNReal) (hp : 1 ≤ p) (q : ℂ) (hq : ‖q‖ = 1)
    (U : Set ℂ) (hU : U ∈ 𝓝 q) :
    ¬ MemLp F p (volume.restrict (U ∩ Metric.ball (0 : ℂ) 1)) := by
  intro hmem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  have ht_half : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht_half).2 δ hδ_pos)
  let rMid : ℕ → ℝ := fun n => (aRad n + bRad n) / 2
  let ρ : ℕ → ℝ := fun n => (bRad n - aRad n) / 2
  let Bball : ℕ → Set ℂ := fun n => Metric.ball ((rMid n : ℂ) * q) (ρ n)
  have hρ_eq : ∀ n : ℕ, ρ n = (1 / 2 : ℝ) ^ (n + 4) := by
    intro n
    dsimp only [ρ, aRad, bRad]
    rw [show n + 4 = (n + 1) + 3 by omega, pow_add]
    norm_num; ring
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n => by rw [hρ_eq]; positivity
  have hrMid_pos : ∀ n : ℕ, 0 < rMid n := fun n => by
    dsimp only [rMid]; linarith [aRad_pos n, aRad_lt_bRad n]
  have hball_ann : ∀ n : ℕ, ∀ z ∈ Bball n, aRad n < ‖z‖ ∧ ‖z‖ < bRad n := by
    intro n z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hcenter : ‖(rMid n : ℂ) * q‖ = rMid n := by
      rw [norm_mul, hq, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrMid_pos n)]
    have h1 : ‖(rMid n : ℂ) * q‖ - ‖z‖ ≤ ‖z - (rMid n : ℂ) * q‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h2 : ‖z‖ - ‖(rMid n : ℂ) * q‖ ≤ ‖z - (rMid n : ℂ) * q‖ := norm_sub_norm_le _ _
    dsimp only [rMid, ρ] at hz hcenter ⊢
    rw [hcenter] at h1 h2
    constructor <;> linarith
  have hball_sub : ∀ n : ℕ, N₀ ≤ n → Bball n ⊆ U ∩ Metric.ball (0 : ℂ) 1 := by
    intro n hn z hz
    have hann := hball_ann n z hz
    constructor
    · apply hδ_sub
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hcq : ‖(rMid n : ℂ) * q - q‖ = 1 - rMid n := by
        have hsub : (rMid n : ℂ) * q - q = (((rMid n - 1 : ℝ) : ℂ)) * q := by push_cast; ring
        rw [hsub, norm_mul, hq, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by dsimp only [rMid]; linarith [aRad_lt_bRad n, bRad_lt_one n])]
        ring
      have htri : ‖z - q‖ ≤ ‖z - (rMid n : ℂ) * q‖ + ‖(rMid n : ℂ) * q - q‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - (rMid n : ℂ) * q) ((rMid n : ℂ) * q - q)
      have hsum_eq : ρ n + (1 - rMid n) = (1 / 2 : ℝ) ^ (n + 1) := by
        dsimp only [ρ, rMid, aRad]; ring
      have hlt := hN₀ n hn
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_trans hann.2 (bRad_lt_one n)
  have hball_disj : Pairwise (Function.onFun Disjoint Bball) := by
    intro m n hmn
    change Disjoint (Bball m) (Bball n)
    rw [Set.disjoint_left]
    intro z hzm hzn
    have hm := hball_ann m z hzm
    have hn := hball_ann n z hzn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hba : bRad m < aRad n := lt_of_le_of_lt (bRad_le_rPrev_of_lt hlt) (rPrev_lt_aRad n)
      linarith
    · have hba : bRad n < aRad m := lt_of_le_of_lt (bRad_le_rPrev_of_lt hgt) (rPrev_lt_aRad m)
      linarith
  have hball_vol : ∀ n : ℕ, volume (Bball n) = ENNReal.ofReal (ρ n) ^ 2 * ENNReal.ofReal Real.pi := by
    intro n
    rw [show Bball n = Metric.ball ((rMid n : ℂ) * q) (ρ n) from rfl, Complex.volume_ball]
    congr 1
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext
    simp [Real.pi_pos.le]
  let μ : Measure ℂ := volume.restrict (U ∩ Metric.ball (0 : ℂ) 1)
  have hμ_ball : ∀ n : ℕ, N₀ ≤ n → μ (Bball n) = volume (Bball n) := by
    intro n hn
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_left.mpr (hball_sub n hn)]
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hlt : eLpNormEssSup F μ < ⊤ := by
      simpa [eLpNorm_exponent_top] using hmem.eLpNorm_lt_top
    let M : ℝ := (eLpNormEssSup F μ).toReal + 1
    have hM_gt : eLpNormEssSup F μ < ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by dsimp only [M]; linarith)
    obtain ⟨n0, hn0⟩ := exists_nat_gt M
    let n : ℕ := max N₀ n0
    have hnN : N₀ ≤ n := le_max_left _ _
    have hn_ge : M < (2 : ℝ) ^ (2 * n + 8) := by
      have h1 : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N₀ n0
      have h2 : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
      have h3 : 2 ^ n ≤ 2 ^ (2 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 8) := by exact_mod_cast le_trans h2 h3
      linarith
    have hae : ∀ᵐ z ∂μ, ‖F z‖ₑ ≤ eLpNormEssSup F μ := ae_le_eLpNormEssSup
    have hzero : μ {z | ¬ ‖F z‖ₑ ≤ eLpNormEssSup F μ} = 0 := by
      rwa [ae_iff] at hae
    have hsub_bad : Bball n ⊆ {z | ¬ ‖F z‖ₑ ≤ eLpNormEssSup F μ} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, not_le]
      have hann := hball_ann n z hz
      have hFge := norm_F_ge_on_annulus n (le_of_lt hann.1) (le_of_lt hann.2)
      refine lt_of_lt_of_le hM_gt ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_of_lt_of_le hn_ge hFge))
    have hμ0 : μ (Bball n) = 0 := measure_mono_null hsub_bad hzero
    rw [hμ_ball n hnN, hball_vol n] at hμ0
    have hpos1 : (0 : ENNReal) < ENNReal.ofReal (ρ n) ^ 2 := by
      rw [sq]
      exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (hρ_pos n)))
        (ne_of_gt (ENNReal.ofReal_pos.mpr (hρ_pos n)))
    have hpos2 : (0 : ENNReal) < ENNReal.ofReal Real.pi :=
      ENNReal.ofReal_pos.mpr Real.pi_pos
    exact (ne_of_gt (ENNReal.mul_pos (ne_of_gt hpos1) (ne_of_gt hpos2))) hμ0
  · have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    have hp_real_ge : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    have hp_real_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_real_ge
    have hint_lt : (∫⁻ z, ‖F z‖ₑ ^ p.toReal ∂μ) < ⊤ := by
      have hlt := hmem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top] at hlt
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ⊤ hlt
    have hterm_ge : ∀ k : ℕ, (1 : ENNReal) ≤ ∫⁻ z in Bball (N₀ + k), ‖F z‖ₑ ^ p.toReal ∂volume := by
      intro k
      let n := N₀ + k
      have hpt : ∀ z ∈ Bball n, ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 8)) ≤ ‖F z‖ₑ ^ p.toReal := by
        intro z hz
        have hann := hball_ann n z hz
        have hFge := norm_F_ge_on_annulus n (le_of_lt hann.1) (le_of_lt hann.2)
        have hFge1 : (1 : ℝ) ≤ ‖F z‖ :=
          le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hFge
        have hpow_ge : ‖F z‖ ≤ ‖F z‖ ^ p.toReal := by
          simpa using Real.rpow_le_rpow_of_exponent_le hFge1 hp_real_ge
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (F z)) (le_of_lt hp_real_pos)]
        exact ENNReal.ofReal_le_ofReal (le_trans hFge hpow_ge)
      calc (1 : ENNReal)
          ≤ ENNReal.ofReal Real.pi := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three))
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 8)) * (ENNReal.ofReal (ρ n) ^ 2 * ENNReal.ofReal Real.pi) := by
            rw [← ENNReal.ofReal_pow (le_of_lt (hρ_pos n)), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            have hprod : (2 : ℝ) ^ (2 * n + 8) * (ρ n) ^ 2 = 1 := by
              rw [hρ_eq n, ← pow_mul, show (n + 4) * 2 = 2 * n + 8 by omega, one_div_pow]
              field_simp
            rw [hprod, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 8)) * volume (Bball n) := by
            rw [hball_vol n]
        _ = ∫⁻ _z in Bball n, ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 8)) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Bball n, ‖F z‖ₑ ^ p.toReal ∂volume :=
            lintegral_mono_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hpt)
    have hdisj_shift : Pairwise (Function.onFun Disjoint fun k : ℕ => Bball (N₀ + k)) := by
      intro i j hij
      exact hball_disj (by omega)
    have hunion_sub : (⋃ k : ℕ, Bball (N₀ + k)) ⊆ U ∩ Metric.ball (0 : ℂ) 1 :=
      Set.iUnion_subset fun k => hball_sub (N₀ + k) (by omega)
    have hsum_le : (∑' k : ℕ, (1 : ENNReal)) ≤ ∫⁻ z, ‖F z‖ₑ ^ p.toReal ∂μ := by
      calc (∑' k : ℕ, (1 : ENNReal))
          ≤ ∑' k : ℕ, ∫⁻ z in Bball (N₀ + k), ‖F z‖ₑ ^ p.toReal ∂volume :=
            ENNReal.tsum_le_tsum hterm_ge
        _ = ∫⁻ z in ⋃ k : ℕ, Bball (N₀ + k), ‖F z‖ₑ ^ p.toReal ∂volume :=
            (lintegral_iUnion (fun k => Metric.isOpen_ball.measurableSet) hdisj_shift _).symm
        _ ≤ ∫⁻ z in U ∩ Metric.ball (0 : ℂ) 1, ‖F z‖ₑ ^ p.toReal ∂volume :=
            lintegral_mono_set hunion_sub
    have htsum_top : (∑' _k : ℕ, (1 : ENNReal)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [htsum_top] at hsum_le
    exact not_lt_of_ge hsum_le hint_lt

private theorem main_proof : type_of% @OMA.S_mo_71632_c2.main :=
  ⟨⟨F, differentiableOn_F, questionA_F⟩, ⟨F, differentiableOn_F, questionA_F, questionB_F⟩⟩

end OMA_mo_71632_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_71632_c2.main :=
  OMA_mo_71632_c2_Proof.main_proof
