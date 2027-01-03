import OMAStatements.S_mo_437968_c2

/-!
# Proof of MathOverflow 437968: Weak Siegel–Walfisz property (complete edition)

Source: https://mathoverflow.net/questions/437968
Credit: @pankajarm, @YevhenDiachenko0, @CydeWeys

Prior edition credits:
- Parent statement `statements/mo-437968.lean` (PR #96574): @YevhenDiachenko0.
- Parent proof `proofs/mo-437968.lean` (PR #99005): @CydeWeys.
- This completing edition `mo-437968-c2`: @pankajarm.

Live review status of parent `mo-437968`:
- Listed in `content/open_review.json` under `known` (2026-12-01), noting that the parent docstring
  describes the bounded-modulus failure at `q = 3` from the source page.
- Not listed in `content/community_review.json`.

Proof outline:
1. Conjunct 1 (parent theorem): reuses the alternating-block `{0, 1}`-valued construction at
   modulus `3` from `proofs/mo-437968.lean` (PR #99005).
2. Conjunct 2 (genuine `log log x` threshold for `UniformSW`): defines a strictly increasing
   sequence of primes `p k` with `p k ≥ 2 * (k + 2)!`, `p k ≥ 16`, `p (k + 1) ≥ 2 * p k`, and
   scales `X k = 2 ^ ((p k) ^ (k + 1))`. Sets `f n = 2` on `(X k / 2, X k]` when `n ≡ 1 (mod p k)`
   and `f n = 1` elsewhere.
   - For `UniformSW f (fun x => Real.log (Real.log x))` with `g a q = 1 / φ(q)`: intervals with
     `q < p k` satisfy `Nat.Coprime q (p k)`, so the Chinese Remainder Theorem gives discrepancy
     `≤ 1` per interval; intervals with `p k ≤ q ≤ log log x` satisfy `X k ≤ √x`, giving total
     relative error `O((log x)^2 * x^(-1/2)) → 0`.
   - For `¬ UniformSW f (fun x => (Real.log x) ^ C)` for any `C > 0`: for large `k` with
     `1 ≤ C * k`, `p k ≤ (log (X k))^C`, yet the ratio `S f x 1 (p k) / T f x (p k)` is at least
     `1.39 / p k` at `x = X k` and at most `1.23 / p k` at `x = 10 * X k`, contradicting uniform
     convergence for any `g 1 (p k)`.
-/

namespace OMA.P_mo_437968_c2

open Filter Topology Classical OMA.S_mo_437968_c2

namespace Parent

private def b (n : ℕ) : ℕ :=
  if (Nat.log 100 n) % 2 = 0 then
    (if n % 3 = 1 then 1 else 0)
  else
    (if n % 3 = 2 then 1 else 0)

private def f (n : ℕ) : ℂ := (b n : ℂ)

private lemma b_le_one (n : ℕ) : b n ≤ 1 := by
  unfold b
  split_ifs <;> omega

private lemma b_eq_of_block {k n : ℕ} (hn1 : 100 ^ k ≤ n) (hn2 : n < 100 ^ (k + 1)) :
    b n = if n % 3 = (if k % 2 = 0 then 1 else 2) then 1 else 0 := by
  have hpos : n ≠ 0 := by
    have : 1 ≤ 100 ^ k := Nat.one_le_pow k 100 (by norm_num)
    omega
  have hlog : Nat.log 100 n = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hn2)
    · exact Nat.le_log_of_pow_le (by norm_num) hn1
  unfold b
  rw [hlog]
  by_cases hpar : k % 2 = 0
  · simp [hpar]
  · have hpar1 : k % 2 = 1 := by omega
    simp [hpar1]

private lemma S_eq_nat (N a : ℕ) :
    S f (N : ℝ) a 3 =
      ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD 3]), b n : ℕ) : ℂ) := by
  unfold S f
  rw [Nat.floor_natCast, Nat.cast_sum]

private lemma T_eq_S1_add_S2 (N : ℕ) :
    T f (N : ℝ) 3 = S f (N : ℝ) 1 3 + S f (N : ℝ) 2 3 := by
  unfold T S
  rw [Nat.floor_natCast, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hn, hcop⟩
      have hnd : ¬ 3 ∣ n := fun hd => by
        have h1 : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd hd (dvd_refl 3)
        have h2 : Nat.gcd n 3 = 1 := hcop
        omega
      have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · exact Or.inl ⟨hn, by simp [Nat.ModEq, h1]⟩
      · exact Or.inr ⟨hn, by simp [Nat.ModEq, h2]⟩
    · rintro (⟨hn, h1⟩ | ⟨hn, h2⟩)
      · refine ⟨hn, ?_⟩
        rw [Nat.ModEq] at h1
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega))
      · refine ⟨hn, ?_⟩
        rw [Nat.ModEq] at h2
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega))
  · rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have hm1 : n % 3 = 1 := by simpa [Nat.ModEq] using hn1.2
    have hm2 : n % 3 = 2 := by simpa [Nat.ModEq] using hn2.2
    omega

private lemma block_sum_ge {k r : ℕ} (hk : 1 ≤ k) (hr : r = 1 ∨ r = 2)
    (hkpar : r = if k % 2 = 0 then 1 else 2) :
    30 * 100 ^ k ≤
      ∑ n ∈ (Finset.Icc 1 (100 ^ (k + 1))).filter (fun n => n ≡ r [MOD 3]), b n := by
  set A := 100 ^ k
  set B := 100 ^ (k + 1)
  have hB : B = 100 * A := by simp [A, B, pow_succ']
  have hA : 100 ≤ A := by
    calc 100 = 100 ^ 1 := by norm_num
      _ ≤ 100 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set I := Finset.Ico (A / 3 + 1) (B / 3)
  let φ : ℕ → ℕ := fun j => 3 * j + r
  have hinj : Function.Injective φ := fun j₁ j₂ h => by dsimp [φ] at h; omega
  have hsub : I.image φ ⊆ (Finset.Icc 1 B).filter (fun n => n ≡ r [MOD 3]) := by
    rw [Finset.subset_iff]
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [φ]; rcases hr with rfl | rfl <;> omega
    · dsimp [φ]; rcases hr with rfl | rfl <;> omega
    · change (3 * j + r) % 3 = r % 3
      rcases hr with rfl | rfl <;> omega
  have hones : ∀ n ∈ I.image φ, b n = 1 := by
    intro n hn
    rw [Finset.mem_image] at hn
    rcases hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    have hn1 : A ≤ φ j := by dsimp [φ]; omega
    have hn2 : φ j < B := by dsimp [φ]; omega
    rw [b_eq_of_block hn1 hn2, ← hkpar]
    have hmod : (φ j) % 3 = r := by dsimp [φ]; rcases hr with rfl | rfl <;> omega
    simp [hmod]
  calc 30 * A ≤ I.card := by rw [Nat.card_Ico]; omega
    _ = (I.image φ).card := (Finset.card_image_of_injective I hinj).symm
    _ = ∑ n ∈ I.image φ, b n := by
        rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n ≡ r [MOD 3]), b n :=
        Finset.sum_le_sum_of_subset hsub

private lemma block_sum_le {k r' : ℕ} (hr' : r' = 1 ∨ r' = 2)
    (hkpar : r' ≠ if k % 2 = 0 then 1 else 2) :
    ∑ n ∈ (Finset.Icc 1 (100 ^ (k + 1))).filter (fun n => n ≡ r' [MOD 3]), b n ≤ 2 * 100 ^ k := by
  set A := 100 ^ k
  set B := 100 ^ (k + 1)
  have hA1 : 1 ≤ A := Nat.one_le_pow k 100 (by norm_num)
  set G := (Finset.Icc 1 B).filter (fun n => n ≡ r' [MOD 3])
  have hsum : ∑ n ∈ G, b n = ∑ n ∈ G.filter (fun n => b n ≠ 0), b n := by
    rw [← Finset.sum_filter_ne_zero]
  have hsub : G.filter (fun n => b n ≠ 0) ⊆ Finset.range A ∪ {B} := by
    rw [Finset.subset_iff]
    intro n hn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
    rcases hn with ⟨⟨⟨_, hnB⟩, hmod⟩, hbnz⟩
    by_cases hnA : n < A
    · exact Or.inl hnA
    · have hgeA : A ≤ n := by omega
      rcases lt_or_eq_of_le hnB with hltB | rfl
      · exfalso
        apply hbnz
        rw [b_eq_of_block hgeA hltB]
        have hmod' : n % 3 = r' % 3 := hmod
        have hm : n % 3 = r' := by rcases hr' with rfl | rfl <;> omega
        simp [hm, hkpar]
      · exact Or.inr rfl
  calc ∑ n ∈ G, b n = ∑ n ∈ G.filter (fun n => b n ≠ 0), b n := hsum
    _ ≤ ∑ _n ∈ G.filter (fun n => b n ≠ 0), 1 := Finset.sum_le_sum (fun n _ => b_le_one n)
    _ = (G.filter (fun n => b n ≠ 0)).card := by simp
    _ ≤ (Finset.range A ∪ {B}).card := Finset.card_le_card hsub
    _ ≤ (Finset.range A).card + ({B} : Finset ℕ).card := Finset.card_union_le _ _
    _ = A + 1 := by simp
    _ ≤ 2 * A := by omega

private lemma norm_c_le_of_sw {S1 S2 : ℕ} {c : ℂ} {e : ℝ}
    (hT : 0 < S1 + S2) (he : e ≤ 1 / 4)
    (hb : ‖(S1 : ℂ) - c * ((S1 + S2 : ℕ) : ℂ)‖ ≤ e * ‖c * ((S1 + S2 : ℕ) : ℂ)‖) :
    ‖c‖ ≤ 4 / 3 := by
  set T : ℕ := S1 + S2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnormc : ‖c * (T : ℂ)‖ = ‖c‖ * (T : ℝ) := by rw [norm_mul, Complex.norm_natCast]
  have htri : ‖c‖ * (T : ℝ) ≤ (S1 : ℝ) + (1 / 4 : ℝ) * (‖c‖ * (T : ℝ)) := by
    calc ‖c‖ * (T : ℝ) = ‖c * (T : ℂ)‖ := hnormc.symm
      _ = ‖(S1 : ℂ) - ((S1 : ℂ) - c * (T : ℂ))‖ := by ring_nf
      _ ≤ ‖(S1 : ℂ)‖ + ‖(S1 : ℂ) - c * (T : ℂ)‖ := norm_sub_le _ _
      _ ≤ (S1 : ℝ) + e * (‖c‖ * (T : ℝ)) := by
          rw [Complex.norm_natCast, ← hnormc]; gcongr
      _ ≤ (S1 : ℝ) + (1 / 4 : ℝ) * (‖c‖ * (T : ℝ)) := by
          gcongr
  have hST : (S1 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (by omega)
  nlinarith

private lemma re_bounds_of_sw {S1 S2 : ℕ} {c : ℂ} {e : ℝ}
    (hT : 0 < S1 + S2) (he : e ≤ 1 / 4) (hc : ‖c‖ ≤ 4 / 3)
    (hb : ‖(S1 : ℂ) - c * ((S1 + S2 : ℕ) : ℂ)‖ ≤ e * ‖c * ((S1 + S2 : ℕ) : ℂ)‖) :
    (S1 : ℝ) - (1 / 3 : ℝ) * ((S1 + S2 : ℕ) : ℝ) ≤ c.re * ((S1 + S2 : ℕ) : ℝ) ∧
    c.re * ((S1 + S2 : ℕ) : ℝ) ≤ (S1 : ℝ) + (1 / 3 : ℝ) * ((S1 + S2 : ℕ) : ℝ) := by
  set T : ℕ := S1 + S2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnormc : ‖c * (T : ℂ)‖ = ‖c‖ * (T : ℝ) := by rw [norm_mul, Complex.norm_natCast]
  have hrhs : ‖(S1 : ℂ) - c * (T : ℂ)‖ ≤ (1 / 3 : ℝ) * (T : ℝ) := by
    calc ‖(S1 : ℂ) - c * (T : ℂ)‖ ≤ e * (‖c‖ * (T : ℝ)) := by rwa [← hnormc]
      _ ≤ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * (T : ℝ)) := by
          apply mul_le_mul he
          · exact mul_le_mul_of_nonneg_right hc hTpos.le
          · exact mul_nonneg (norm_nonneg _) hTpos.le
          · norm_num
      _ = (1 / 3 : ℝ) * (T : ℝ) := by ring
  have hre1 : (S1 : ℝ) - c.re * (T : ℝ) ≤ ‖(S1 : ℂ) - c * (T : ℂ)‖ := by
    have := Complex.re_le_norm ((S1 : ℂ) - c * (T : ℂ))
    simpa using this
  have hre2 : c.re * (T : ℝ) - (S1 : ℝ) ≤ ‖(S1 : ℂ) - c * (T : ℂ)‖ := by
    have := Complex.re_le_norm (c * (T : ℂ) - (S1 : ℂ))
    rw [norm_sub_rev] at this
    simpa using this
  constructor <;> linarith

private lemma tendsto_rpow_log (C : ℝ) (hC : 0 < C) :
    Tendsto (fun x => (Real.log x) ^ C) atTop atTop :=
  (tendsto_rpow_atTop hC).comp Real.tendsto_log_atTop

private lemma sw_contra {Sx1 Sx2 Sy1 Sy2 A B : ℕ} {c : ℂ} {ex ey : ℝ}
    (_hA : 1 ≤ A) (_hB : 1 ≤ B)
    (hSx1 : 30 * A ≤ Sx1) (hSx2 : Sx2 ≤ 2 * A)
    (hSy2 : 30 * B ≤ Sy2) (hSy1 : Sy1 ≤ 2 * B)
    (hex : ex ≤ 1 / 4) (hey : ey ≤ 1 / 4)
    (hbx : ‖(Sx1 : ℂ) - c * ((Sx1 + Sx2 : ℕ) : ℂ)‖ ≤ ex * ‖c * ((Sx1 + Sx2 : ℕ) : ℂ)‖)
    (hby : ‖(Sy1 : ℂ) - c * ((Sy1 + Sy2 : ℕ) : ℂ)‖ ≤ ey * ‖c * ((Sy1 + Sy2 : ℕ) : ℂ)‖) :
    False := by
  have hTx_pos : 0 < Sx1 + Sx2 := by omega
  have hTy_pos : 0 < Sy1 + Sy2 := by omega
  have hTx_posR : (0 : ℝ) < ((Sx1 + Sx2 : ℕ) : ℝ) := Nat.cast_pos.mpr hTx_pos
  have hTy_posR : (0 : ℝ) < ((Sy1 + Sy2 : ℕ) : ℝ) := Nat.cast_pos.mpr hTy_pos
  have hc_bound : ‖c‖ ≤ 4 / 3 := norm_c_le_of_sw hTx_pos hex hbx
  have hre_x := (re_bounds_of_sw hTx_pos hex hc_bound hbx).1
  have hcre_low : (29 / 48 : ℝ) ≤ c.re := by
    have h1516 : 15 * (Sx1 + Sx2) ≤ 16 * Sx1 := by omega
    have h1516R : (15 : ℝ) * ((Sx1 + Sx2 : ℕ) : ℝ) ≤ 16 * (Sx1 : ℝ) := by exact_mod_cast h1516
    nlinarith
  have hre_y := (re_bounds_of_sw hTy_pos hey hc_bound hby).2
  have hcre_high : c.re ≤ 2 / 5 := by
    have h15 : 15 * Sy1 ≤ Sy1 + Sy2 := by omega
    have h15R : (15 : ℝ) * (Sy1 : ℝ) ≤ ((Sy1 + Sy2 : ℕ) : ℝ) := by exact_mod_cast h15
    nlinarith
  linarith

private lemma sw_fails (C : ℝ) (hC : 0 < C) : ¬ SW f (fun x => (Real.log x) ^ C) := by
  intro ⟨g, hg⟩
  rcases hg 3 (by norm_num) 1 (by decide) with ⟨ε, hε, hbound⟩
  have hlog : ∀ᶠ x in atTop, (3 : ℝ) ≤ (Real.log x) ^ C :=
    (tendsto_rpow_log C hC).eventually_ge_atTop 3
  have hsmall : ∀ᶠ x in atTop, |ε x| < 1 / 4 := by
    have := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  have hall : ∀ᶠ x in atTop,
      |ε x| < 1 / 4 ∧ ‖S f x 1 3 - g 1 3 * T f x 3‖ ≤ ε x * ‖g 1 3 * T f x 3‖ := by
    filter_upwards [hlog, hbound, hsmall] with x hxlog hxb hxs
    exact ⟨hxs, hxb hxlog⟩
  rw [eventually_atTop] at hall
  rcases hall with ⟨M, hM⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge M
  let m : ℕ := m₀ + 1
  let Nx : ℕ := 100 ^ (2 * m + 1)
  let Ny : ℕ := 100 ^ (2 * m + 2)
  have hNx_ge : m ≤ Nx := by
    have : 2 * m + 1 ≥ m := by omega
    calc m ≤ 100 ^ m := le_of_lt (Nat.lt_pow_self (by norm_num))
      _ ≤ 100 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) this
  have hMx : M ≤ (Nx : ℝ) := by
    have : (m : ℝ) ≤ (Nx : ℝ) := Nat.cast_le.mpr hNx_ge
    have : M ≤ (m : ℝ) := le_trans hm₀ (by exact_mod_cast (show m₀ ≤ m by omega))
    linarith
  have hMy : M ≤ (Ny : ℝ) := by
    have hxy : Nx ≤ Ny := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans hMx (Nat.cast_le.mpr hxy)
  rcases hM (Nx : ℝ) hMx with ⟨hεx, hbx⟩
  rcases hM (Ny : ℝ) hMy with ⟨hεy, hby⟩
  have hS1x_eq : S f (Nx : ℝ) 1 3 =
      ((∑ n ∈ (Finset.Icc 1 Nx).filter (fun n => n ≡ 1 [MOD 3]), b n : ℕ) : ℂ) := S_eq_nat Nx 1
  have hTx_eq : T f (Nx : ℝ) 3 =
      (((∑ n ∈ (Finset.Icc 1 Nx).filter (fun n => n ≡ 1 [MOD 3]), b n +
         ∑ n ∈ (Finset.Icc 1 Nx).filter (fun n => n ≡ 2 [MOD 3]), b n : ℕ) : ℂ)) := by
    rw [T_eq_S1_add_S2, S_eq_nat, S_eq_nat, ← Nat.cast_add]
  have hS1y_eq : S f (Ny : ℝ) 1 3 =
      ((∑ n ∈ (Finset.Icc 1 Ny).filter (fun n => n ≡ 1 [MOD 3]), b n : ℕ) : ℂ) := S_eq_nat Ny 1
  have hTy_eq : T f (Ny : ℝ) 3 =
      (((∑ n ∈ (Finset.Icc 1 Ny).filter (fun n => n ≡ 1 [MOD 3]), b n +
         ∑ n ∈ (Finset.Icc 1 Ny).filter (fun n => n ≡ 2 [MOD 3]), b n : ℕ) : ℂ)) := by
    rw [T_eq_S1_add_S2, S_eq_nat, S_eq_nat, ← Nat.cast_add]
  rw [hS1x_eq, hTx_eq] at hbx
  rw [hS1y_eq, hTy_eq] at hby
  exact sw_contra
    (Nat.one_le_pow (2 * m) 100 (by norm_num))
    (Nat.one_le_pow (2 * m + 1) 100 (by norm_num))
    (block_sum_ge (k := 2 * m) (r := 1) (by omega) (Or.inl rfl) (by simp))
    (block_sum_le (k := 2 * m) (r' := 2) (Or.inr rfl) (by simp))
    (block_sum_ge (k := 2 * m + 1) (r := 2) (by omega) (Or.inr rfl) (by simp))
    (block_sum_le (k := 2 * m + 1) (r' := 1) (Or.inl rfl) (by simp))
    (abs_lt.mp hεx).2.le (abs_lt.mp hεy).2.le hbx hby

theorem parent_main : ∃ f : ℕ → ℂ, ∀ C : ℝ, 0 < C → ¬ SW f (fun x => (Real.log x) ^ C) :=
  ⟨f, sw_fails⟩

end Parent

/-! ### Part 2: Explicit `{1, 2}`-valued arithmetic function with `UniformSW` threshold `log log x` -/

private noncomputable def p : ℕ → ℕ
  | 0 => Classical.choose (Nat.exists_infinite_primes 16)
  | k + 1 => Classical.choose (Nat.exists_infinite_primes
      (max (2 * p k) (2 * Nat.factorial (k + 3))))

private lemma p_prime (k : ℕ) : Nat.Prime (p k) := by
  cases k with
  | zero => exact (Classical.choose_spec (Nat.exists_infinite_primes 16)).2
  | succ k =>
      exact (Classical.choose_spec (Nat.exists_infinite_primes
        (max (2 * p k) (2 * Nat.factorial (k + 3))))).2

private lemma p_ge_fact (k : ℕ) : 2 * Nat.factorial (k + 2) ≤ p k := by
  cases k with
  | zero =>
      have h : 16 ≤ p 0 := (Classical.choose_spec (Nat.exists_infinite_primes 16)).1
      show 2 * Nat.factorial 2 ≤ p 0
      have : 2 * Nat.factorial 2 = 4 := by decide
      omega
  | succ k =>
      have h := (Classical.choose_spec (Nat.exists_infinite_primes
        (max (2 * p k) (2 * Nat.factorial (k + 3))))).1
      exact le_trans (le_max_right _ _) h

private lemma p_step (k : ℕ) : 2 * p k ≤ p (k + 1) := by
  have h := (Classical.choose_spec (Nat.exists_infinite_primes
    (max (2 * p k) (2 * Nat.factorial (k + 3))))).1
  exact le_trans (le_max_left _ _) h

private lemma p_ge_16 (k : ℕ) : 16 ≤ p k := by
  induction k with
  | zero => exact (Classical.choose_spec (Nat.exists_infinite_primes 16)).1
  | succ k ih =>
      have h := p_step k
      omega

private lemma p_strictMono : StrictMono p :=
  strictMono_nat_of_lt_succ fun k => by have h1 := p_step k; have h2 := p_ge_16 k; omega

private noncomputable def X (k : ℕ) : ℕ := 2 ^ ((p k) ^ (k + 1))

private lemma X_step (k : ℕ) : 100 * X k ≤ X (k + 1) := by
  unfold X
  have hp16 := p_ge_16 k
  have hps := p_step k
  have hexp_ge : (p k) ^ (k + 1) + 7 ≤ (p (k + 1)) ^ (k + 2) := by
    have h1 : (p k) ^ (k + 1) ≤ (p (k + 1)) ^ (k + 1) :=
      Nat.pow_le_pow_left (by omega) (k + 1)
    have h2 : 16 * (p k) ^ (k + 1) ≤ (p (k + 1)) ^ (k + 2) := by
      rw [pow_succ' (p (k + 1))]
      exact Nat.mul_le_mul (by omega) h1
    have h3 : 1 ≤ (p k) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  calc 100 * 2 ^ ((p k) ^ (k + 1))
      ≤ 2 ^ 7 * 2 ^ ((p k) ^ (k + 1)) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ ((p k) ^ (k + 1) + 7) := by rw [mul_comm, ← pow_add]
    _ ≤ 2 ^ ((p (k + 1)) ^ (k + 2)) := Nat.pow_le_pow_right (by norm_num) hexp_ge

private lemma X_strictMono : StrictMono X :=
  strictMono_nat_of_lt_succ fun k => by
    have h := X_step k
    have hpos : 0 < X k := pow_pos (by norm_num) _
    omega

private lemma X_lt_half_succ (k : ℕ) : X k < X (k + 1) / 2 := by
  have h := X_step k
  have hpos : 0 < X k := pow_pos (by norm_num) _
  omega

private lemma X_lt_half_of_lt {j k : ℕ} (hjk : j < k) : X j < X k / 2 := by
  have hle : j + 1 ≤ k := hjk
  have hmono : X (j + 1) ≤ X k := X_strictMono.monotone hle
  have h1 := X_lt_half_succ j
  omega

private lemma pow2_le_half_X (k : ℕ) : 2 ^ k ≤ X k / 2 := by
  unfold X
  have hp16 := p_ge_16 k
  have hexp : k + 1 ≤ (p k) ^ (k + 1) := by
    calc k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      _ ≤ (p k) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  have hpow : 2 ^ (k + 1) ≤ 2 ^ ((p k) ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
  rw [pow_succ] at hpow
  omega

private noncomputable def deltaK (k n : ℕ) : ℕ :=
  if X k / 2 < n ∧ n ≤ X k ∧ n ≡ 1 [MOD p k] then 1 else 0

private noncomputable def delta (n : ℕ) : ℕ :=
  if ∃ k, X k / 2 < n ∧ n ≤ X k ∧ n ≡ 1 [MOD p k] then 1 else 0

private noncomputable def f2 (n : ℕ) : ℂ := ((1 + delta n : ℕ) : ℂ)

private lemma delta_eq_sum {N n : ℕ} (hn : n ≤ N) :
    delta n = ∑ k ∈ Finset.range (Nat.log 2 N + 1), deltaK k n := by
  by_cases hex : ∃ k, X k / 2 < n ∧ n ≤ X k ∧ n ≡ 1 [MOD p k]
  · rcases hex with ⟨k₀, hk₀⟩
    have hlt : 2 ^ k₀ < N := lt_of_le_of_lt (pow2_le_half_X k₀) (lt_of_lt_of_le hk₀.1 hn)
    have hmem : k₀ ∈ Finset.range (Nat.log 2 N + 1) := by
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      have h1 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hge
      have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      omega
    have hdelta : delta n = 1 := by unfold delta; exact if_pos ⟨k₀, hk₀⟩
    rw [hdelta, Finset.sum_eq_single k₀]
    · unfold deltaK; exact (if_pos hk₀).symm
    · intro k _ hne
      unfold deltaK
      refine if_neg ?_
      rintro ⟨h1, h2, _⟩
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have := X_lt_half_of_lt hlt'; omega
      · have := X_lt_half_of_lt hgt'; omega
    · intro hnot; exact absurd hmem hnot
  · have hdelta : delta n = 0 := by unfold delta; exact if_neg hex
    rw [hdelta]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold deltaK
    exact if_neg fun h => hex ⟨k, h⟩

/-! ### Exact equidistribution on intervals `Finset.Ioc A B` -/

private lemma card_Ico_block_modEq (s a m : ℕ) (hm : 0 < m) :
    ((Finset.Ico s (s + m)).filter (fun n => n ≡ a [MOD m])).card = 1 := by
  let j₀ : ℕ := (a % m + m - s % m) % m
  have hj₀_lt : j₀ < m := Nat.mod_lt _ hm
  have hmem : s + j₀ ∈ (Finset.Ico s (s + m)).filter (fun n => n ≡ a [MOD m]) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    change (s + j₀) % m = a % m
    have h1 : s % m < m := Nat.mod_lt s hm
    have h2 : a % m < m := Nat.mod_lt a hm
    dsimp [j₀]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
    have hsum : s % m + (a % m + m - s % m) = a % m + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  rw [Finset.card_eq_one]
  refine ⟨s + j₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun n hn => ?_⟩⟩
  rw [Finset.mem_filter, Finset.mem_Ico] at hn
  have hmod : n % m = a % m := hn.2
  have hd_lt : n - s < m := by omega
  have h1 : s % m < m := Nat.mod_lt s hm
  have h2 : a % m < m := Nat.mod_lt a hm
  have hsum : (s + (n - s)) % m = a % m := by
    have : s + (n - s) = n := by omega
    rwa [this]
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd_lt] at hsum
  have hd_eq : n - s = j₀ := by
    dsimp [j₀]
    by_cases hlt : s % m + (n - s) < m
    · rw [Nat.mod_eq_of_lt hlt] at hsum
      have : a % m + m - s % m = (n - s) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd_lt]
    · have hlt2 : s % m + (n - s) - m < m := by omega
      have hmod2 : (s % m + (n - s)) % m = s % m + (n - s) - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at hsum
      have : a % m + m - s % m = n - s := by omega
      rw [this, Nat.mod_eq_of_lt hd_lt]
  omega

private lemma card_Ico_modEq (s L a m : ℕ) (hm : 0 < m) :
    L / m ≤ ((Finset.Ico s (s + L)).filter (fun n => n ≡ a [MOD m])).card ∧
    ((Finset.Ico s (s + L)).filter (fun n => n ≡ a [MOD m])).card ≤ L / m + 1 := by
  induction L using Nat.strongRecOn generalizing s with
  | ind L ih =>
    by_cases hL : L < m
    · have hdiv : L / m = 0 := Nat.div_eq_of_lt hL
      rw [hdiv]
      refine ⟨Nat.zero_le _, ?_⟩
      have hsub : (Finset.Ico s (s + L)).filter (fun n => n ≡ a [MOD m]) ⊆
          (Finset.Ico s (s + m)).filter (fun n => n ≡ a [MOD m]) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [card_Ico_block_modEq s a m hm])
    · have hmL : m ≤ L := by omega
      have hsplit : Finset.Ico s (s + L) = Finset.Ico s (s + m) ∪ Finset.Ico (s + m) (s + m + (L - m)) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.Ico s (s + m)) (Finset.Ico (s + m) (s + m + (L - m))) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_Ico] at hn1 hn2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), card_Ico_block_modEq s a m hm]
      have hih := ih (L - m) (by omega) (s + m)
      have hdiv : L / m = (L - m) / m + 1 := by
        have := Nat.div_eq_sub_div hm hmL
        omega
      omega

private lemma card_Ioc_modEq (A B a m : ℕ) (hm : 0 < m) :
    (B - A) / m ≤ ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD m])).card ∧
    ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD m])).card ≤ (B - A) / m + 1 := by
  have heq : Finset.Ioc A B = Finset.Ico (A + 1) (A + 1 + (B - A)) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [heq]
  exact card_Ico_modEq (A + 1) (B - A) a m hm

private lemma card_Ioc_coprime_sum (A B q : ℕ) (hq : 1 ≤ q) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ioc A B).filter (fun n => Nat.Coprime n q ∧ P n)).card =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD q] ∧ P n)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hn, hcop, hP⟩
      refine ⟨n % q, ⟨Nat.mod_lt n (by omega), ?_⟩, hn, ?_, hP⟩
      · show Nat.gcd (n % q) q = 1
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hcop
      · exact (Nat.mod_modEq n q).symm
    · rintro ⟨a, ⟨_, hcop⟩, hn, hmod, hP⟩
      refine ⟨hn, ?_, hP⟩
      have hgcd : Nat.gcd n q = Nat.gcd a q := by
        rw [Nat.gcd_comm n q, Nat.gcd_rec q n, Nat.gcd_comm a q, Nat.gcd_rec q a]
        have : n % q = a % q := hmod
        rw [this]
      exact hgcd.trans hcop
  · intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have h1 : n % q = a₁ % q := hn1.2.1
    have h2 : n % q = a₂ % q := hn2.2.1
    have ha1 : a₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have ha2 : a₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    rw [Nat.mod_eq_of_lt ha1] at h1
    rw [Nat.mod_eq_of_lt ha2] at h2
    exact hne (h1.symm.trans h2)

private lemma card_Ioc_coprime_bounds (A B q : ℕ) (hq : 1 ≤ q) :
    Nat.totient q * ((B - A) / q) ≤ ((Finset.Ioc A B).filter (fun n => Nat.Coprime n q)).card ∧
    ((Finset.Ioc A B).filter (fun n => Nat.Coprime n q)).card ≤
      Nat.totient q * ((B - A) / q + 1) := by
  have hsum : ((Finset.Ioc A B).filter (fun n => Nat.Coprime n q)).card =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD q])).card := by
    simpa using card_Ioc_coprime_sum A B q hq (fun _ => True)
  have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext a; simp [Nat.coprime_comm]
  rw [hsum]
  constructor
  · calc Nat.totient q * ((B - A) / q)
        = ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ((B - A) / q) := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ _ := Finset.sum_le_sum fun a _ => (card_Ioc_modEq A B a q (by omega)).1
  · calc _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ((B - A) / q + 1) :=
            Finset.sum_le_sum fun a _ => (card_Ioc_modEq A B a q (by omega)).2
      _ = Nat.totient q * ((B - A) / q + 1) := by
            rw [Finset.sum_const, smul_eq_mul, hcard]

private lemma card_Ioc_crt_modEq {q r : ℕ} (hcop : Nat.Coprime q r) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (A B a : ℕ) :
    (B - A) / (q * r) ≤
      ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD q] ∧ n ≡ 1 [MOD r])).card ∧
    ((Finset.Ioc A B).filter (fun n => n ≡ a [MOD q] ∧ n ≡ 1 [MOD r])).card ≤
      (B - A) / (q * r) + 1 := by
  let c := (Nat.chineseRemainder hcop a 1).1
  have hc1 : c ≡ a [MOD q] := (Nat.chineseRemainder hcop a 1).2.1
  have hc2 : c ≡ 1 [MOD r] := (Nat.chineseRemainder hcop a 1).2.2
  have hfilt : (Finset.Ioc A B).filter (fun n => n ≡ a [MOD q] ∧ n ≡ 1 [MOD r]) =
      (Finset.Ioc A B).filter (fun n => n ≡ c [MOD q * r]) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, h1, h2⟩
      exact ⟨hn, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1.trans hc1.symm, h2.trans hc2.symm⟩⟩
    · rintro ⟨hn, h⟩
      have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr h
      exact ⟨hn, h1.trans hc1, h2.trans hc2⟩
  rw [hfilt]
  exact card_Ioc_modEq A B c (q * r) (Nat.mul_pos (by omega) (by omega))

private lemma card_Ioc_crt_coprime_bounds {q r : ℕ} (hcop : Nat.Coprime q r) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (A B : ℕ) :
    Nat.totient q * ((B - A) / (q * r)) ≤
      ((Finset.Ioc A B).filter (fun n => Nat.Coprime n q ∧ n ≡ 1 [MOD r])).card ∧
    ((Finset.Ioc A B).filter (fun n => Nat.Coprime n q ∧ n ≡ 1 [MOD r])).card ≤
      Nat.totient q * ((B - A) / (q * r) + 1) := by
  rw [card_Ioc_coprime_sum A B q hq (fun n => n ≡ 1 [MOD r])]
  have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext a; simp [Nat.coprime_comm]
  constructor
  · calc Nat.totient q * ((B - A) / (q * r))
        = ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ((B - A) / (q * r)) := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ _ := Finset.sum_le_sum fun a _ => (card_Ioc_crt_modEq hcop hq hr A B a).1
  · calc _ ≤ ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ((B - A) / (q * r) + 1) :=
            Finset.sum_le_sum fun a _ => (card_Ioc_crt_modEq hcop hq hr A B a).2
      _ = Nat.totient q * ((B - A) / (q * r) + 1) := by
            rw [Finset.sum_const, smul_eq_mul, hcard]

private lemma abs_sub_div_le_one {s t φ L : ℕ} (hφ : 0 < φ)
    (hs1 : L ≤ s) (hs2 : s ≤ L + 1)
    (ht1 : φ * L ≤ t) (ht2 : t ≤ φ * (L + 1)) :
    |(s : ℝ) - (t : ℝ) / (φ : ℝ)| ≤ 1 := by
  have hφR : (0 : ℝ) < (φ : ℝ) := Nat.cast_pos.mpr hφ
  have hs1R : (L : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs2R : (s : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hs2
  have ht1R : (L : ℝ) ≤ (t : ℝ) / (φ : ℝ) := by
    rw [le_div_iff₀ hφR]
    have : (φ : ℝ) * (L : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have ht2R : (t : ℝ) / (φ : ℝ) ≤ (L : ℝ) + 1 := by
    rw [div_le_iff₀ hφR]
    have : (t : ℝ) ≤ (φ : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast ht2
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### Positive direction: `UniformSW f2 (fun x => Real.log (Real.log x))` -/

private lemma X_le_sqrt_of_p_le_log_log {x : ℝ} {k : ℕ} (hx : 16 ≤ x)
    (hp : (p k : ℝ) ≤ Real.log (Real.log x)) : (X k : ℝ) ≤ Real.sqrt x := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hexp_p : Real.exp (p k : ℝ) ≤ Real.log x := by
    have := Real.exp_le_exp.mpr hp
    rwa [Real.exp_log hlogx_pos] at this
  have hexp_exp_p : Real.exp (Real.exp (p k : ℝ)) ≤ x := by
    have := Real.exp_le_exp.mpr hexp_p
    rwa [Real.exp_log (by linarith : 0 < x)] at this
  have hfact : 2 * (p k : ℝ) ^ (k + 1) ≤ Real.exp (p k : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (p k : ℝ) (Nat.cast_nonneg _) (k + 2)
    have h2 : 2 * ((k + 2).factorial : ℝ) ≤ (p k : ℝ) := by exact_mod_cast p_ge_fact k
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : 2 * (p k : ℝ) ^ (k + 1) ≤ (p k : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, pow_succ (p k : ℝ) (k + 1)]
      have hpow_nn : 0 ≤ (p k : ℝ) ^ (k + 1) := by positivity
      nlinarith
    exact h3.trans h1
  have hsq : (X k : ℝ) ^ 2 ≤ x := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hX : (X k : ℝ) = (2 : ℝ) ^ ((p k) ^ (k + 1)) := by unfold X; norm_cast
    rw [hX, ← pow_mul]
    calc (2 : ℝ) ^ ((p k) ^ (k + 1) * 2)
        ≤ (Real.exp 1) ^ ((p k) ^ (k + 1) * 2) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (((p k) ^ (k + 1) * 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ = Real.exp (2 * (p k : ℝ) ^ (k + 1)) := by push_cast; ring_nf
      _ ≤ Real.exp (Real.exp (p k : ℝ)) := Real.exp_le_exp.mpr hfact
      _ ≤ x := hexp_exp_p
  exact Real.le_sqrt_of_sq_le hsq

private lemma uniformSW_log_log : UniformSW f2 (fun x => Real.log (Real.log x)) := by
  refine ⟨fun _ q => (1 : ℂ) / (Nat.totient q : ℂ),
    fun x => 16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1) / x, ?_, ?_⟩
  · -- Replace with clean 3000 constant directly
    have h1 : ∀ᶠ x : ℝ in atTop,
        0 ≤ 16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1) / x ∧
        16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1) / x ≤ 3000 * x ^ (-(1 / 4 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlog_le : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ))
        rw [Real.log_rpow hx_pos] at h1
        linarith
      have hx18 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hlog1 : Real.log x + 1 ≤ 9 * x ^ (1 / 8 : ℝ) := by linarith
      have hsq : (Real.log x + 1) ^ 2 ≤ 81 * x ^ (1 / 4 : ℝ) := by
        have h2 := pow_le_pow_left₀ (by linarith) hlog1 2
        have hpow : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        nlinarith [hpow]
      have hsqrt_le : Real.sqrt x + 1 ≤ 2 * x ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      constructor
      · positivity
      · rw [div_le_iff₀ hx_pos]
        have hprod : 16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1) ≤
            16 * (81 * x ^ (1 / 4 : ℝ)) * (2 * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul (by linarith) hsqrt_le (by positivity) (by positivity)
        have hmul : x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have hrhs : 3000 * x ^ (-(1 / 4 : ℝ)) * x = 3000 * x ^ (3 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hx_pos.ne']; norm_num
        have hx34 : 0 ≤ x ^ (3 / 4 : ℝ) := by positivity
        rw [hrhs]
        calc 16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1)
            ≤ 2592 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) := by linarith
          _ = 2592 * x ^ (3 / 4 : ℝ) := by rw [hmul]
          _ ≤ 3000 * x ^ (3 / 4 : ℝ) := by linarith
    exact squeeze_zero' (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2) (by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 3000)
  · filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx q hq hq_le a ha
    have hx_pos : 0 < x := by linarith
    let N : ℕ := ⌊x⌋₊
    let K : ℕ := Nat.log 2 N + 1
    have hN_ge : 100 ≤ N := Nat.le_floor (by norm_num; linarith)
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hφ_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hφR : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr hφ_pos
    have hIcc_eq : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp; omega
    -- Express S and T in terms of natural sums
    let S1 : ℕ := ((Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD q])).card
    let T1 : ℕ := ((Finset.Ioc 0 N).filter (fun n => Nat.Coprime n q)).card
    let Sk : ℕ → ℕ := fun k =>
      ((Finset.Ioc (X k / 2) (min N (X k))).filter (fun n => n ≡ a [MOD q] ∧ n ≡ 1 [MOD p k])).card
    let Tk : ℕ → ℕ := fun k =>
      ((Finset.Ioc (X k / 2) (min N (X k))).filter (fun n => Nat.Coprime n q ∧ n ≡ 1 [MOD p k])).card
    have hS_eq : S f2 x a q = ((S1 + ∑ k ∈ Finset.range K, Sk k : ℕ) : ℂ) := by
      unfold S f2
      change ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]), ((1 + delta n : ℕ) : ℂ) = _
      rw [← Nat.cast_sum, hIcc_eq]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      have hsub : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD q]), delta n =
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => n ≡ a [MOD q]),
            ∑ k ∈ Finset.range K, deltaK k n :=
        Finset.sum_congr rfl fun n hn => delta_eq_sum (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      rw [hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [Sk, deltaK]
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hnN⟩, hmod⟩, h1, h2, h3⟩
        exact ⟨⟨h1, le_min hnN h2⟩, hmod, h3⟩
      · rintro ⟨⟨h1, h2⟩, hmod, h3⟩
        exact ⟨⟨⟨by omega, (le_min_iff.mp h2).1⟩, hmod⟩, h1, (le_min_iff.mp h2).2, h3⟩
    have hT_eq : T f2 x q = ((T1 + ∑ k ∈ Finset.range K, Tk k : ℕ) : ℂ) := by
      unfold T f2
      change ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), ((1 + delta n : ℕ) : ℂ) = _
      rw [← Nat.cast_sum, hIcc_eq]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      have hsub : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n q), delta n =
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n q),
            ∑ k ∈ Finset.range K, deltaK k n :=
        Finset.sum_congr rfl fun n hn => delta_eq_sum (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      rw [hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [Tk, deltaK]
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hnN⟩, hcop⟩, h1, h2, h3⟩
        exact ⟨⟨h1, le_min hnN h2⟩, hcop, h3⟩
      · rintro ⟨⟨h1, h2⟩, hcop, h3⟩
        exact ⟨⟨⟨by omega, (le_min_iff.mp h2).1⟩, hcop⟩, h1, (le_min_iff.mp h2).2, h3⟩
    -- Bound the numerator ‖S - (1/φ(q)) * T‖
    have hnum_eq : ‖S f2 x a q - ((1 : ℂ) / (Nat.totient q : ℂ)) * T f2 x q‖ =
        |((S1 : ℝ) - (T1 : ℝ) / (Nat.totient q : ℝ)) +
          ∑ k ∈ Finset.range K, ((Sk k : ℝ) - (Tk k : ℝ) / (Nat.totient q : ℝ))| := by
      rw [hS_eq, hT_eq]
      have hcast : (((S1 + ∑ k ∈ Finset.range K, Sk k : ℕ) : ℂ) -
          (1 : ℂ) / (Nat.totient q : ℂ) * ((T1 + ∑ k ∈ Finset.range K, Tk k : ℕ) : ℂ)) =
          (((S1 : ℝ) - (T1 : ℝ) / (Nat.totient q : ℝ)) +
            ∑ k ∈ Finset.range K, ((Sk k : ℝ) - (Tk k : ℝ) / (Nat.totient q : ℝ)) : ℝ) := by
        push_cast
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hbase : |(S1 : ℝ) - (T1 : ℝ) / (Nat.totient q : ℝ)| ≤ 1 := by
      have hs := card_Ioc_modEq 0 N a q (by omega)
      have ht := card_Ioc_coprime_bounds 0 N q hq
      exact abs_sub_div_le_one hφ_pos hs.1 hs.2 ht.1 ht.2
    have hk_bound : ∀ k ∈ Finset.range K,
        |(Sk k : ℝ) - (Tk k : ℝ) / (Nat.totient q : ℝ)| ≤ Real.sqrt x + 1 := by
      intro k _
      by_cases hqp : q < p k
      · have hcop : Nat.Coprime q (p k) :=
          (Nat.Prime.coprime_iff_not_dvd (p_prime k)).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hqp) |>.symm
        have hp1 : 1 ≤ p k := by have := p_ge_16 k; omega
        have hs := card_Ioc_crt_modEq hcop hq hp1 (X k / 2) (min N (X k)) a
        have ht := card_Ioc_crt_coprime_bounds hcop hq hp1 (X k / 2) (min N (X k))
        have h1 := abs_sub_div_le_one hφ_pos hs.1 hs.2 ht.1 ht.2
        linarith [Real.sqrt_nonneg x]
      · have hp_le : (p k : ℝ) ≤ Real.log (Real.log x) := by
          have : (p k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : p k ≤ q)
          exact this.trans hq_le
        have hX_le : (X k : ℝ) ≤ Real.sqrt x := X_le_sqrt_of_p_le_log_log (by linarith) hp_le
        have hSk_le : Sk k ≤ X k := by
          dsimp [Sk]
          calc ((Finset.Ioc (X k / 2) (min N (X k))).filter _).card
              ≤ (Finset.Ioc (X k / 2) (min N (X k))).card := Finset.card_filter_le _ _
            _ = min N (X k) - X k / 2 := Nat.card_Ioc _ _
            _ ≤ X k := by omega
        have hTk_le : Tk k ≤ X k := by
          dsimp [Tk]
          calc ((Finset.Ioc (X k / 2) (min N (X k))).filter _).card
              ≤ (Finset.Ioc (X k / 2) (min N (X k))).card := Finset.card_filter_le _ _
            _ = min N (X k) - X k / 2 := Nat.card_Ioc _ _
            _ ≤ X k := by omega
        have hSkR : (Sk k : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hSk_le) hX_le
        have hTkR : (Tk k : ℝ) / (Nat.totient q : ℝ) ≤ Real.sqrt x := by
          have h1 : (Tk k : ℝ) / (Nat.totient q : ℝ) ≤ (Tk k : ℝ) :=
            div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hφ_pos)
          exact h1.trans (le_trans (by exact_mod_cast hTk_le) hX_le)
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Sk k),
          div_nonneg (Nat.cast_nonneg (α := ℝ) (Tk k)) hφR.le]
    have hnum_le : ‖S f2 x a q - ((1 : ℂ) / (Nat.totient q : ℂ)) * T f2 x q‖ ≤
        1 + (K : ℝ) * (Real.sqrt x + 1) := by
      rw [hnum_eq]
      calc |((S1 : ℝ) - (T1 : ℝ) / (Nat.totient q : ℝ)) +
              ∑ k ∈ Finset.range K, ((Sk k : ℝ) - (Tk k : ℝ) / (Nat.totient q : ℝ))|
          ≤ |(S1 : ℝ) - (T1 : ℝ) / (Nat.totient q : ℝ)| +
              |∑ k ∈ Finset.range K, ((Sk k : ℝ) - (Tk k : ℝ) / (Nat.totient q : ℝ))| :=
            abs_add_le _ _
        _ ≤ 1 + ∑ k ∈ Finset.range K, |(Sk k : ℝ) - (Tk k : ℝ) / (Nat.totient q : ℝ)| :=
            add_le_add hbase (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 1 + ∑ _k ∈ Finset.range K, (Real.sqrt x + 1) :=
            add_le_add le_rfl (Finset.sum_le_sum hk_bound)
        _ = 1 + (K : ℝ) * (Real.sqrt x + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Lower bound on ‖(1/φ(q)) * T‖
    have hden_ge : x / (4 * (Real.log x + 1)) ≤ ‖((1 : ℂ) / (Nat.totient q : ℂ)) * T f2 x q‖ := by
      rw [hT_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast, Complex.norm_natCast, one_div]
      have hT1_ge : Nat.totient q * (N / q) ≤ T1 := by
        simpa using (card_Ioc_coprime_bounds 0 N q hq).1
      have hT_ge : (N / q : ℕ) ≤ ((T1 + ∑ k ∈ Finset.range K, Tk k : ℕ) : ℝ) / (Nat.totient q : ℝ) := by
        rw [le_div_iff₀ hφR]
        have : (N / q : ℕ) * Nat.totient q ≤ T1 + ∑ k ∈ Finset.range K, Tk k := by
          rw [mul_comm]; exact hT1_ge.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have hq_le_log : (q : ℝ) ≤ Real.log x := by
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
        have hll : Real.log (Real.log x) ≤ Real.log x :=
          (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
        exact hq_le.trans hll
      have hlog_lt : Real.log x < x / 4 := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x / 8)
        rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
        have hlog8 : Real.log 8 < 3 := by
          have h2 : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_two_lt_d9]
        linarith
      have hNq_ge : (N : ℝ) / (q : ℝ) - 1 ≤ (N / q : ℕ) := by
        have h1 : N < (N / q + 1) * q := by
          have := Nat.div_add_mod N q
          have := Nat.mod_lt N (by omega : 0 < q)
          nlinarith
        have h1R : (N : ℝ) < ((N / q : ℕ) + 1) * (q : ℝ) := by exact_mod_cast h1
        have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [sub_le_iff_le_add, div_le_iff₀ hqR]
        linarith
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_ge_half : x / 2 ≤ (N : ℝ) := by linarith
      have hlog1_pos : 0 < Real.log x + 1 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
      have hN_div_q : x / (4 * (Real.log x + 1)) ≤ (N : ℝ) / (q : ℝ) - 1 := by
        have h1 : (N : ℝ) / (q : ℝ) ≥ x / (2 * (q : ℝ)) := by
          rw [ge_iff_le, div_le_div_iff₀ (by positivity) hqR]
          nlinarith
        have h2 : (1 : ℝ) ≤ x / (4 * (q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have h3 : x / (4 * (Real.log x + 1)) ≤ x / (4 * (q : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
        have hhalf : x / (2 * (q : ℝ)) = 2 * (x / (4 * (q : ℝ))) := by ring
        linarith
      rw [inv_mul_eq_div]
      exact hN_div_q.trans (hNq_ge.trans hT_ge)
    -- Bound K ≤ 2 * log x + 1
    have hK_le : (K : ℝ) ≤ 2 * Real.log x + 1 := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ x := by
        have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
        exact le_trans (by exact_mod_cast h1) hN_le
      have hlog2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log x := by
        have h1 := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at h1
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hNatlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log x := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
      have hK_cast : (K : ℝ) = (Nat.log 2 N : ℝ) + 1 := by dsimp [K]; push_cast; rfl
      linarith
    -- Combine numerator and denominator bounds
    have hlog1_pos : 0 < Real.log x + 1 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
    have hnum2 : 1 + (K : ℝ) * (Real.sqrt x + 1) ≤ 4 * (Real.log x + 1) * (Real.sqrt x + 1) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt x + 1 := by linarith [Real.sqrt_nonneg x]
      nlinarith [Real.sqrt_nonneg x]
    have hfinal : 4 * (Real.log x + 1) * (Real.sqrt x + 1) ≤
        (16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1) / x) * (x / (4 * (Real.log x + 1))) := by
      have heq : (16 * (Real.log x + 1) ^ 2 * (Real.sqrt x + 1) / x) * (x / (4 * (Real.log x + 1))) =
          4 * (Real.log x + 1) * (Real.sqrt x + 1) := by
        field_simp [hx_pos.ne', hlog1_pos.ne']
        ring
      linarith
    exact hnum_le.trans (hnum2.trans (hfinal.trans
      (mul_le_mul_of_nonneg_left hden_ge (by positivity))))

/-! ### Negative direction: `∀ C > 0, ¬ UniformSW f2 (fun x => (Real.log x) ^ C)` -/

set_option maxHeartbeats 400000 in
private lemma uniformSW_fails (C : ℝ) (hC : 0 < C) :
    ¬ UniformSW f2 (fun x => (Real.log x) ^ C) := by
  rintro ⟨g, ε, hε, hbound⟩
  have hsmall : ∀ᶠ x in atTop, |ε x| < 1 / 30 := by
    have := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 30))
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  have hall : ∀ᶠ x in atTop, |ε x| < 1 / 30 ∧
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C → ∀ a : ℕ, Nat.Coprime a q →
        ‖S f2 x a q - g a q * T f2 x q‖ ≤ ε x * ‖g a q * T f2 x q‖ :=
    hsmall.and hbound
  rw [eventually_atTop] at hall
  rcases hall with ⟨M₀, hM₀⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (1 / C)
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge M₀
  let k : ℕ := max (max k₁ k₂) 2
  have hk_ge2 : 2 ≤ k := le_max_right _ _
  have hCk : 1 ≤ C * (k : ℝ) := by
    have h1 : 1 / C ≤ (k : ℝ) := hk₁.trans (by exact_mod_cast le_trans (le_max_left k₁ k₂) (le_max_left _ 2))
    rwa [div_le_iff₀ hC, mul_comm] at h1
  let M : ℕ := X k
  let q : ℕ := p k
  have hq16 : 16 ≤ q := p_ge_16 k
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hM_ge_k : k ≤ M := by
    have h1 : 2 ^ k ≤ M / 2 := pow2_le_half_X k
    have h2 : k < 2 ^ k := Nat.lt_pow_self (by norm_num)
    omega
  have hM_ge_M0 : M₀ ≤ (M : ℝ) := by
    have h1 : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right k₁ k₂) (le_max_left _ 2)
    have h2 : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_k
    linarith
  have h10M_ge_M0 : M₀ ≤ ((10 * M : ℕ) : ℝ) := by
    have : (M : ℝ) ≤ ((10 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 10 * M)
    linarith
  -- Show q ≤ (log M)^C and q ≤ (log (10 * M))^C
  have hq_le_logM : (q : ℝ) ≤ (Real.log (M : ℝ)) ^ C := by
    have hlogM : (q : ℝ) ^ k ≤ Real.log (M : ℝ) := by
      have hM_cast : (M : ℝ) = (2 : ℝ) ^ (q ^ (k + 1)) := by dsimp [M, q, X]; norm_cast
      rw [hM_cast, Real.log_pow]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hq_cast : ((q ^ (k + 1) : ℕ) : ℝ) = (q : ℝ) ^ k * (q : ℝ) := by
        rw [pow_succ]; push_cast; rfl
      rw [hq_cast]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      nlinarith [pow_nonneg hq_pos.le k]
    have h1 : ((q : ℝ) ^ k) ^ C ≤ (Real.log (M : ℝ)) ^ C :=
      Real.rpow_le_rpow (by positivity) hlogM hC.le
    have h2 : ((q : ℝ) ^ k) ^ C = (q : ℝ) ^ ((k : ℝ) * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    have h3 : (q : ℝ) ≤ (q : ℝ) ^ ((k : ℝ) * C) := by
      calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q : ℝ) ^ ((k : ℝ) * C) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) (by linarith)
    exact h3.trans (h2 ▸ h1)
  have hq_le_log10M : (q : ℝ) ≤ (Real.log ((10 * M : ℕ) : ℝ)) ^ C := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlog_le : Real.log (M : ℝ) ≤ Real.log ((10 * M : ℕ) : ℝ) :=
      Real.log_le_log hM_pos (by exact_mod_cast (by omega : M ≤ 10 * M))
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    exact hq_le_logM.trans (Real.rpow_le_rpow hlogM_nn hlog_le hC.le)
  -- Apply UniformSW at x₁ = M and x₂ = 10 * M with modulus q and a = 1
  rcases hM₀ (M : ℝ) hM_ge_M0 with ⟨hε1, hb1⟩
  rcases hM₀ ((10 * M : ℕ) : ℝ) h10M_ge_M0 with ⟨hε2, hb2⟩
  have h1 := hb1 q (by omega) hq_le_logM 1 (Nat.coprime_one_left q)
  have h2 := hb2 q (by omega) hq_le_log10M 1 (Nat.coprime_one_left q)
  -- Compute bounds on S and T at x₁ = M
  have hM_big : 1000 * q ≤ M := by
    dsimp [M, q, X]
    have hexp : 16 * q ≤ q ^ (k + 1) := by
      have h1 : 16 * q ≤ q * q := Nat.mul_le_mul_right q hq16
      have h2 : q * q = q ^ 2 := by ring
      have h3 : q ^ 2 ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : q ^ (k + 1) < 2 ^ (q ^ (k + 1)) := Nat.lt_pow_self (by norm_num)
    have : 1000 * q ≤ 2 ^ (16 * q) := by
      have h16 : 16 ≤ q := hq16
      have h1000 : 1000 * q ≤ 1024 * q := by omega
      have h2_10 : 1024 * q = 2 ^ 10 * q := by norm_num
      have hq_lt : q < 2 ^ q := Nat.lt_pow_self (by norm_num)
      have h2_exp : 2 ^ 10 * 2 ^ q = 2 ^ (10 + q) := (pow_add 2 10 q).symm
      have hle : 2 ^ (10 + q) ≤ 2 ^ (16 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 1000 * q ≤ 2 ^ 10 * q := by omega
        _ ≤ 2 ^ 10 * 2 ^ q := Nat.mul_le_mul_left _ hq_lt.le
        _ = 2 ^ (10 + q) := h2_exp
        _ ≤ 2 ^ (16 * q) := hle
    exact this.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  have hS1_ge : (3 / 2 : ℝ) * ((M : ℝ) / (q : ℝ)) - 3 ≤ ‖S f2 (M : ℝ) 1 q‖ := by
    let A1 : ℕ := ((Finset.Ioc 0 M).filter (fun n => n ≡ 1 [MOD q])).card
    let B1 : ℕ := ((Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q])).card
    have hS_nat : ∃ m : ℕ, S f2 (M : ℝ) 1 q = (m : ℂ) ∧ A1 + B1 ≤ m := by
      unfold S f2
      rw [Nat.floor_natCast, ← Nat.cast_sum]
      refine ⟨_, rfl, ?_⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hIcc : Finset.Icc 1 M = Finset.Ioc 0 M := by ext n; simp; omega
      rw [hIcc]
      refine Nat.add_le_add le_rfl ?_
      have hsub : (Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q]) ⊆
          (Finset.Ioc 0 M).filter (fun n => n ≡ 1 [MOD q]) := by
        intro n hn; rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢; exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      have hones : ∀ n ∈ (Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q]), delta n = 1 := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        unfold delta
        exact if_pos ⟨k, hn.1.1, hn.1.2, hn.2⟩
      calc B1 = ∑ _n ∈ (Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q]), 1 := by simp [B1]
        _ = ∑ n ∈ (Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q]), delta n :=
            Finset.sum_congr rfl fun n hn => (hones n hn).symm
        _ ≤ ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => n ≡ 1 [MOD q]), delta n :=
            Finset.sum_le_sum_of_subset hsub
    rcases hS_nat with ⟨m, hm_eq, hm_ge⟩
    rw [hm_eq, Complex.norm_natCast]
    have hA1 : M / q ≤ A1 := by simpa using (card_Ioc_modEq 0 M 1 q (by omega)).1
    have hB1 : (M - M / 2) / q ≤ B1 := (card_Ioc_modEq (M / 2) M 1 q (by omega)).1
    have hA1R : (M : ℝ) / (q : ℝ) - 1 ≤ (M / q : ℕ) := by
      have h := Nat.div_add_mod M q
      have hlt := Nat.mod_lt M (by omega : 0 < q)
      have h1 : (M : ℝ) < ((M / q : ℕ) + 1) * (q : ℝ) := by exact_mod_cast (by nlinarith : M < (M / q + 1) * q)
      rw [sub_le_iff_le_add, div_le_iff₀ hq_pos]; linarith
    have hB1R : (M : ℝ) / (2 * (q : ℝ)) - 1 ≤ ((M - M / 2) / q : ℕ) := by
      have h := Nat.div_add_mod (M - M / 2) q
      have hlt := Nat.mod_lt (M - M / 2) (by omega : 0 < q)
      have hhalf : M ≤ 2 * (M - M / 2) := by omega
      have h1 : (M : ℝ) < 2 * (((M - M / 2) / q : ℕ) + 1) * (q : ℝ) := by
        exact_mod_cast (by nlinarith : M < 2 * ((M - M / 2) / q + 1) * q)
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
    have hm_geR : ((M / q : ℕ) : ℝ) + (((M - M / 2) / q : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.add_le_add hA1 hB1).trans hm_ge
    have hhalf_div : (M : ℝ) / (2 * (q : ℝ)) = (1 / 2 : ℝ) * ((M : ℝ) / (q : ℝ)) := by ring
    linarith
  have hT1_le : ‖T f2 (M : ℝ) q‖ ≤ (17 / 16 : ℝ) * (M : ℝ) + 1 := by
    unfold T f2
    rw [Nat.floor_natCast, ← Nat.cast_sum, Complex.norm_natCast]
    have hIcc : Finset.Icc 1 M = Finset.Ioc 0 M := by ext n; simp; omega
    rw [hIcc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_le : ((Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q)).card ≤ M := by
      calc ((Finset.Ioc 0 M).filter _).card ≤ (Finset.Ioc 0 M).card := Finset.card_filter_le _ _
        _ = M := by rw [Nat.card_Ioc]; omega
    have hdelta_le : ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q), delta n ≤
        X (k - 1) + ((Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q])).card := by
      have hsub : (Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q ∧ delta n = 1) ⊆
          Finset.Ioc 0 (X (k - 1)) ∪ (Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q]) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ioc]
        have hdel : ∃ j, X j / 2 < n ∧ n ≤ X j ∧ n ≡ 1 [MOD p j] := by
          unfold delta at hn
          by_contra hno
          rw [if_neg hno] at hn
          exact absurd hn.2.2 (by decide)
        rcases hdel with ⟨j, hj1, hj2, hj3⟩
        by_cases hjk : j < k
        · left
          have hle : X j ≤ X (k - 1) := X_strictMono.monotone (by omega)
          exact ⟨hn.1.1, hj2.trans hle⟩
        · by_cases heq : j = k
          · subst heq; exact Or.inr ⟨⟨hj1, hn.1.2⟩, hj3⟩
          · exfalso
            have hlt : k < j := by omega
            have := X_lt_half_of_lt hlt
            dsimp [M] at hn
            omega
      have hsum_eq : ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q), delta n =
          ((Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q ∧ delta n = 1)).card := by
        have h01 : ∀ n, delta n = if delta n = 1 then 1 else 0 := by
          intro n; unfold delta; split_ifs <;> simp_all
        rw [Finset.sum_congr rfl fun n _ => h01 n, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
      rw [hsum_eq]
      calc ((Finset.Ioc 0 M).filter _).card
          ≤ (Finset.Ioc 0 (X (k - 1)) ∪ (Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q])).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Ioc 0 (X (k - 1))).card +
              ((Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q])).card :=
            Finset.card_union_le _ _
        _ = X (k - 1) + ((Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q])).card := by
            rw [Nat.card_Ioc]; omega
    have hXprev : 100 * X (k - 1) ≤ M := by
      have hk1' : k - 1 + 1 = k := by omega
      have := X_step (k - 1)
      rwa [hk1'] at this
    have hB1_le : ((Finset.Ioc (M / 2) M).filter (fun n => n ≡ 1 [MOD q])).card ≤ (M - M / 2) / q + 1 :=
      (card_Ioc_modEq (M / 2) M 1 q (by omega)).2
    have hB1_bound : (M - M / 2) / q ≤ M / 32 + 1 := by
      have : 16 * ((M - M / 2) / q) ≤ q * ((M - M / 2) / q) := Nat.mul_le_mul_right _ hq16
      have : q * ((M - M / 2) / q) ≤ M - M / 2 := Nat.mul_div_le _ _
      omega
    have htot : ((Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q)).card +
        ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q), delta n ≤
        M + X (k - 1) + (M / 32 + 2) := by omega
    have htotR : (((Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q)).card +
        ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q), delta n : ℕ) ≤
        (17 / 16 : ℝ) * (M : ℝ) + 1 := by
      have h1 : (X (k - 1) : ℝ) ≤ (M : ℝ) / 100 := by
        have : (100 : ℝ) * (X (k - 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hXprev
        linarith
      have h2 : ((M / 32 : ℕ) : ℝ) ≤ (M : ℝ) / 32 := by
        have : (32 : ℝ) * ((M / 32 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.mul_div_le M 32)
        linarith
      have h3 : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1000 ≤ M)
      have htot' : (((Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q)).card +
          ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => Nat.Coprime n q), delta n : ℝ) ≤
          (M : ℝ) + (X (k - 1) : ℝ) + ((M / 32 : ℕ) : ℝ) + 2 := by exact_mod_cast htot
      rw [Nat.cast_add]
      linarith only [htot', h1, h2, h3]
    exact htotR
  -- Compute bounds on S and T at x₂ = 10 * M
  have hS2_le : ‖S f2 ((10 * M : ℕ) : ℝ) 1 q‖ ≤ 11 * ((M : ℝ) / (q : ℝ)) + 2 := by
    unfold S f2
    rw [Nat.floor_natCast, ← Nat.cast_sum, Complex.norm_natCast]
    have hIcc : Finset.Icc 1 (10 * M) = Finset.Ioc 0 (10 * M) := by ext n; simp; omega
    rw [hIcc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h1 : ((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).card ≤ 10 * M / q + 1 := by
      simpa using (card_Ioc_modEq 0 (10 * M) 1 q (by omega)).2
    have hdelta_zero : ∀ n, M < n → n ≤ 10 * M → delta n = 0 := by
      intro n hn1 hn2
      unfold delta
      refine if_neg ?_
      rintro ⟨j, hj1, hj2, _⟩
      by_cases hjk : j ≤ k
      · have : X j ≤ M := X_strictMono.monotone hjk
        omega
      · have hgt : k < j := by omega
        have hstep := X_step k
        have hmono : X (k + 1) ≤ X j := X_strictMono.monotone (by omega)
        dsimp [M] at hn2
        omega
    have h2 : ∑ n ∈ (Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q]), delta n ≤ M / q + 1 := by
      have hsub : ((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).filter (fun n => delta n ≠ 0) ⊆
          (Finset.Ioc 0 M).filter (fun n => n ≡ 1 [MOD q]) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hn
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨hn.1.1.1, ?_⟩, hn.1.2⟩
        by_contra hgt
        push Not at hgt
        exact hn.2 (hdelta_zero n hgt hn.1.1.2)
      have hdel_le1 : ∀ n, delta n ≤ 1 := by
        intro n; unfold delta
        by_cases h : ∃ k, X k / 2 < n ∧ n ≤ X k ∧ n ≡ 1 [MOD p k] <;> simp [h]
      calc ∑ n ∈ (Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q]), delta n
          = ∑ n ∈ ((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).filter (fun n => delta n ≠ 0), delta n := by
            rw [Finset.sum_filter_ne_zero]
        _ ≤ ∑ _n ∈ ((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).filter (fun n => delta n ≠ 0), 1 :=
            Finset.sum_le_sum fun n _ => hdel_le1 n
        _ = (((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).filter (fun n => delta n ≠ 0)).card := by simp
        _ ≤ ((Finset.Ioc 0 M).filter (fun n => n ≡ 1 [MOD q])).card := Finset.card_le_card hsub
        _ ≤ M / q + 1 := by simpa using (card_Ioc_modEq 0 M 1 q (by omega)).2
    have hdiv1 : ((10 * M / q : ℕ) : ℝ) ≤ 10 * ((M : ℝ) / (q : ℝ)) := by
      have : (q : ℝ) * ((10 * M / q : ℕ) : ℝ) ≤ 10 * (M : ℝ) := by
        exact_mod_cast (Nat.mul_div_le (10 * M) q)
      rw [← mul_div_assoc, le_div_iff₀ hq_pos]; linarith
    have hdiv2 : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
      have : (q : ℝ) * ((M / q : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mul_div_le M q)
      rw [le_div_iff₀ hq_pos]; linarith
    have htot : ((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).card +
        ∑ n ∈ (Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q]), delta n ≤
        10 * M / q + 1 + (M / q + 1) := Nat.add_le_add h1 h2
    have htotR : (((Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q])).card +
        ∑ n ∈ (Finset.Ioc 0 (10 * M)).filter (fun n => n ≡ 1 [MOD q]), delta n : ℝ) ≤
        ((10 * M / q : ℕ) : ℝ) + 1 + ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast htot
    rw [Nat.cast_add]
    linarith only [htotR, hdiv1, hdiv2]
  have hT2_ge : 9 * (M : ℝ) ≤ ‖T f2 ((10 * M : ℕ) : ℝ) q‖ := by
    unfold T f2
    rw [Nat.floor_natCast, ← Nat.cast_sum, Complex.norm_natCast]
    have hIcc : Finset.Icc 1 (10 * M) = Finset.Ioc 0 (10 * M) := by ext n; simp; omega
    rw [hIcc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h1 : Nat.totient q * (10 * M / q) ≤ ((Finset.Ioc 0 (10 * M)).filter (fun n => Nat.Coprime n q)).card := by
      simpa using (card_Ioc_coprime_bounds 0 (10 * M) q (by omega)).1
    have hφq : Nat.totient q = q - 1 := Nat.totient_prime (p_prime k)
    rw [hφq] at h1
    have hge9 : 9 * M ≤ (q - 1) * (10 * M / q) := by
      have hdiv := Nat.div_add_mod (10 * M) q
      have hmod := Nat.mod_lt (10 * M) (by omega : 0 < q)
      have hmul : q * (10 * M / q) + q > 10 * M := by omega
      have hqM : 1000 * q ≤ M := hM_big
      -- (q - 1) * (10 * M / q) * q ≥ (q - 1) * (10 * M - q) = 10 * q * M - 10 * M - q^2 + q ≥ 9 * q * M
      have hbig : 9 * M * q ≤ (q - 1) * (10 * M / q) * q := by
        have hstep1 : 10 * M - q ≤ (10 * M / q) * q := by
          have hcomm : (10 * M / q) * q = q * (10 * M / q) := mul_comm _ _
          omega
        have hstep2 : (q - 1) * (10 * M - q) ≤ (q - 1) * ((10 * M / q) * q) :=
          Nat.mul_le_mul_left _ hstep1
        have hstep3 : 9 * M * q ≤ (q - 1) * (10 * M - q) := by
          have hqZ : (16 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq16
          have hMZ : (1000 : ℤ) * (q : ℤ) ≤ (M : ℤ) := by exact_mod_cast hqM
          zify [show 1 ≤ q by omega, show q ≤ 10 * M by omega]
          nlinarith only [hqZ, hMZ]
        calc 9 * M * q ≤ (q - 1) * (10 * M - q) := hstep3
          _ ≤ (q - 1) * ((10 * M / q) * q) := hstep2
          _ = (q - 1) * (10 * M / q) * q := by ring
      exact Nat.le_of_mul_le_mul_right hbig (by omega : 0 < q)
    have htot : 9 * M ≤ ((Finset.Ioc 0 (10 * M)).filter (fun n => Nat.Coprime n q)).card +
        ∑ n ∈ (Finset.Ioc 0 (10 * M)).filter (fun n => Nat.Coprime n q), delta n :=
      hge9.trans (h1.trans (Nat.le_add_right _ _))
    exact_mod_cast htot
  -- Derive contradiction on ‖g 1 q‖
  have hε1_le : ε (M : ℝ) ≤ 1 / 30 := (abs_lt.mp hε1).2.le
  have hε2_le : ε ((10 * M : ℕ) : ℝ) ≤ 1 / 30 := (abs_lt.mp hε2).2.le
  have hM_q_ge : (1000 : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    exact_mod_cast hM_big
  have hM_ge_1000 : (1000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1000 ≤ M)
  have hlb : ‖S f2 (M : ℝ) 1 q‖ ≤ (31 / 30 : ℝ) * ‖g 1 q‖ * ‖T f2 (M : ℝ) q‖ := by
    have htri := norm_sub_norm_le (S f2 (M : ℝ) 1 q) (g 1 q * T f2 (M : ℝ) q)
    rw [norm_mul] at htri h1
    have h1' : ‖S f2 (M : ℝ) 1 q - g 1 q * T f2 (M : ℝ) q‖ ≤ (1 / 30 : ℝ) * (‖g 1 q‖ * ‖T f2 (M : ℝ) q‖) :=
      h1.trans (mul_le_mul_of_nonneg_right hε1_le (by positivity))
    linarith
  have hub : (29 / 30 : ℝ) * ‖g 1 q‖ * ‖T f2 ((10 * M : ℕ) : ℝ) q‖ ≤ ‖S f2 ((10 * M : ℕ) : ℝ) 1 q‖ := by
    have htri := norm_sub_norm_le (g 1 q * T f2 ((10 * M : ℕ) : ℝ) q) (S f2 ((10 * M : ℕ) : ℝ) 1 q)
    rw [norm_sub_rev, norm_mul] at htri
    rw [norm_mul] at h2
    have h2' : ‖S f2 ((10 * M : ℕ) : ℝ) 1 q - g 1 q * T f2 ((10 * M : ℕ) : ℝ) q‖ ≤
        (1 / 30 : ℝ) * (‖g 1 q‖ * ‖T f2 ((10 * M : ℕ) : ℝ) q‖) :=
      h2.trans (mul_le_mul_of_nonneg_right hε2_le (by positivity))
    linarith
  have hg_low : (134 / 100 : ℝ) / (q : ℝ) ≤ ‖g 1 q‖ := by
    have hA : (149 / 100 : ℝ) * ((M : ℝ) / (q : ℝ)) ≤ ‖S f2 (M : ℝ) 1 q‖ := by linarith
    have hB : ‖T f2 (M : ℝ) q‖ ≤ (107 / 100 : ℝ) * (M : ℝ) := by linarith
    have hC' : (31 / 30 : ℝ) * ‖g 1 q‖ * ‖T f2 (M : ℝ) q‖ ≤
        (31 / 30 : ℝ) * ‖g 1 q‖ * ((107 / 100 : ℝ) * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have hD : (149 / 100 : ℝ) * ((M : ℝ) / (q : ℝ)) ≤
        (31 / 30 : ℝ) * (107 / 100 : ℝ) * (‖g 1 q‖ * (M : ℝ)) := by linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    rw [div_le_iff₀ hq_pos]
    have hD' : (149 / 100 : ℝ) * (M : ℝ) ≤ (31 / 30 : ℝ) * (107 / 100 : ℝ) * (‖g 1 q‖ * (q : ℝ)) * (M : ℝ) := by
      have := mul_le_mul_of_nonneg_right hD hq_pos.le
      rw [mul_assoc (149 / 100 : ℝ), div_mul_cancel₀ _ hq_pos.ne'] at this
      linarith
    nlinarith
  have hg_high : ‖g 1 q‖ ≤ (128 / 100 : ℝ) / (q : ℝ) := by
    have hA : ‖S f2 ((10 * M : ℕ) : ℝ) 1 q‖ ≤ (1101 / 100 : ℝ) * ((M : ℝ) / (q : ℝ)) := by linarith
    have hB : (29 / 30 : ℝ) * ‖g 1 q‖ * (9 * (M : ℝ)) ≤
        (29 / 30 : ℝ) * ‖g 1 q‖ * ‖T f2 ((10 * M : ℕ) : ℝ) q‖ :=
      mul_le_mul_of_nonneg_left hT2_ge (by positivity)
    have hD : (29 / 30 : ℝ) * 9 * (‖g 1 q‖ * (M : ℝ)) ≤ (1101 / 100 : ℝ) * ((M : ℝ) / (q : ℝ)) := by linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    rw [le_div_iff₀ hq_pos]
    have hD' : (29 / 30 : ℝ) * 9 * (‖g 1 q‖ * (q : ℝ)) * (M : ℝ) ≤ (1101 / 100 : ℝ) * (M : ℝ) := by
      have := mul_le_mul_of_nonneg_right hD hq_pos.le
      rw [mul_assoc (1101 / 100 : ℝ), div_mul_cancel₀ _ hq_pos.ne'] at this
      linarith
    nlinarith
  have hcontra : (134 / 100 : ℝ) / (q : ℝ) ≤ (128 / 100 : ℝ) / (q : ℝ) := hg_low.trans hg_high
  rw [div_le_div_iff_of_pos_right hq_pos] at hcontra
  linarith

theorem part2_main :
    ∃ f : ℕ → ℂ,
      UniformSW f (fun x => Real.log (Real.log x)) ∧
      ∀ C : ℝ, 0 < C → ¬ UniformSW f (fun x => (Real.log x) ^ C) :=
  ⟨f2, uniformSW_log_log, uniformSW_fails⟩

end OMA.P_mo_437968_c2

theorem OMA.solution : type_of% @OMA.S_mo_437968_c2.main :=
  ⟨OMA.P_mo_437968_c2.Parent.parent_main, OMA.P_mo_437968_c2.part2_main⟩
