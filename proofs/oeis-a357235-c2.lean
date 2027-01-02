import OMAStatements.S_oeis_a357235_c2
import Mathlib

/-!
# Proof of oeis-a357235-c2

Part (i) is the proof on upstream main (first proved by @xor2k in PR #70214, the file on main
being the shorter proof merged in batch PR #306261 by @scsa007316), copied below with renamed
namespaces. Its summary follows. Part (ii), the vertex count, is Part 6 at the end.

## Part (i)

We prove that for `n >= 3`, the regular `n`-gon cut by `k` internal `n`-gons contains a
non-simple (triple) intersection if and only if `n in {3, 4, 6}`:

1. **Sufficiency (`n in {3, 4, 6}`)**: Explicit rational triple intersections:
   * `n = 3, k = 5`: segments `(3, 0), (5, 0), (2, 1)` meet at parameters `(5/6, 1/2, 1/4)`.
   * `n = 4, k = 5`: segments `(4, 0), (5, 0), (3, 1)` meet at parameters `(5/6, 2/3, 1/9)`.
   * `n = 6, k = 9`: segments `(5, 0), (9, 0), (2, 1)` meet at parameters `(9/10, 1/2, 1/4)`.

2. **Necessity (`n >= 5 → n = 6`)**:
   * **Separation**: For `n >= 5`, taking dot product with `V_{i+1}` shows that every point on
     segment `(j, i)` has dot product `> cos(2*pi/n)`, whereas every point on segment `(j', i')`
     with `i' ∉ {i-1, i, i+1} (mod n)` has dot product `< cos(2*pi/n)`. Thus three concurrent
     segments can involve at most two consecutive side indices `{i, i + 1}`.
   * **Symmetry reduction**: Rotating by `-i` (and reflecting across `V_1` if two segments lie
     at `i + 1`) reduces any triple intersection to either `(0, 0, 0)` or `(0, 0, 1)`.
   * **Determinant factorization**:
     - For `(0, 0, 0)`, the `3 x 3` concurrence determinant is
       `4 * (c - 1)^3 * (c + 1) * (t1 - t2) * (t2 - t3) * (t3 - t1) != 0`.
     - For `(0, 0, 1)`, the `3 x 3` concurrence determinant is
       `4 * (c - 1)^3 * (c + 1) * (t1 - t2) * (P(t1, t2, t3) + 2 * t3 * (1 - t1) * (1 - t2) * c) = 0`,
       where `c = cos(2*pi/n)`. Since `t1 != t2` and `t1, t2, t3 in (0, 1) ∩ ℚ`, we deduce
       `cos(2*pi/n) in ℚ`.
   * **Niven's theorem**: Using the monic Chebyshev polynomials `cheb n in ℤ[X]` satisfying
     `cheb n (2 * cos θ) = 2 * cos(n * θ)`, the rational root theorem forces `2 * cos(2*pi/n) in ℤ`.
     Since `n >= 5`, `0 < 2 * cos(2*pi/n) < 2`, hence `cos(2*pi/n) = 1/2`, so `n = 6`.
-/

namespace OMA.A357235C2Proof

open OMA.S_oeis_a357235_c2

/-! ### Part 1: Niven's Theorem for `cos(2*pi/n)` (`n >= 5`) -/

private noncomputable def cheb : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * cheb (m + 1) - cheb m

private lemma cheb_eval (m : ℕ) (θ : ℝ) :
    Polynomial.aeval (2 * Real.cos θ) (cheb m) = 2 * Real.cos ((m : ℝ) * θ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => rw [cheb, Polynomial.aeval_C]; simp
    | 1 => simp [cheb]
    | k + 2 =>
      unfold cheb
      rw [map_sub, map_mul, Polynomial.aeval_X, ih (k + 1) (by omega), ih k (by omega)]
      have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

private lemma cheb_monic_deg (m : ℕ) (hm : 1 ≤ m) :
    (cheb m).Monic ∧ (cheb m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 =>
      exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | 2 =>
      have h2 : cheb 2 = Polynomial.X * Polynomial.X - Polynomial.C 2 := rfl
      rw [h2]
      have hxx : (Polynomial.X * Polynomial.X : Polynomial ℤ).Monic :=
        Polynomial.monic_X.mul Polynomial.monic_X
      have hdeg : (Polynomial.X * Polynomial.X : Polynomial ℤ).natDegree = 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero) (Polynomial.X_ne_zero),
          Polynomial.natDegree_X]
      have hlt : (Polynomial.C (2 : ℤ)).natDegree < (Polynomial.X * Polynomial.X : Polynomial ℤ).natDegree := by
        rw [Polynomial.natDegree_C, hdeg]; omega
      exact ⟨hxx.sub_of_left (Polynomial.degree_lt_degree hlt),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]⟩
    | k + 3 =>
      have hdef : cheb (k + 3) = Polynomial.X * cheb (k + 2) - cheb (k + 1) := rfl
      rw [hdef]
      rcases ih (k + 2) (by omega) (by omega) with ⟨hm2, hd2⟩
      rcases ih (k + 1) (by omega) (by omega) with ⟨_, hd1⟩
      have hmul_monic : (Polynomial.X * cheb (k + 2)).Monic := Polynomial.monic_X.mul hm2
      have hmul_deg : (Polynomial.X * cheb (k + 2)).natDegree = k + 3 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm2.ne_zero, Polynomial.natDegree_X, hd2]
        omega
      have hlt : (cheb (k + 1)).natDegree < (Polynomial.X * cheb (k + 2)).natDegree := by
        rw [hd1, hmul_deg]; omega
      exact ⟨hmul_monic.sub_of_left (Polynomial.degree_lt_degree hlt),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]⟩

private lemma int_of_monic_rat_root (P : Polynomial ℤ) (hmon : P.Monic) (r : ℚ)
    (hroot : Polynomial.aeval r P = 0) : ∃ z : ℤ, r = (z : ℚ) := by
  have hden : r.den = 1 := by
    by_contra hne
    have hden_pos : 0 < r.den := r.pos
    have hden_gt : 1 < r.den := by omega
    set d := P.natDegree
    have hsum : (∑ i ∈ Finset.range (d + 1), (P.coeff i : ℚ) * r ^ i) = 0 := by
      have h := Polynomial.aeval_eq_sum_range (p := P) (x := r)
      rw [hroot] at h
      simpa only [zsmul_eq_mul, d] using h.symm
    set rn := r.num
    set rd := r.den
    have hr_eq : r = (rn : ℚ) / (rd : ℚ) := r.num_div_den.symm
    have hmul := congrArg (fun x : ℚ => x * (rd : ℚ) ^ d) hsum
    simp only [zero_mul, Finset.sum_mul] at hmul
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (P.coeff i : ℚ) * r ^ i * (rd : ℚ) ^ d =
        ((P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i) : ℤ) : ℚ) := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hden0 : (rd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
      rw [hr_eq, div_pow]
      push_cast
      have hpow : (rd : ℚ) ^ d = (rd : ℚ) ^ i * (rd : ℚ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      rw [hpow]
      field_simp [hden0]
    rw [Finset.sum_congr rfl hterm, ← Int.cast_sum] at hmul
    have hsumZ : ∑ i ∈ Finset.range (d + 1), P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i) = 0 :=
      Int.cast_injective hmul
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      show P.coeff d = 1 from hmon.coeff_natDegree, one_mul] at hsumZ
    have hdvd_sum : (rd : ℤ) ∣ ∑ i ∈ Finset.range d, P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have h1 : (rd : ℤ) ∣ (rd : ℤ) ^ (d - i) := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_right h1 _
    have hdvd_pow : (rd : ℤ) ∣ rn ^ d := by
      have : rn ^ d = -(∑ i ∈ Finset.range d, P.coeff i * rn ^ i * (rd : ℤ) ^ (d - i)) := by
        linarith
      rw [this]
      exact dvd_neg.mpr hdvd_sum
    have hnat : rd ∣ rn.natAbs ^ d := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_pow
      simpa only [Int.natAbs_natCast, Int.natAbs_pow] using h1
    have hcop : Nat.Coprime rd (rn.natAbs ^ d) := (r.reduced.symm).pow_right d
    have := hcop.dvd_of_dvd_mul_left (show rd ∣ rn.natAbs ^ d * 1 by simpa using hnat)
    have := Nat.eq_one_of_dvd_one this
    omega
  exact ⟨r.num, by rw [← r.num_div_den, hden]; simp⟩

private lemma niven_cos_two_pi_div (n : ℕ) (hn : 5 ≤ n)
    (q : ℚ) (hq : Real.cos (2 * Real.pi / (n : ℝ)) = (q : ℝ)) : n = 6 := by
  set P : Polynomial ℤ := cheb n - Polynomial.C 2
  rcases cheb_monic_deg n (by omega) with ⟨hmon, hdeg⟩
  have hPmon : P.Monic := by
    have hlt : (Polynomial.C (2 : ℤ)).natDegree < (cheb n).natDegree := by
      rw [Polynomial.natDegree_C, hdeg]; omega
    exact hmon.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hrootR : Polynomial.aeval ((2 * q : ℚ) : ℝ) P = 0 := by
    have h2q : ((2 * q : ℚ) : ℝ) = 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
      push_cast; rw [hq]
    rw [h2q]
    dsimp only [P]
    rw [map_sub, cheb_eval, Polynomial.aeval_C]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hn0, Real.cos_two_pi]
    simp only [eq_intCast, Int.cast_ofNat]
    ring
  have hrootQ : Polynomial.aeval (2 * q) P = 0 := by
    have hmap : ((Polynomial.aeval (2 * q) P : ℚ) : ℝ) = Polynomial.aeval ((2 * q : ℚ) : ℝ) P := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      simp only [zsmul_eq_mul]
      push_cast
      rfl
    exact Rat.cast_injective (by rw [hmap, hrootR, Rat.cast_zero])
  rcases int_of_monic_rat_root P hPmon (2 * q) hrootQ with ⟨z, hz⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt : 2 * Real.pi / (n : ℝ) < Real.pi / 2 := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < 1 := by
    have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, by linarith⟩ hθ_pos
    simpa [Real.cos_zero] using h1
  have hzR : (z : ℝ) = 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hz
    push_cast at this
    linarith [this, hq]
  have hz1 : z = 1 := by
    have hlt1 : (0 : ℝ) < (z : ℝ) := by linarith
    have hlt2 : (z : ℝ) < 2 := by linarith
    have h1 : (0 : ℤ) < z := by exact_mod_cast hlt1
    have h2 : z < 2 := by exact_mod_cast hlt2
    omega
  have hcos_half : Real.cos (2 * Real.pi / (n : ℝ)) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; subst hz1; linarith
  have hθ_eq : 2 * Real.pi / (n : ℝ) = Real.pi / 3 :=
    Real.strictAntiOn_cos.injOn ⟨le_of_lt hθ_pos, by linarith⟩
      ⟨by linarith, by linarith⟩ hcos_half
  have hn_eq : (n : ℝ) = 6 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := (div_eq_div_iff hn0 (by norm_num : (3 : ℝ) ≠ 0)).mp hθ_eq
    nlinarith [Real.pi_pos]
  exact_mod_cast hn_eq

/-! ### Part 2: Geometric helpers, rotation/reflection symmetry, and separation -/

private lemma regVertex_periodic (n i : ℕ) : regVertex n (i + n) = regVertex n i := by
  unfold regVertex
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have harg : 2 * Real.pi * ((i + n : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi * (i : ℝ) / (n : ℝ) + 2 * Real.pi := by
      push_cast; field_simp [hnR]
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma regVertex_mod (n i : ℕ) : regVertex n (i % n) = regVertex n i := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hdiv : i = i % n + n * (i / n) := (Nat.mod_add_div i n).symm
    conv_rhs => rw [hdiv]
    induction (i / n) with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, regVertex_periodic, ih]

private lemma divPoint_mod (n k j i : ℕ) : divPoint n k j (i % n) = divPoint n k j i := by
  unfold divPoint
  have h1 : (i % n + 1) % n = (i + 1) % n := by simp [Nat.add_mod]
  rw [regVertex_mod n i, ← regVertex_mod n (i % n + 1), h1, regVertex_mod n (i + 1)]

private lemma onInternalSeg_mod (n k j i : ℕ) (p : ℝ × ℝ) :
    OnInternalSeg n k j (i % n) p ↔ OnInternalSeg n k j i p := by
  unfold OnInternalSeg
  have h1 : (i % n + 1) % n = (i + 1) % n := by simp [Nat.add_mod]
  rw [divPoint_mod n k j i, ← divPoint_mod n k j (i % n + 1), h1, divPoint_mod n k j (i + 1)]

private noncomputable def rot2 (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

private lemma rot2_lerp2 (θ t : ℝ) (p q : ℝ × ℝ) :
    rot2 θ (lerp2 t p q) = lerp2 t (rot2 θ p) (rot2 θ q) := by
  unfold rot2 lerp2; ext <;> ring

private lemma rot2_regVertex (n r i : ℕ) :
    rot2 (2 * Real.pi * (r : ℝ) / (n : ℝ)) (regVertex n i) = regVertex n (i + r) := by
  unfold rot2 regVertex
  have harg : 2 * Real.pi * ((i + r : ℕ) : ℝ) / (n : ℝ) =
      2 * Real.pi * (r : ℝ) / (n : ℝ) + 2 * Real.pi * (i : ℝ) / (n : ℝ) := by
    push_cast; ring
  rw [harg, Real.cos_add, Real.sin_add]

private lemma onInternalSeg_rot (n k j i r : ℕ) (p : ℝ × ℝ)
    (h : OnInternalSeg n k j i p) :
    OnInternalSeg n k j (i + r) (rot2 (2 * Real.pi * (r : ℝ) / (n : ℝ)) p) := by
  rcases h with ⟨u, hu0, hu1, rfl⟩
  refine ⟨u, hu0, hu1, ?_⟩
  rw [rot2_lerp2]
  unfold divPoint
  rw [rot2_lerp2, rot2_lerp2, rot2_regVertex, rot2_regVertex, rot2_regVertex]
  have h1 : i + 1 + r = i + r + 1 := by omega
  have h2 : i + 1 + 1 + r = i + r + 1 + 1 := by omega
  rw [h1, h2]

private noncomputable def refl2 (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 + Real.sin θ * p.2, Real.sin θ * p.1 - Real.cos θ * p.2)

private lemma refl2_lerp2 (θ t : ℝ) (p q : ℝ × ℝ) :
    refl2 θ (lerp2 t p q) = lerp2 t (refl2 θ p) (refl2 θ q) := by
  unfold refl2 lerp2; ext <;> ring

private lemma lerp2_symm (t : ℝ) (p q : ℝ × ℝ) :
    lerp2 t p q = lerp2 (1 - t) q p := by
  unfold lerp2; ext <;> ring

private lemma refl2_regVertex (n m i : ℕ) (hi : i ≤ m) :
    refl2 (2 * Real.pi * (m : ℝ) / (n : ℝ)) (regVertex n i) = regVertex n (m - i) := by
  unfold refl2 regVertex
  have harg : 2 * Real.pi * ((m - i : ℕ) : ℝ) / (n : ℝ) =
      2 * Real.pi * (m : ℝ) / (n : ℝ) - 2 * Real.pi * (i : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hi]; ring
  rw [harg, Real.cos_sub, Real.sin_sub]

private lemma onInternalSeg_refl_01 {n k j : ℕ} (_hn : 4 ≤ n) (_hj1 : 1 ≤ j) (hjk : j ≤ k)
    (p : ℝ × ℝ) :
    (OnInternalSeg n k j 0 p →
      OnInternalSeg n k (k + 1 - j) 1 (refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) p)) ∧
    (OnInternalSeg n k j 1 p →
      OnInternalSeg n k (k + 1 - j) 0 (refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) p)) := by
  have ht : 1 - (j : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 - j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega)]
    field_simp [hk0]
  have hr0 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 0) = regVertex n 3 := by
    simpa using refl2_regVertex n 3 0 (by omega)
  have hr1 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 1) = regVertex n 2 := by
    simpa using refl2_regVertex n 3 1 (by omega)
  have hr2 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 2) = regVertex n 1 := by
    simpa using refl2_regVertex n 3 2 (by omega)
  have hr3 : refl2 (2 * Real.pi * (3 : ℝ) / (n : ℝ)) (regVertex n 3) = regVertex n 0 := by
    simpa using refl2_regVertex n 3 3 (by omega)
  constructor
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨1 - u, by linarith, by linarith, ?_⟩
    rw [refl2_lerp2, lerp2_symm u]
    unfold divPoint
    rw [refl2_lerp2, refl2_lerp2, hr0, hr1, hr2]
    rw [lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), ht]
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨1 - u, by linarith, by linarith, ?_⟩
    rw [refl2_lerp2, lerp2_symm u]
    unfold divPoint
    rw [refl2_lerp2, refl2_lerp2, hr1, hr2, hr3]
    rw [lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), lerp2_symm ((j : ℝ) / ((k + 1 : ℕ) : ℝ)), ht]

/-- Separation lemma: for `n >= 5`, two internal segments `(j1, 0)` and `(j2, i)` with
`2 <= i <= n - 2` are completely disjoint. -/
private lemma disjoint_nonadj {n k j1 j2 i : ℕ} (hn : 5 ≤ n)
    (hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (hj2 : 1 ≤ j2) (hj2k : j2 ≤ k)
    (hi2 : 2 ≤ i) (hin : i ≤ n - 2) (p : ℝ × ℝ)
    (h1 : OnInternalSeg n k j1 0 p) (h2 : OnInternalSeg n k j2 i p) : False := by
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [θ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  -- Take dot product with u = regVertex n 1 = (cos θ, sin θ)
  let dot1 : ℝ × ℝ → ℝ := fun q => Real.cos θ * q.1 + Real.sin θ * q.2
  have hdot_lerp : ∀ t q1 q2, dot1 (lerp2 t q1 q2) = (1 - t) * dot1 q1 + t * dot1 q2 := by
    intro t q1 q2; dsimp only [dot1, lerp2]; ring
  have hdot_vert : ∀ m : ℕ, dot1 (regVertex n m) = Real.cos (((m : ℝ) - 1) * θ) := by
    intro m
    dsimp only [dot1, regVertex]
    have harg : ((m : ℝ) - 1) * θ = 2 * Real.pi * (m : ℝ) / (n : ℝ) - θ := by
      dsimp only [θ]; ring
    rw [harg, Real.cos_sub]; ring
  -- For any point on segment (j1, 0), dot1 p > cos θ
  have hp_gt : Real.cos θ < dot1 p := by
    rcases h1 with ⟨u, hu0, hu1, rfl⟩
    rw [hdot_lerp]
    unfold divPoint
    rw [hdot_lerp, hdot_lerp, hdot_vert 0, hdot_vert 1, hdot_vert 2]
    have hc0 : Real.cos (((0 : ℕ) : ℝ) - 1 * θ) = Real.cos θ := by simp
    have h0 : (((0 : ℕ) : ℝ) - 1) * θ = -θ := by ring
    have h1' : (((1 : ℕ) : ℝ) - 1) * θ = 0 := by ring
    have h2' : (((2 : ℕ) : ℝ) - 1) * θ = θ := by push_cast; ring
    rw [h0, h1', h2', Real.cos_neg, Real.cos_zero]
    set t1 : ℝ := (j1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have ht1_pos : 0 < t1 := by positivity
    have ht1_lt : t1 < 1 := by
      dsimp only [t1]
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : j1 < k + 1)
    have hcos_lt1 : Real.cos θ < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩ hθ_pos
      simpa [Real.cos_zero] using this
    have hcoeff : 0 < (1 - u) * t1 + u * (1 - t1) := by nlinarith
    have hdiff : (1 - u) * ((1 - t1) * Real.cos θ + t1 * 1) + u * ((1 - t1) * 1 + t1 * Real.cos θ) - Real.cos θ =
        (1 - Real.cos θ) * ((1 - u) * t1 + u * (1 - t1)) := by ring
    have hprod : 0 < (1 - Real.cos θ) * ((1 - u) * t1 + u * (1 - t1)) :=
      mul_pos (sub_pos.mpr hcos_lt1) hcoeff
    linarith
  -- For any vertex m with 2 <= m <= n, dot1 (regVertex n m) <= cos θ,
  -- and strictly < cos θ if 3 <= m <= n - 1.
  have hcos_le : ∀ m : ℕ, 2 ≤ m → m ≤ n → dot1 (regVertex n m) ≤ Real.cos θ := by
    intro m hm2 hmn
    rw [hdot_vert m]
    have h1 : θ ≤ ((m : ℝ) - 1) * θ := by
      have : (1 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      nlinarith
    have h2 : ((m : ℝ) - 1) * θ ≤ 2 * Real.pi - θ := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hnθ : (n : ℝ) * θ = 2 * Real.pi := by
        dsimp only [θ]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      nlinarith
    by_cases hpi : ((m : ℝ) - 1) * θ ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, hpi⟩ h1
    · push Not at hpi
      have hsym : Real.cos (((m : ℝ) - 1) * θ) = Real.cos (2 * Real.pi - ((m : ℝ) - 1) * θ) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_lt_mid : ∀ m : ℕ, 3 ≤ m → m ≤ n - 1 → dot1 (regVertex n m) < Real.cos θ := by
    intro m hm3 hmn
    rw [hdot_vert m]
    have h1 : θ < ((m : ℝ) - 1) * θ := by
      have : (2 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      nlinarith
    have h2 : ((m : ℝ) - 1) * θ < 2 * Real.pi - θ := by
      have : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
        linarith
      have hnθ : (n : ℝ) * θ = 2 * Real.pi := by
        dsimp only [θ]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      nlinarith
    by_cases hpi : ((m : ℝ) - 1) * θ ≤ Real.pi
    · exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, hpi⟩ h1
    · push Not at hpi
      have hsym : Real.cos (((m : ℝ) - 1) * θ) = Real.cos (2 * Real.pi - ((m : ℝ) - 1) * θ) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  -- For any point on segment (j2, i) (2 <= i <= n - 2), dot1 p < cos θ
  have hp_lt : dot1 p < Real.cos θ := by
    rcases h2 with ⟨u, hu0, hu1, rfl⟩
    rw [hdot_lerp]
    unfold divPoint
    rw [hdot_lerp, hdot_lerp]
    have hvi : dot1 (regVertex n i) ≤ Real.cos θ := hcos_le i hi2 (by omega)
    have hvi1 : dot1 (regVertex n (i + 1)) < Real.cos θ := hcos_lt_mid (i + 1) (by omega) (by omega)
    have hvi2 : dot1 (regVertex n (i + 2)) ≤ Real.cos θ := hcos_le (i + 2) (by omega) (by omega)
    set t2 : ℝ := (j2 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have ht2_pos : 0 < t2 := by positivity
    have ht2_lt : t2 < 1 := by
      dsimp only [t2]
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : j2 < k + 1)
    have hseg1 : (1 - t2) * dot1 (regVertex n i) + t2 * dot1 (regVertex n (i + 1)) < Real.cos θ := by
      nlinarith
    have hseg2 : (1 - t2) * dot1 (regVertex n (i + 1)) + t2 * dot1 (regVertex n (i + 1 + 1)) < Real.cos θ := by
      have : i + 1 + 1 = i + 2 := by omega
      rw [this]
      nlinarith
    nlinarith
  linarith

/-! ### Part 3: Line equations and `3 x 3` concurrence determinant -/

private lemma line_eq_of_onSeg {p q r : ℝ × ℝ} {u : ℝ} (hr : r = lerp2 u p q) :
    (p.2 - q.2) * r.1 + (q.1 - p.1) * r.2 + (p.1 * q.2 - p.2 * q.1) = 0 := by
  rw [hr]; unfold lerp2; ring

private lemma det3_eq_zero_of_concurrent {A1 B1 C1 A2 B2 C2 A3 B3 C3 x y : ℝ}
    (h1 : A1 * x + B1 * y + C1 = 0)
    (h2 : A2 * x + B2 * y + C2 = 0)
    (h3 : A3 * x + B3 * y + C3 = 0) :
    A1 * (B2 * C3 - B3 * C2) - B1 * (A2 * C3 - A3 * C2) + C1 * (A2 * B3 - A3 * B2) = 0 := by
  linear_combination (A2 * B3 - A3 * B2) * h1 + (A3 * B1 - A1 * B3) * h2 + (A1 * B2 - A2 * B1) * h3

private lemma regVertex_zero (n : ℕ) : regVertex n 0 = (1, 0) := by
  unfold regVertex; simp

private lemma regVertex_one (n : ℕ) :
    regVertex n 1 = (Real.cos (2 * Real.pi / (n : ℝ)), Real.sin (2 * Real.pi / (n : ℝ))) := by
  unfold regVertex; simp

private lemma regVertex_two (n : ℕ) :
    let c := Real.cos (2 * Real.pi / (n : ℝ))
    let s := Real.sin (2 * Real.pi / (n : ℝ))
    regVertex n 2 = (2 * c ^ 2 - 1, 2 * s * c) := by
  unfold regVertex
  have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / (n : ℝ) = 2 * (2 * Real.pi / (n : ℝ)) := by
    push_cast; ring
  rw [harg, Real.cos_two_mul, Real.sin_two_mul]

private lemma regVertex_three (n : ℕ) :
    let c := Real.cos (2 * Real.pi / (n : ℝ))
    let s := Real.sin (2 * Real.pi / (n : ℝ))
    regVertex n 3 = (4 * c ^ 3 - 3 * c, s * (4 * c ^ 2 - 1)) := by
  unfold regVertex
  have harg : 2 * Real.pi * ((3 : ℕ) : ℝ) / (n : ℝ) =
      2 * (2 * Real.pi / (n : ℝ)) + 2 * Real.pi / (n : ℝ) := by
    push_cast; ring
  rw [harg, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  have hsc : Real.sin (2 * Real.pi / (n : ℝ)) ^ 2 = 1 - Real.cos (2 * Real.pi / (n : ℝ)) ^ 2 :=
    Real.sin_sq _
  ext
  · linear_combination -2 * Real.cos (2 * Real.pi / (n : ℝ)) * hsc
  · ring

-- shorter proof of `no_triple_000` adapted from merged proofs/oeis-a357254.lean
private lemma no_triple_000 {n k j1 j2 j3 : ℕ} (hn : 3 ≤ n)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) (p : ℝ × ℝ)
    (hp1 : OnInternalSeg n k j1 0 p)
    (hp2 : OnInternalSeg n k j2 0 p)
    (hp3 : OnInternalSeg n k j3 0 p) : False := by
  rcases hp1 with ⟨u1, _, _, hr1⟩
  rcases hp2 with ⟨u2, _, _, hr2⟩
  rcases hp3 with ⟨u3, _, _, hr3⟩
  have hl1 := line_eq_of_onSeg hr1
  have hl2 := line_eq_of_onSeg hr2
  have hl3 := line_eq_of_onSeg hr3
  have hdet := det3_eq_zero_of_concurrent hl1 hl2 hl3
  unfold divPoint lerp2 at hdet
  rw [regVertex_zero, regVertex_one, regVertex_two] at hdet
  set c := Real.cos (2 * Real.pi / (n : ℝ))
  set s := Real.sin (2 * Real.pi / (n : ℝ))
  set t1 := (j1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t2 := (j2 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t3 := (j3 : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hfact : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) * (t2 - t3) * (t3 - t1) = 0 := by
    dsimp only at hdet
    linear_combination -hdet + 4 * (c - 1) ^ 2 * (t1 - t2) * (t2 - t3) * (t3 - t1) * hsc
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt_pi : 2 * Real.pi / (n : ℝ) < Real.pi := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hc_lt1 : c < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩ hθ_pos
    simpa [c, Real.cos_zero] using this
  have hc_gt : -1 < c := by
    have := Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
      (Set.right_mem_Icc.mpr (le_of_lt Real.pi_pos)) hθ_lt_pi
    simpa [c, Real.cos_pi] using this
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht12 : t1 ≠ t2 := by
    intro h; apply h12; exact_mod_cast (div_left_inj' hk0).mp h
  have ht23 : t2 ≠ t3 := by
    intro h; apply h23; exact_mod_cast (div_left_inj' hk0).mp h
  have ht31 : t3 ≠ t1 := by
    intro h; apply h13; exact_mod_cast ((div_left_inj' hk0).mp h).symm
  have hne : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) * (t2 - t3) * (t3 - t1) ≠ 0 := by
    apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
    · norm_num
    · exact pow_ne_zero 3 (by linarith)
    · linarith
    · exact sub_ne_zero.mpr ht12
    · exact sub_ne_zero.mpr ht23
    · exact sub_ne_zero.mpr ht31
  exact hne hfact

-- shorter proof of `cos_rat_of_triple_001` adapted from merged proofs/oeis-a357254.lean
private lemma cos_rat_of_triple_001 {n k j1 j2 j3 : ℕ} (hn : 3 ≤ n)
    (_hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (_hj2 : 1 ≤ j2) (hj2k : j2 ≤ k)
    (hj3 : 1 ≤ j3) (_hj3k : j3 ≤ k) (h12 : j1 ≠ j2) (p : ℝ × ℝ)
    (hp1 : OnInternalSeg n k j1 0 p)
    (hp2 : OnInternalSeg n k j2 0 p)
    (hp3 : OnInternalSeg n k j3 1 p) :
    ∃ q : ℚ, Real.cos (2 * Real.pi / (n : ℝ)) = (q : ℝ) := by
  rcases hp1 with ⟨u1, _, _, hr1⟩
  rcases hp2 with ⟨u2, _, _, hr2⟩
  rcases hp3 with ⟨u3, _, _, hr3⟩
  have hl1 := line_eq_of_onSeg hr1
  have hl2 := line_eq_of_onSeg hr2
  have hl3 := line_eq_of_onSeg hr3
  have hdet := det3_eq_zero_of_concurrent hl1 hl2 hl3
  unfold divPoint lerp2 at hdet
  rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three] at hdet
  set c := Real.cos (2 * Real.pi / (n : ℝ))
  set s := Real.sin (2 * Real.pi / (n : ℝ))
  set t1 := (j1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t2 := (j2 : ℝ) / ((k + 1 : ℕ) : ℝ)
  set t3 := (j3 : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set Pval : ℝ := (1 - t3 + t3 ^ 2) - (1 - t3) * (t1 + t2) + (1 - 2 * t3) * t1 * t2
  have hfact : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) *
      (Pval + 2 * t3 * (1 - t1) * (1 - t2) * c) = 0 := by
    dsimp only at hdet
    dsimp only [Pval]
    linear_combination hdet +
      4 * (c - 1) ^ 2 * (t1 - t2) *
        (((1 - t3 + t3 ^ 2) - (1 - t3) * (t1 + t2) + (1 - 2 * t3) * t1 * t2) +
         2 * t3 * (1 - t1) * (1 - t2) * c) * hsc
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt_pi : 2 * Real.pi / (n : ℝ) < Real.pi := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hc_lt1 : c < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩ hθ_pos
    simpa [c, Real.cos_zero] using this
  have hc_gt : -1 < c := by
    have := Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt_pi⟩
      (Set.right_mem_Icc.mpr (le_of_lt Real.pi_pos)) hθ_lt_pi
    simpa [c, Real.cos_pi] using this
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht12 : t1 ≠ t2 := by
    intro h; apply h12; exact_mod_cast (div_left_inj' hk0).mp h
  have hpre_ne : 4 * (c - 1) ^ 3 * (c + 1) * (t1 - t2) ≠ 0 := by
    apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
    · norm_num
    · exact pow_ne_zero 3 (by linarith)
    · linarith
    · exact sub_ne_zero.mpr ht12
  have hlin : Pval + 2 * t3 * (1 - t1) * (1 - t2) * c = 0 :=
    (mul_eq_zero.mp hfact).resolve_left hpre_ne
  have ht1_lt : t1 < 1 := by
    dsimp only [t1]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : j1 < k + 1)
  have ht2_lt : t2 < 1 := by
    dsimp only [t2]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : j2 < k + 1)
  have ht3_pos : 0 < t3 := by positivity
  have hden_pos : 0 < 2 * t3 * (1 - t1) * (1 - t2) := by
    have h1 : 0 < 1 - t1 := by linarith
    have h2 : 0 < 1 - t2 := by linarith
    positivity
  set q1 : ℚ := (j1 : ℚ) / ((k + 1 : ℕ) : ℚ)
  set q2 : ℚ := (j2 : ℚ) / ((k + 1 : ℕ) : ℚ)
  set q3 : ℚ := (j3 : ℚ) / ((k + 1 : ℕ) : ℚ)
  refine ⟨-((1 - q3 + q3 ^ 2) - (1 - q3) * (q1 + q2) + (1 - 2 * q3) * q1 * q2) /
      (2 * q3 * (1 - q1) * (1 - q2)), ?_⟩
  have hq1 : (q1 : ℝ) = t1 := by dsimp only [q1, t1]; push_cast; rfl
  have hq2 : (q2 : ℝ) = t2 := by dsimp only [q2, t2]; push_cast; rfl
  have hq3 : (q3 : ℝ) = t3 := by dsimp only [q3, t3]; push_cast; rfl
  push_cast
  rw [hq1, hq2, hq3]
  exact eq_div_of_mul_eq (ne_of_gt hden_pos) (by dsimp only [Pval] at hlin; linarith)

/-! ### Part 4: Explicit witnesses for `n = 3, 4, 6` -/

private lemma witness_3 : HasNonSimpleIntersection 3 := by
  have hc : Real.cos (2 * Real.pi / (3 : ℝ)) = -1 / 2 := by
    rw [show 2 * Real.pi / (3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  set s := Real.sin (2 * Real.pi / (3 : ℝ))
  refine ⟨5, lerp2 (5 / 6) (divPoint 3 5 3 0) (divPoint 3 5 3 1),
    3, 5, 2, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨5 / 6, by norm_num, by norm_num, rfl⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring

private lemma witness_4 : HasNonSimpleIntersection 4 := by
  have hc : Real.cos (2 * Real.pi / (4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi / (4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  refine ⟨5, lerp2 (5 / 6) (divPoint 4 5 4 0) (divPoint 4 5 4 1),
    4, 5, 3, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨5 / 6, by norm_num, by norm_num, rfl⟩
  · refine ⟨2 / 3, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring
  · refine ⟨1 / 9, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring

private lemma witness_6 : HasNonSimpleIntersection 6 := by
  have hc : Real.cos (2 * Real.pi / (6 : ℝ)) = 1 / 2 := by
    rw [show 2 * Real.pi / (6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  refine ⟨9, lerp2 (9 / 10) (divPoint 6 9 5 0) (divPoint 6 9 5 1),
    5, 9, 2, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨9 / 10, by norm_num, by norm_num, rfl⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    unfold divPoint lerp2
    rw [regVertex_zero, regVertex_one, regVertex_two, regVertex_three]
    simp only [Nat.cast_ofNat, hc]
    ext <;> ring

/-! ### Part 5: Main Theorem -/

private lemma adj_mod_of_intersect {n k j1 j2 : ℕ} {i1 i2 : Fin n} (hn : 5 ≤ n)
    (hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (hj2 : 1 ≤ j2) (hj2k : j2 ≤ k) (p : ℝ × ℝ)
    (h1 : OnInternalSeg n k j1 i1.1 p) (h2 : OnInternalSeg n k j2 i2.1 p) :
    (i2.1 + n - i1.1) % n = 0 ∨ (i2.1 + n - i1.1) % n = 1 ∨ (i2.1 + n - i1.1) % n = n - 1 := by
  set d := (i2.1 + n - i1.1) % n
  have hd_lt : d < n := Nat.mod_lt _ (by omega)
  by_contra hnot
  have hd2 : 2 ≤ d := by omega
  have hdn : d ≤ n - 2 := by omega
  -- Rotate by n - i1.1 so i1 becomes 0 (mod n) and i2 becomes d (mod n)
  set r := n - i1.1
  have hr1 := onInternalSeg_rot n k j1 i1.1 r p h1
  have hr2 := onInternalSeg_rot n k j2 i2.1 r p h2
  rw [← onInternalSeg_mod n k j1 (i1.1 + r)] at hr1
  rw [← onInternalSeg_mod n k j2 (i2.1 + r)] at hr2
  have h0 : (i1.1 + r) % n = 0 := by
    have : i1.1 + r = n := by omega
    rw [this, Nat.mod_self]
  have hd_eq : (i2.1 + r) % n = d := by
    have : i2.1 + r = i2.1 + n - i1.1 := by omega
    rw [this]
  rw [h0] at hr1
  rw [hd_eq] at hr2
  exact disjoint_nonadj hn hj1 hj1k hj2 hj2k hd2 hdn _ hr1 hr2

theorem main_proof :
    ∀ n : ℕ, 3 ≤ n → (HasNonSimpleIntersection n ↔ n = 3 ∨ n = 4 ∨ n = 6) := by
  intro n hn
  constructor
  · intro h
    by_cases hn5 : n < 5
    · omega
    · have hn_ge5 : 5 ≤ n := by omega
      right; right
      rcases h with ⟨k, p, j1, j2, j3, i1, i2, i3, hk1,
        hj1, hj1k, hj2, hj2k, hj3, hj3k, hne12, hne13, hne23, hp1, hp2, hp3⟩
      -- Rotate by r = n - i1.1 so i1 becomes 0 mod n
      set r := n - i1.1
      set p' := rot2 (2 * Real.pi * (r : ℝ) / (n : ℝ)) p
      have h1' : OnInternalSeg n k j1 0 p' := by
        have h := onInternalSeg_rot n k j1 i1.1 r p hp1
        rw [← onInternalSeg_mod] at h
        have h0 : (i1.1 + r) % n = 0 := by rw [show i1.1 + r = n by omega, Nat.mod_self]
        rwa [h0] at h
      set d2 := (i2.1 + n - i1.1) % n
      set d3 := (i3.1 + n - i1.1) % n
      have h2' : OnInternalSeg n k j2 d2 p' := by
        have h := onInternalSeg_rot n k j2 i2.1 r p hp2
        rw [← onInternalSeg_mod] at h
        have hd : (i2.1 + r) % n = d2 := by rw [show i2.1 + r = i2.1 + n - i1.1 by omega]
        rwa [hd] at h
      have h3' : OnInternalSeg n k j3 d3 p' := by
        have h := onInternalSeg_rot n k j3 i3.1 r p hp3
        rw [← onInternalSeg_mod] at h
        have hd : (i3.1 + r) % n = d3 := by rw [show i3.1 + r = i3.1 + n - i1.1 by omega]
        rwa [hd] at h
      have ha12 := adj_mod_of_intersect hn_ge5 hj1 hj1k hj2 hj2k p hp1 hp2
      have ha13 := adj_mod_of_intersect hn_ge5 hj1 hj1k hj3 hj3k p hp1 hp3
      have ha23 := adj_mod_of_intersect hn_ge5 hj2 hj2k hj3 hj3k p hp2 hp3
      -- Helper to conclude n = 6 from (0, 0, 1) triple
      have from_001 : ∀ a b c : ℕ, 1 ≤ a → a ≤ k → 1 ≤ b → b ≤ k → 1 ≤ c → c ≤ k →
          a ≠ b → ∀ q : ℝ × ℝ,
          OnInternalSeg n k a 0 q → OnInternalSeg n k b 0 q → OnInternalSeg n k c 1 q → n = 6 := by
        intro a b c ha1 hak hb1 hbk hc1 hck hab q hqa hqb hqc
        rcases cos_rat_of_triple_001 hn ha1 hak hb1 hbk hc1 hck hab q hqa hqb hqc with ⟨r0, hr0⟩
        exact niven_cos_two_pi_div n hn_ge5 r0 hr0
      -- Helper to conclude n = 6 from (0, 1, 1) triple via reflection
      have from_011 : ∀ a b c : ℕ, 1 ≤ a → a ≤ k → 1 ≤ b → b ≤ k → 1 ≤ c → c ≤ k →
          b ≠ c → ∀ q : ℝ × ℝ,
          OnInternalSeg n k a 0 q → OnInternalSeg n k b 1 q → OnInternalSeg n k c 1 q → n = 6 := by
        intro a b c ha1 hak hb1 hbk hc1 hck hbc q hqa hqb hqc
        have hra := (onInternalSeg_refl_01 (by omega) ha1 hak q).1 hqa
        have hrb := (onInternalSeg_refl_01 (by omega) hb1 hbk q).2 hqb
        have hrc := (onInternalSeg_refl_01 (by omega) hc1 hck q).2 hqc
        exact from_001 (k + 1 - b) (k + 1 - c) (k + 1 - a)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ hrb hrc hra
      -- Helper to conclude n = 6 from any (0, n-1) cases by rotating by +1
      have shift_plus1 : ∀ j q, OnInternalSeg n k j (n - 1) q →
          OnInternalSeg n k j 0 (rot2 (2 * Real.pi * (1 : ℝ) / (n : ℝ)) q) := by
        intro j q hq
        have h := onInternalSeg_rot n k j (n - 1) 1 q hq
        rw [← onInternalSeg_mod] at h
        have h0 : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [h0] at h
        simpa using h
      have mod_sub_eq : ∀ a b : ℕ, a < n → b < n →
          (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
        intro a b ha hb
        split_ifs with h
        · rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hd2_0_iff : d2 = 0 → i2 = i1 := by
        intro h; ext
        have hlt2 := i2.2; have hlt1 := i1.2
        have hm : (i2.1 + n - i1.1) % n = 0 := h
        rw [mod_sub_eq i2.1 i1.1 hlt2 hlt1] at hm
        split_ifs at hm <;> omega
      have hd3_0_iff : d3 = 0 → i3 = i1 := by
        intro h; ext
        have hlt3 := i3.2; have hlt1 := i1.2
        have hm : (i3.1 + n - i1.1) % n = 0 := h
        rw [mod_sub_eq i3.1 i1.1 hlt3 hlt1] at hm
        split_ifs at hm <;> omega
      have hd23_eq : d2 = d3 → i2 = i3 := by
        intro h; ext
        have h2lt : i2.1 < n := i2.2
        have h3lt : i3.1 < n := i3.2
        have h1lt : i1.1 < n := i1.2
        have hm : (i2.1 + n - i1.1) % n = (i3.1 + n - i1.1) % n := h
        rw [mod_sub_eq i2.1 i1.1 h2lt h1lt, mod_sub_eq i3.1 i1.1 h3lt h1lt] at hm
        split_ifs at hm <;> omega
      dsimp only [d2, d3] at h2' h3' hd2_0_iff hd3_0_iff hd23_eq
      rcases ha12 with h20 | h21 | h2m
      · rcases ha13 with h30 | h31 | h3m
        · -- (0, 0, 0)
          have hj12 : j1 ≠ j2 := fun h => hne12 (by rw [h, hd2_0_iff h20])
          have hj13 : j1 ≠ j3 := fun h => hne13 (by rw [h, hd3_0_iff h30])
          have hj23 : j2 ≠ j3 := fun h => hne23 (by rw [h, hd2_0_iff h20, hd3_0_iff h30])
          rw [h20] at h2'; rw [h30] at h3'
          exact absurd (no_triple_000 hn hj12 hj13 hj23 p' h1' h2' h3') id
        · -- (0, 0, 1)
          have hj12 : j1 ≠ j2 := fun h => hne12 (by rw [h, hd2_0_iff h20])
          rw [h20] at h2'; rw [h31] at h3'
          exact from_001 j1 j2 j3 hj1 hj1k hj2 hj2k hj3 hj3k hj12 p' h1' h2' h3'
        · -- (0, 0, n-1) -> shift +1 -> (1, 1, 0)
          have hj12 : j1 ≠ j2 := fun h => hne12 (by rw [h, hd2_0_iff h20])
          rw [h20] at h2'; rw [h3m] at h3'
          exact from_011 j3 j1 j2 hj3 hj3k hj1 hj1k hj2 hj2k hj12 _
            (shift_plus1 j3 p' h3') (by simpa using onInternalSeg_rot n k j1 0 1 p' h1')
            (by simpa using onInternalSeg_rot n k j2 0 1 p' h2')
      · rcases ha13 with h30 | h31 | h3m
        · -- (0, 1, 0)
          have hj13 : j1 ≠ j3 := fun h => hne13 (by rw [h, hd3_0_iff h30])
          rw [h21] at h2'; rw [h30] at h3'
          exact from_001 j1 j3 j2 hj1 hj1k hj3 hj3k hj2 hj2k hj13 p' h1' h3' h2'
        · -- (0, 1, 1)
          have hj23 : j2 ≠ j3 := fun h => hne23 (by rw [h, hd23_eq (h21.trans h31.symm)])
          rw [h21] at h2'; rw [h31] at h3'
          exact from_011 j1 j2 j3 hj1 hj1k hj2 hj2k hj3 hj3k hj23 p' h1' h2' h3'
        · -- (0, 1, n-1): impossible since dist(1, n-1) = 2 (mod n) for n >= 5!
          exfalso
          have h2lt : i2.1 < n := i2.2
          have h3lt : i3.1 < n := i3.2
          have h1lt : i1.1 < n := i1.2
          have hdiff : (i3.1 + n - i2.1) % n = n - 2 := by
            rw [mod_sub_eq i2.1 i1.1 h2lt h1lt] at h21
            rw [mod_sub_eq i3.1 i1.1 h3lt h1lt] at h3m
            rw [mod_sub_eq i3.1 i2.1 h3lt h2lt]
            split_ifs at h21 h3m ⊢ <;> omega
          rcases ha23 with h | h | h <;> omega
      · rcases ha13 with h30 | h31 | h3m
        · -- (0, n-1, 0) -> shift +1 -> (1, 0, 1)
          have hj13 : j1 ≠ j3 := fun h => hne13 (by rw [h, hd3_0_iff h30])
          rw [h2m] at h2'; rw [h30] at h3'
          exact from_011 j2 j1 j3 hj2 hj2k hj1 hj1k hj3 hj3k hj13 _
            (shift_plus1 j2 p' h2') (by simpa using onInternalSeg_rot n k j1 0 1 p' h1')
            (by simpa using onInternalSeg_rot n k j3 0 1 p' h3')
        · -- (0, n-1, 1): impossible since dist(n-1, 1) = 2 (mod n) for n >= 5!
          exfalso
          have h2lt : i2.1 < n := i2.2
          have h3lt : i3.1 < n := i3.2
          have h1lt : i1.1 < n := i1.2
          have hdiff : (i3.1 + n - i2.1) % n = 2 := by
            rw [mod_sub_eq i2.1 i1.1 h2lt h1lt] at h2m
            rw [mod_sub_eq i3.1 i1.1 h3lt h1lt] at h31
            rw [mod_sub_eq i3.1 i2.1 h3lt h2lt]
            split_ifs at h2m h31 ⊢ <;> omega
          rcases ha23 with h | h | h <;> omega
        · -- (0, n-1, n-1) -> shift +1 -> (1, 0, 0)
          have hj23 : j2 ≠ j3 := fun h => hne23 (by rw [h, hd23_eq (h2m.trans h3m.symm)])
          rw [h2m] at h2'; rw [h3m] at h3'
          exact from_001 j2 j3 j1 hj2 hj2k hj3 hj3k hj1 hj1k hj23 _
            (shift_plus1 j2 p' h2') (shift_plus1 j3 p' h3')
            (by simpa using onInternalSeg_rot n k j1 0 1 p' h1')
  · rintro (rfl | rfl | rfl)
    · exact witness_3
    · exact witness_4
    · exact witness_6


/-! ### Part 6 (this edition): the vertex count `T(n, k) = n * k ^ 2 + n`

For `n >= 5` with `n ≠ 6`, let `t_j = j / (k + 1)` and `c = cos(2 pi / n)`.
* Frames: a rotation by a multiple of `2 pi / n` takes side `i` to side `0`; it is injective and
  commutes with `lerp2`, so every question about sides `i, i + 1, i + 2` is one about the
  explicit corners `V_0 = (1, 0), V_1, V_2, V_3`.
* Boundary: the functional `G0 = cos(pi/n) x + sin(pi/n) y` equals `cos(pi/n)` on side `0` and is
  smaller at every other corner. Hence the `n (k + 1)` points `divPoint n k j i` (`0 <= j <= k`,
  the corners being `j = 0`) are distinct, and no point strictly inside an internal segment is
  one of them.
* Same side: segments `(j, i)` and `(j', i)` with `j < j'` meet exactly once, at parameter
  `t_j'` on the first and `t_j` on the second.
* Neighbouring sides: segment `(j, i)` and segment `(j', i + 1)` meet iff `j' < j`, then exactly
  once, at parameter `N / D` on the first, where `D = (1 - t)(1 - S) + t S + 2 c t (1 - S) > 0`,
  `N = (1 - S)(1 - t) + t^2 + 2 c t (1 - S)`, `t = t_j'`, `S = t_j`.
* Other pairs of segments are disjoint (the separation lemma of part (i)).
So the crossing points are indexed by the ordered pairs `j ≠ j'` in `[1, k]` and the sides
`i < n`, and by part (i) (no point on three internal segments) distinct indices give distinct
points. Counting, `T(n, k) = n (k + 1) + n k (k - 1) = n k^2 + n`. -/

/-! #### Frames: a rotation taking side `i` to side `0` -/

private lemma rot2_neg_rot2 (θ : ℝ) (p : ℝ × ℝ) : rot2 (-θ) (rot2 θ p) = p := by
  unfold rot2
  rw [Real.cos_neg, Real.sin_neg]
  have h := Real.sin_sq_add_cos_sq θ
  ext
  · simp only; linear_combination p.1 * h
  · simp only; linear_combination p.2 * h

private lemma frame (n i : ℕ) (hn : 0 < n) : ∃ R : ℝ × ℝ → ℝ × ℝ, Function.Injective R ∧
    (∀ t p q, R (lerp2 t p q) = lerp2 t (R p) (R q)) ∧
    (∀ m m' : ℕ, (i + m) % n = m' % n → R (regVertex n m') = regVertex n m) := by
  refine ⟨rot2 (2 * Real.pi * ((n - i % n : ℕ) : ℝ) / (n : ℝ)), ?_, rot2_lerp2 _, ?_⟩
  · intro p q h
    have := congrArg (rot2 (-(2 * Real.pi * ((n - i % n : ℕ) : ℝ) / (n : ℝ)))) h
    simpa only [rot2_neg_rot2] using this
  · intro m m' hm
    rw [← regVertex_mod n m', ← hm, regVertex_mod, rot2_regVertex, ← regVertex_mod,
      ← regVertex_mod n m]
    congr 1
    have h1 := Nat.mod_lt i hn
    have hq := Nat.div_add_mod i n
    have h2 : i + m + (n - i % n) = m + n * (i / n + 1) := by
      rw [mul_add, mul_one]
      generalize n * (i / n) = N at *
      omega
    rw [h2, Nat.add_mul_mod_self_left]

private lemma rv0 (n : ℕ) : regVertex n 0 = (1, 0) := regVertex_zero n

private lemma rv1 (n : ℕ) :
    regVertex n 1 = (Real.cos (2 * Real.pi / (n : ℝ)), Real.sin (2 * Real.pi / (n : ℝ))) :=
  regVertex_one n

private lemma rv2 (n : ℕ) :
    regVertex n 2 = (2 * Real.cos (2 * Real.pi / (n : ℝ)) ^ 2 - 1,
      2 * Real.sin (2 * Real.pi / (n : ℝ)) * Real.cos (2 * Real.pi / (n : ℝ))) :=
  regVertex_two n

private lemma rv3 (n : ℕ) :
    regVertex n 3 = (4 * Real.cos (2 * Real.pi / (n : ℝ)) ^ 3 - 3 * Real.cos (2 * Real.pi / (n : ℝ)),
      Real.sin (2 * Real.pi / (n : ℝ)) * (4 * Real.cos (2 * Real.pi / (n : ℝ)) ^ 2 - 1)) :=
  regVertex_three n

/-- Bounds on `c = cos(2 pi / n)` and `s = sin(2 pi / n)` for `n >= 5`. -/
private lemma cs_bounds (n : ℕ) (hn : 5 ≤ n) :
    0 < Real.cos (2 * Real.pi / (n : ℝ)) ∧ Real.cos (2 * Real.pi / (n : ℝ)) < 1 ∧
      0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hθ_lt : 2 * Real.pi / (n : ℝ) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩, ?_, ?_⟩
  · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩ hθ_pos
    simpa [Real.cos_zero] using this
  · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])

/-! #### Algebra in the frame of side `0` -/

/-- Two internal segments on the same side meet only at parameter `S` of the first. -/
private lemma algA {c s t S u w : ℝ} (hs : s ≠ 0) (hc : c ≠ 1) (htS : t ≠ S)
    (h : lerp2 u (lerp2 t (1, 0) (c, s)) (lerp2 t (c, s) (2 * c ^ 2 - 1, 2 * s * c)) =
      lerp2 w (lerp2 S (1, 0) (c, s)) (lerp2 S (c, s) (2 * c ^ 2 - 1, 2 * s * c))) :
    u = S := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [lerp2] at h1 h2
  have key : -2 * s * (-S + t) * (-S + u) * (c - 1) = 0 := by
    linear_combination (-s * (2 * S * c - 2 * S + 1)) * h1 + ((c - 1) * (2 * S * c + 1)) * h2
  have hs' : -2 * s ≠ 0 := by intro h0; apply hs; linarith
  rcases mul_eq_zero.mp key with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 hs'
      · exact absurd (by linarith : t = S) htS
    · linarith
  · exact absurd (by linarith : c = 1) hc

/-- The denominator of the crossing parameters on neighbouring sides. -/
private def DD (c t S : ℝ) : ℝ := (1 - t) * (1 - S) + t * S + 2 * c * t * (1 - S)

/-- The numerator of the crossing parameter on the first segment. -/
private def NN (c t S : ℝ) : ℝ := (1 - S) * (1 - t) + t ^ 2 + 2 * c * t * (1 - S)

/-- Segment `S` on side `0` against segment `t` on side `1`: the two parameters are forced. -/
private lemma algB {c s t S u w : ℝ} (hs : s ≠ 0) (hc : c ≠ 1)
    (h : lerp2 w (lerp2 S (1, 0) (c, s)) (lerp2 S (c, s) (2 * c ^ 2 - 1, 2 * s * c)) =
      lerp2 u (lerp2 t (c, s) (2 * c ^ 2 - 1, 2 * s * c))
        (lerp2 t (2 * c ^ 2 - 1, 2 * s * c) (4 * c ^ 3 - 3 * c, s * (4 * c ^ 2 - 1)))) :
    u * DD c t S = (S - t) * (1 - S) ∧ w * DD c t S = NN c t S := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [lerp2] at h1 h2
  have hf : 2 * s * (c - 1) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero hs); intro h0; apply hc; linarith
  have k1 : 2 * s * (c - 1) * ((S - t) * (1 - S) - u * DD c t S) = 0 := by
    unfold DD
    linear_combination (s * (2 * S * c - 2 * S + 1)) * h1 + (-(c - 1) * (2 * S * c + 1)) * h2
  have k2 : 2 * s * (c - 1) * (NN c t S - w * DD c t S) = 0 := by
    unfold DD NN
    linear_combination (s * (4 * c ^ 2 * t - 4 * c * t + 2 * c - 1)) * h1 +
      (-(c - 1) * (4 * c ^ 2 * t + 2 * c - 2 * t + 1)) * h2
  constructor
  · have := (mul_eq_zero.mp k1).resolve_left hf; linarith
  · have := (mul_eq_zero.mp k2).resolve_left hf; linarith

/-- The crossing of segment `S` on side `0` with segment `t` on side `1` exists. -/
private lemma algB_exists {c s t S u w : ℝ} (hD : DD c t S ≠ 0)
    (hu : u * DD c t S = (S - t) * (1 - S)) (hw : w * DD c t S = NN c t S) :
    lerp2 w (lerp2 S (1, 0) (c, s)) (lerp2 S (c, s) (2 * c ^ 2 - 1, 2 * s * c)) =
      lerp2 u (lerp2 t (c, s) (2 * c ^ 2 - 1, 2 * s * c))
        (lerp2 t (2 * c ^ 2 - 1, 2 * s * c) (4 * c ^ 3 - 3 * c, s * (4 * c ^ 2 - 1))) := by
  unfold DD NN at *
  ext
  · have e : ((1 - t) * (1 - S) + t * S + 2 * c * t * (1 - S)) *
        ((lerp2 w (lerp2 S (1, 0) (c, s)) (lerp2 S (c, s) (2 * c ^ 2 - 1, 2 * s * c))).1 -
        (lerp2 u (lerp2 t (c, s) (2 * c ^ 2 - 1, 2 * s * c))
          (lerp2 t (2 * c ^ 2 - 1, 2 * s * c) (4 * c ^ 3 - 3 * c, s * (4 * c ^ 2 - 1)))).1) = 0 := by
      simp only [lerp2]
      linear_combination ((c - 1) * (2 * S * c + 1)) * hw +
        (-(c - 1) * (4 * c ^ 2 * t + 2 * c - 2 * t + 1)) * hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hD)
  · have e : ((1 - t) * (1 - S) + t * S + 2 * c * t * (1 - S)) *
        ((lerp2 w (lerp2 S (1, 0) (c, s)) (lerp2 S (c, s) (2 * c ^ 2 - 1, 2 * s * c))).2 -
        (lerp2 u (lerp2 t (c, s) (2 * c ^ 2 - 1, 2 * s * c))
          (lerp2 t (2 * c ^ 2 - 1, 2 * s * c) (4 * c ^ 3 - 3 * c, s * (4 * c ^ 2 - 1)))).2) = 0 := by
      simp only [lerp2]
      linear_combination (s * (2 * S * c - 2 * S + 1)) * hw +
        (-s * (4 * c ^ 2 * t - 4 * c * t + 2 * c - 1)) * hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hD)

/-! #### Crossings in the frame of any side -/

private lemma mod_shift (n i i' : ℕ) (hi : i < n) :
    (i + (i' + n - i) % n) % n = i' % n ∧ (i + ((i' + n - i) % n + 1)) % n = (i' + 1) % n := by
  have h1 : (i + (i' + n - i) % n) % n = i' % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show i + (i' + n - i) = i' + n by omega, Nat.add_mod_right]
  refine ⟨h1, ?_⟩
  rw [← add_assoc, Nat.add_mod _ 1, h1, ← Nat.add_mod]

private lemma frame_div (n i : ℕ) (hn : 0 < n) : ∃ R : ℝ × ℝ → ℝ × ℝ, Function.Injective R ∧
    (∀ t p q, R (lerp2 t p q) = lerp2 t (R p) (R q)) ∧
    R (regVertex n i) = regVertex n 0 ∧ R (regVertex n (i + 1)) = regVertex n 1 ∧
    R (regVertex n (i + 1 + 1)) = regVertex n 2 ∧ R (regVertex n (i + 1 + 1 + 1)) = regVertex n 3 := by
  obtain ⟨R, hRi, hRl, hRv⟩ := frame n i hn
  exact ⟨R, hRi, hRl, hRv 0 i (by simp), hRv 1 _ rfl, hRv 2 _ rfl, hRv 3 _ rfl⟩

private lemma uniqA {n k j j' i : ℕ} (hn : 5 ≤ n) (hjj : j ≠ j') {u w : ℝ}
    (h : lerp2 u (divPoint n k j i) (divPoint n k j (i + 1)) =
      lerp2 w (divPoint n k j' i) (divPoint n k j' (i + 1))) :
    u = (j' : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨R, -, hRl, e0, e1, e2, -⟩ := frame_div n i (by omega)
  have h' := congrArg R h
  simp only [divPoint, hRl, e0, e1, e2, rv0, rv1, rv2] at h'
  obtain ⟨_, hc1, hs0⟩ := cs_bounds n hn
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htS : (j : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ (j' : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro hh; apply hjj; exact_mod_cast (div_left_inj' hk0).mp hh
  exact algA (ne_of_gt hs0) (ne_of_lt hc1) htS h'

private lemma uniqB {n k j j' i : ℕ} (hn : 5 ≤ n) {u w : ℝ}
    (h : lerp2 w (divPoint n k j i) (divPoint n k j (i + 1)) =
      lerp2 u (divPoint n k j' (i + 1)) (divPoint n k j' (i + 1 + 1))) :
    u * DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      ((j : ℝ) / ((k + 1 : ℕ) : ℝ) - (j' : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        (1 - (j : ℝ) / ((k + 1 : ℕ) : ℝ)) ∧
    w * DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      NN (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  obtain ⟨R, -, hRl, e0, e1, e2, e3⟩ := frame_div n i (by omega)
  have h' := congrArg R h
  simp only [divPoint, hRl, e0, e1, e2, e3, rv0, rv1, rv2, rv3] at h'
  obtain ⟨_, hc1, hs0⟩ := cs_bounds n hn
  exact algB (ne_of_gt hs0) (ne_of_lt hc1) h'

private lemma existsB {n k j j' i : ℕ} (hn : 5 ≤ n) {u w : ℝ}
    (hD : DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) ≠ 0)
    (hu : u * DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      ((j : ℝ) / ((k + 1 : ℕ) : ℝ) - (j' : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        (1 - (j : ℝ) / ((k + 1 : ℕ) : ℝ)))
    (hw : w * DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      NN (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ))) :
    lerp2 w (divPoint n k j i) (divPoint n k j (i + 1)) =
      lerp2 u (divPoint n k j' (i + 1)) (divPoint n k j' (i + 1 + 1)) := by
  obtain ⟨R, hRi, hRl, e0, e1, e2, e3⟩ := frame_div n i (by omega)
  apply hRi
  simp only [divPoint, hRl, e0, e1, e2, e3, rv0, rv1, rv2, rv3]
  exact algB_exists hD hu hw

/-! #### The boundary: a supporting functional of side `0` -/

private noncomputable def G0 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.cos (Real.pi / (n : ℝ)) * p.1 + Real.sin (Real.pi / (n : ℝ)) * p.2

private lemma G0_lerp (n : ℕ) (t : ℝ) (p q : ℝ × ℝ) :
    G0 n (lerp2 t p q) = (1 - t) * G0 n p + t * G0 n q := by
  unfold G0 lerp2; ring

private lemma G0_vert (n m : ℕ) :
    G0 n (regVertex n m) = Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ) - Real.pi / (n : ℝ)) := by
  unfold G0 regVertex; rw [Real.cos_sub]; ring

private lemma G0_vert_lt (n m : ℕ) (hn : 3 ≤ n) (h2 : 2 ≤ m % n) :
    G0 n (regVertex n m) < Real.cos (Real.pi / (n : ℝ)) := by
  rw [← regVertex_mod, G0_vert]
  have hr : m % n < n := Nat.mod_lt _ (by omega)
  have hrR : ((m % n : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr
  have h2R : (2 : ℝ) ≤ ((m % n : ℕ) : ℝ) := by exact_mod_cast h2
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set r : ℝ := ((m % n : ℕ) : ℝ)
  set φ := Real.pi / (n : ℝ) with hφdef
  have hφ : 0 < φ := by positivity
  have hnφ : (n : ℝ) * φ = Real.pi := by
    rw [hφdef]; field_simp
  have hx : 2 * Real.pi * r / (n : ℝ) - φ = (2 * r - 1) * φ := by
    rw [hφdef]; ring
  rw [hx]
  have hφ3 : 3 * φ ≤ Real.pi := by nlinarith
  have hlo : 3 * φ ≤ (2 * r - 1) * φ := by nlinarith
  have hhi : (2 * r - 1) * φ ≤ 2 * Real.pi - 3 * φ := by nlinarith
  by_cases hpi : (2 * r - 1) * φ ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨le_of_lt hφ, by linarith⟩ ⟨by linarith, hpi⟩ (by linarith)
  · push Not at hpi
    rw [← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos ⟨le_of_lt hφ, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)

private lemma G0_vert_eq (n m : ℕ) (hn : 0 < n) (h : m % n = 0 ∨ m % n = 1) :
    G0 n (regVertex n m) = Real.cos (Real.pi / (n : ℝ)) := by
  rw [← regVertex_mod, G0_vert]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rcases h with h | h
  · rw [h]; simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, Real.cos_neg]
  · rw [h]; congr 1; field_simp; ring

private lemma G0_vert_le (n m : ℕ) (hn : 3 ≤ n) :
    G0 n (regVertex n m) ≤ Real.cos (Real.pi / (n : ℝ)) := by
  by_cases h : 2 ≤ m % n
  · exact le_of_lt (G0_vert_lt n m hn h)
  · exact le_of_eq (G0_vert_eq n m (by omega) (by omega))

/-- In the frame of side `0`: distinct boundary parameters give distinct points. -/
private lemma bd0 {n d : ℕ} (hn : 5 ≤ n) (hd : d < n) {w w' : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hw0' : 0 ≤ w') (hw1' : w' < 1)
    (h : lerp2 w (regVertex n 0) (regVertex n 1) = lerp2 w' (regVertex n d) (regVertex n (d + 1))) :
    d = 0 ∧ w = w' := by
  obtain ⟨_, hc1, _⟩ := cs_bounds n hn
  have g := congrArg (G0 n) h
  rw [G0_lerp, G0_lerp, G0_vert_eq n 0 (by omega) (by simp),
    G0_vert_eq n 1 (by omega) (by right; exact Nat.mod_eq_of_lt (by omega))] at g
  have hx := congrArg Prod.fst h
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · interval_cases d
    · refine ⟨rfl, ?_⟩
      rw [rv0, rv1] at hx
      simp only [lerp2] at hx
      have : (w - w') * (Real.cos (2 * Real.pi / (n : ℝ)) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    · exfalso
      have hl := G0_vert_lt n 2 (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
      rw [G0_vert_eq n 1 (by omega) (by right; exact Nat.mod_eq_of_lt (by omega))] at g
      have hw'0 : w' = 0 := by nlinarith
      subst hw'0
      rw [rv0, rv1] at hx
      simp only [lerp2] at hx
      have : (1 - w) * (1 - Real.cos (2 * Real.pi / (n : ℝ))) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
  · exfalso
    have hl := G0_vert_lt n d (by omega) (by rw [Nat.mod_eq_of_lt hd]; exact hd2)
    rcases Nat.lt_or_ge (d + 1) n with hd1 | hd1
    · have hl2 := G0_vert_lt n (d + 1) (by omega) (by rw [Nat.mod_eq_of_lt hd1]; omega)
      nlinarith
    · have hdn : d + 1 = n := by omega
      rw [hdn, G0_vert_eq n n (by omega) (by left; exact Nat.mod_self n)] at g
      nlinarith

/-- In the frame of side `0`: no point strictly inside an internal segment is on side `0`. -/
private lemma int0 {n d : ℕ} (hn : 5 ≤ n) (hd : d < n) {w t u : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    lerp2 w (regVertex n 0) (regVertex n 1) ≠
      lerp2 u (lerp2 t (regVertex n d) (regVertex n (d + 1)))
        (lerp2 t (regVertex n (d + 1)) (regVertex n (d + 1 + 1))) := by
  intro h
  have g := congrArg (G0 n) h
  rw [G0_lerp, G0_lerp, G0_lerp, G0_lerp, G0_vert_eq n 0 (by omega) (by simp),
    G0_vert_eq n 1 (by omega) (by right; exact Nat.mod_eq_of_lt (by omega))] at g
  have l0 := G0_vert_le n d (by omega)
  have l1 := G0_vert_le n (d + 1) (by omega)
  have l2 := G0_vert_le n (d + 1 + 1) (by omega)
  set G := Real.cos (Real.pi / (n : ℝ))
  have hsum : (1 - u) * ((1 - t) * G0 n (regVertex n d) + t * G0 n (regVertex n (d + 1))) +
      u * ((1 - t) * G0 n (regVertex n (d + 1)) + t * G0 n (regVertex n (d + 1 + 1))) - G =
      (1 - u) * (1 - t) * (G0 n (regVertex n d) - G) +
      ((1 - u) * t + u * (1 - t)) * (G0 n (regVertex n (d + 1)) - G) +
      u * t * (G0 n (regVertex n (d + 1 + 1)) - G) := by ring
  have a0 : (1 - u) * (1 - t) * (G0 n (regVertex n d) - G) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
  have a1 : ((1 - u) * t + u * (1 - t)) * (G0 n (regVertex n (d + 1)) - G) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
  have a2 : u * t * (G0 n (regVertex n (d + 1 + 1)) - G) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
  have hG : (1 - w) * G + w * G = G := by ring
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · interval_cases d
    · have hl := G0_vert_lt n (0 + 1 + 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
      have : u * t * (G0 n (regVertex n (0 + 1 + 1)) - G) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    · have hl := G0_vert_lt n (1 + 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
      have : ((1 - u) * t + u * (1 - t)) * (G0 n (regVertex n (1 + 1)) - G) < 0 :=
        mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
      linarith
  · have hl := G0_vert_lt n d (by omega) (by rw [Nat.mod_eq_of_lt hd]; exact hd2)
    have : (1 - u) * (1 - t) * (G0 n (regVertex n d) - G) < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
    linarith

/-! #### Boundary points are distinct, and interior points are off the boundary -/

private lemma bd_inj {n k j j' i i' : ℕ} (hn : 5 ≤ n) (hj : j ≤ k) (hj' : j' ≤ k) (hi : i < n)
    (hi' : i' < n) (h : divPoint n k j i = divPoint n k j' i') : j = j' ∧ i = i' := by
  obtain ⟨R, -, hRl, hRv⟩ := frame n i (by omega)
  obtain ⟨m1, m2⟩ := mod_shift n i i' hi
  have hdn : (i' + n - i) % n < n := Nat.mod_lt _ (by omega)
  have h' := congrArg R h
  simp only [divPoint, hRl] at h'
  rw [hRv 0 i (by simp), hRv 1 (i + 1) rfl, hRv _ i' m1, hRv _ (i' + 1) m2] at h'
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have tlt : ∀ j, j ≤ k → (j : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 := fun j hj => by
    rw [div_lt_one hk]; exact_mod_cast (by omega : j < k + 1)
  obtain ⟨hd0, hw⟩ := bd0 hn hdn (by positivity) (tlt j hj) (by positivity) (tlt j' hj') h'
  constructor
  · exact_mod_cast (div_left_inj' (ne_of_gt hk)).mp hw
  · rw [hd0, add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at m1
    exact m1

private lemma int_ne_bd {n k j j' i i' : ℕ} (hn : 5 ≤ n) (hj1 : 1 ≤ j) (hj : j ≤ k) (hj' : j' ≤ k)
    (hi : i < n) (hi' : i' < n) {p : ℝ × ℝ} (hp : OnInternalSeg n k j i p) :
    p ≠ divPoint n k j' i' := by
  rcases hp with ⟨u, hu0, hu1, rfl⟩
  intro h
  obtain ⟨R, -, hRl, hRv⟩ := frame n i' (by omega)
  obtain ⟨m1, m2⟩ := mod_shift n i' i hi'
  have hdn : (i + n - i') % n < n := Nat.mod_lt _ (by omega)
  have m3 : (i' + ((i + n - i') % n + 1 + 1)) % n = (i + 1 + 1) % n := by
    rw [← add_assoc, Nat.add_mod _ 1, m2, ← Nat.add_mod]
  have h' := congrArg R h
  simp only [divPoint, hRl] at h'
  rw [hRv 0 i' (by simp), hRv 1 (i' + 1) rfl, hRv _ i m1, hRv _ (i + 1) m2,
    hRv _ (i + 1 + 1) m3] at h'
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have tlt : ∀ j, j ≤ k → (j : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 := fun j hj => by
    rw [div_lt_one hk]; exact_mod_cast (by omega : j < k + 1)
  have tpos : (0 : ℝ) < (j : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    positivity
  exact int0 hn hdn (by positivity) (tlt j' hj') tpos (tlt j hj) hu0 hu1 h'.symm

/-! #### The crossing points -/

private lemma DD_pos {c t S : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t < 1) (hS0 : 0 < S)
    (hS1 : S < 1) : 0 < DD c t S := by
  unfold DD
  have h1 : 0 < (1 - t) * (1 - S) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < t * S := mul_pos ht0 hS0
  have h3 : 0 < 2 * c * t * (1 - S) := by
    have : 0 < 1 - S := by linarith
    positivity
  linarith

/-- The parameter, on segment `(j, i)`, of its crossing with segment `(j', i)` if `j < j'`, and
with segment `(j', i + 1)` if `j' < j`. -/
private noncomputable def crossParam (n k j j' : ℕ) : ℝ :=
  if j < j' then (j' : ℝ) / ((k + 1 : ℕ) : ℝ)
  else NN (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
      ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) /
    DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
      ((j : ℝ) / ((k + 1 : ℕ) : ℝ))

/-- The crossing point indexed by `((j, j'), i)`. -/
private noncomputable def crossPt (n k : ℕ) (x : (ℕ × ℕ) × ℕ) : ℝ × ℝ :=
  lerp2 (crossParam n k x.1.1 x.1.2) (divPoint n k x.1.1 x.2) (divPoint n k x.1.1 (x.2 + 1))

/-- The side index of the second segment through the crossing point `((j, j'), i)`. -/
private def sec (n j j' i : ℕ) : ℕ := if j < j' then i else if i + 1 < n then i + 1 else 0

private lemma succ_mod {n i : ℕ} (hi : i < n) : (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = n by omega, Nat.mod_self]

private lemma sec_lt {n j j' i : ℕ} (hi : i < n) : sec n j j' i < n := by
  unfold sec; split_ifs <;> omega

private lemma tt_bounds {k j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ k) :
    0 < (j : ℝ) / ((k + 1 : ℕ) : ℝ) ∧ (j : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hk]; exact_mod_cast (by omega : j < k + 1)

private lemma tt_lt {k j j' : ℕ} (h : j < j') :
    (j : ℝ) / ((k + 1 : ℕ) : ℝ) < (j' : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact div_lt_div_of_pos_right (by exact_mod_cast h) hk

/-- The crossing point lies strictly inside both of its segments. -/
private lemma cross_on {n k j j' i : ℕ} (hn : 5 ≤ n) (hj1 : 1 ≤ j) (hj : j ≤ k) (hj1' : 1 ≤ j')
    (hj' : j' ≤ k) (hjj : j ≠ j') (hi : i < n) :
    OnInternalSeg n k j i (crossPt n k ((j, j'), i)) ∧
      OnInternalSeg n k j' (sec n j j' i) (crossPt n k ((j, j'), i)) := by
  obtain ⟨hc0, -, -⟩ := cs_bounds n hn
  obtain ⟨hS0, hS1⟩ := tt_bounds (k := k) hj1 hj
  obtain ⟨ht0, ht1⟩ := tt_bounds (k := k) hj1' hj'
  by_cases hlt : j < j'
  · have hp : crossParam n k j j' = (j' : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold crossParam; rw [if_pos hlt]
    refine ⟨⟨_, ?_, ?_, rfl⟩, ?_⟩
    · rw [hp]; exact ht0
    · rw [hp]; exact ht1
    · unfold sec; rw [if_pos hlt]
      refine ⟨(j : ℝ) / ((k + 1 : ℕ) : ℝ), hS0, hS1, ?_⟩
      unfold crossPt; rw [hp]
      simp only [divPoint, lerp2]
      ext <;> ring
  · have hlt' : j' < j := by omega
    have hts := tt_lt (k := k) hlt'
    set c := Real.cos (2 * Real.pi / (n : ℝ))
    set t := (j' : ℝ) / ((k + 1 : ℕ) : ℝ)
    set S := (j : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hD := DD_pos hc0 ht0 ht1 hS0 hS1
    have hp : crossParam n k j j' = NN c t S / DD c t S := by
      unfold crossParam; rw [if_neg hlt]
    have hN : 0 < NN c t S := by
      unfold NN
      have h1 : 0 < (1 - S) * (1 - t) := mul_pos (by linarith) (by linarith)
      have h3 : 0 < 2 * c * t * (1 - S) := by
        have : 0 < 1 - S := by linarith
        positivity
      nlinarith
    have hND : NN c t S < DD c t S := by
      unfold NN DD; nlinarith
    have hM : 0 < (S - t) * (1 - S) := mul_pos (by linarith) (by linarith)
    have hMD : (S - t) * (1 - S) < DD c t S := by
      unfold DD
      have h3 : 0 < 2 * c * t * (1 - S) := by
        have : 0 < 1 - S := by linarith
        positivity
      nlinarith
    refine ⟨⟨_, ?_, ?_, rfl⟩, ?_⟩
    · rw [hp]; exact div_pos hN hD
    · rw [hp, div_lt_one hD]; exact hND
    · unfold sec; rw [if_neg hlt, ← succ_mod hi, onInternalSeg_mod]
      refine ⟨(S - t) * (1 - S) / DD c t S, div_pos hM hD, (div_lt_one hD).mpr hMD, ?_⟩
      unfold crossPt; rw [hp]
      exact existsB hn (ne_of_gt hD) (div_mul_cancel₀ _ (ne_of_gt hD))
        (div_mul_cancel₀ _ (ne_of_gt hD))

/-- Two segments on the same side meet only at the crossing point. -/
private lemma sameA {n k j j' i : ℕ} (hn : 5 ≤ n) (hlt : j < j') {p : ℝ × ℝ}
    (h1 : OnInternalSeg n k j i p) (h2 : OnInternalSeg n k j' i p) :
    p = crossPt n k ((j, j'), i) := by
  rcases h1 with ⟨u, -, -, rfl⟩
  rcases h2 with ⟨w, -, -, h2⟩
  have hu := uniqA hn (ne_of_lt hlt) h2
  unfold crossPt crossParam
  simp only [if_pos hlt]
  rw [hu]

/-- Segments on neighbouring sides `i` and `i + 1` meet only at the crossing point, and only
when the first has the larger index. -/
private lemma adjB {n k j j' i : ℕ} (hn : 5 ≤ n) (hj1 : 1 ≤ j) (hj : j ≤ k) (hj1' : 1 ≤ j')
    (hj' : j' ≤ k) {p : ℝ × ℝ}
    (h1 : OnInternalSeg n k j i p) (h2 : OnInternalSeg n k j' (i + 1) p) :
    j' < j ∧ p = crossPt n k ((j, j'), i) := by
  rcases h1 with ⟨w, hw0, -, rfl⟩
  rcases h2 with ⟨u, hu0, -, h2⟩
  obtain ⟨hu, hw⟩ := uniqB hn h2
  obtain ⟨hc0, -, -⟩ := cs_bounds n hn
  obtain ⟨hS0, hS1⟩ := tt_bounds (k := k) hj1 hj
  obtain ⟨ht0, ht1⟩ := tt_bounds (k := k) hj1' hj'
  have hD := DD_pos hc0 ht0 ht1 hS0 hS1
  have hlt : j' < j := by
    by_contra hc
    have hle : (j : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (j' : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j ≤ j')) hk.le
    have : 0 < u * DD (Real.cos (2 * Real.pi / (n : ℝ))) ((j' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ((j : ℝ) / ((k + 1 : ℕ) : ℝ)) := mul_pos hu0 hD
    rw [hu] at this
    nlinarith
  refine ⟨hlt, ?_⟩
  unfold crossPt crossParam
  simp only [if_neg (by omega : ¬ j < j')]
  rw [← hw, mul_div_cancel_right₀ _ (ne_of_gt hD)]

private lemma adj_cases {n a b : ℕ} (hn : 2 ≤ n) (ha : a < n) (hb : b < n) :
    ((a + n - b) % n = 0 → a = b) ∧ ((a + n - b) % n = 1 → a = (b + 1) % n) ∧
    ((a + n - b) % n = n - 1 → b = (a + 1) % n) := by
  have key : (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
    split_ifs with h
    · rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key, succ_mod hb, succ_mod ha]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- Every crossing point of the figure is one of the indexed crossing points. -/
private lemma cross_char {n k j1 j2 : ℕ} {i1 i2 : Fin n} (hn : 5 ≤ n)
    (hj1 : 1 ≤ j1) (hj1k : j1 ≤ k) (hj2 : 1 ≤ j2) (hj2k : j2 ≤ k) (hne : (j1, i1) ≠ (j2, i2))
    {p : ℝ × ℝ} (h1 : OnInternalSeg n k j1 i1.1 p) (h2 : OnInternalSeg n k j2 i2.1 p) :
    ∃ x ∈ (Finset.Icc 1 k).offDiag ×ˢ Finset.range n, crossPt n k x = p := by
  have hmem : ∀ a b i, 1 ≤ a → a ≤ k → 1 ≤ b → b ≤ k → a ≠ b → i < n →
      ((a, b), i) ∈ (Finset.Icc 1 k).offDiag ×ˢ Finset.range n := by
    intro a b i ha hak hb hbk hab hi
    simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨⟨ha, hak⟩, ⟨hb, hbk⟩, hab⟩, hi⟩
  obtain ⟨c0, c1, c2⟩ := adj_cases (n := n) (by omega) i2.2 i1.2
  rcases adj_mod_of_intersect hn hj1 hj1k hj2 hj2k p h1 h2 with hd | hd | hd
  · have hi : i2.1 = i1.1 := c0 hd
    have hj : j1 ≠ j2 := by
      intro hj; apply hne; rw [hj]; congr 1; exact Fin.ext hi.symm
    rw [hi] at h2
    rcases Nat.lt_or_gt_of_ne hj with hlt | hlt
    · exact ⟨_, hmem _ _ _ hj1 hj1k hj2 hj2k hj i1.2, (sameA hn hlt h1 h2).symm⟩
    · exact ⟨_, hmem _ _ _ hj2 hj2k hj1 hj1k (Ne.symm hj) i1.2, (sameA hn hlt h2 h1).symm⟩
  · have hi : i2.1 = (i1.1 + 1) % n := c1 hd
    rw [hi, onInternalSeg_mod] at h2
    obtain ⟨hlt, hp⟩ := adjB hn hj1 hj1k hj2 hj2k h1 h2
    exact ⟨_, hmem _ _ _ hj1 hj1k hj2 hj2k (by omega) i1.2, hp.symm⟩
  · have hi : i1.1 = (i2.1 + 1) % n := c2 hd
    rw [hi, onInternalSeg_mod] at h1
    obtain ⟨hlt, hp⟩ := adjB hn hj2 hj2k hj1 hj1k h2 h1
    exact ⟨_, hmem _ _ _ hj2 hj2k hj1 hj1k (by omega) i2.2, hp.symm⟩

private lemma three_of {α : Type*} {A1 A2 B1 B2 : α} (hB : B1 ≠ B2)
    (hne : ¬((B1 = A1 ∧ B2 = A2) ∨ (B1 = A2 ∧ B2 = A1))) :
    ∃ Z, (Z = B1 ∨ Z = B2) ∧ Z ≠ A1 ∧ Z ≠ A2 := by
  by_contra hc
  push Not at hc
  have e1 := hc B1 (Or.inl rfl)
  have e2 := hc B2 (Or.inr rfl)
  apply hne
  by_cases h1 : B1 = A1
  · by_cases h3 : B2 = A1
    · exact absurd (h1.trans h3.symm) hB
    · exact Or.inl ⟨h1, e2 h3⟩
  · have h2 := e1 h1
    by_cases h3 : B2 = A1
    · exact Or.inr ⟨h2, h3⟩
    · exact absurd (h2.trans (e2 h3).symm) hB

private lemma nonsimple_of {n k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (A B C : ℕ × ℕ)
    (hA1 : 1 ≤ A.1) (hAk : A.1 ≤ k) (hAn : A.2 < n) (hB1 : 1 ≤ B.1) (hBk : B.1 ≤ k) (hBn : B.2 < n)
    (hC1 : 1 ≤ C.1) (hCk : C.1 ≤ k) (hCn : C.2 < n) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hpA : OnInternalSeg n k A.1 A.2 p) (hpB : OnInternalSeg n k B.1 B.2 p)
    (hpC : OnInternalSeg n k C.1 C.2 p) : HasNonSimpleIntersection n := by
  have cv : ∀ X Y : ℕ × ℕ, ∀ hX : X.2 < n, ∀ hY : Y.2 < n, X ≠ Y →
      ((X.1, (⟨X.2, hX⟩ : Fin n)) ≠ (Y.1, (⟨Y.2, hY⟩ : Fin n))) := by
    intro X Y hX hY hXY h
    apply hXY
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 h.2
  exact ⟨k, p, A.1, B.1, C.1, ⟨A.2, hAn⟩, ⟨B.2, hBn⟩, ⟨C.2, hCn⟩, hk, hA1, hAk, hB1, hBk, hC1, hCk,
    cv A B hAn hBn hAB, cv A C hAn hCn hAC, cv B C hBn hCn hBC, hpA, hpB, hpC⟩

/-- By conjunct (i), distinct indices give distinct crossing points when `n >= 5`, `n ≠ 6`. -/
private lemma cross_inj {n k : ℕ} (hn : 5 ≤ n) (h6 : n ≠ 6) :
    Set.InjOn (crossPt n k) ↑((Finset.Icc 1 k).offDiag ×ˢ Finset.range n) := by
  rintro ⟨⟨j, j'⟩, i⟩ hx ⟨⟨m, m'⟩, l⟩ hy hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_offDiag,
    Finset.mem_Icc, Finset.mem_range] at hx hy
  obtain ⟨⟨⟨hj1, hjk⟩, ⟨hj1', hjk'⟩, hjj⟩, hi⟩ := hx
  obtain ⟨⟨⟨hm1, hmk⟩, ⟨hm1', hmk'⟩, hmm⟩, hl⟩ := hy
  by_contra hne
  obtain ⟨a1, a2⟩ := cross_on hn hj1 hjk hj1' hjk' hjj hi
  obtain ⟨b1, b2⟩ := cross_on hn hm1 hmk hm1' hmk' hmm hl
  rw [← hxy] at b1 b2
  have hB : ((m, l) : ℕ × ℕ) ≠ (m', sec n m m' l) := fun h => hmm (congrArg Prod.fst h)
  have hA : ((j, i) : ℕ × ℕ) ≠ (j', sec n j j' i) := fun h => hjj (congrArg Prod.fst h)
  have hnot : ¬(((m, l) = (j, i) ∧ (m', sec n m m' l) = (j', sec n j j' i)) ∨
      ((m, l) = (j', sec n j j' i) ∧ (m', sec n m m' l) = (j, i))) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only [Prod.mk.injEq] at h1 h2
      apply hne; rw [h1.1, h1.2, h2.1]
    · simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨e1, e2⟩ := h1
      obtain ⟨e3, e4⟩ := h2
      unfold sec at e2 e4
      split_ifs at e2 e4 <;> omega
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := three_of hB hnot
  have hns : HasNonSimpleIntersection n := by
    rcases hZ with rfl | rfl
    · exact nonsimple_of (by omega) (j, i) (j', sec n j j' i) (m, l) hj1 hjk hi hj1' hjk'
        (sec_lt hi) hm1 hmk hl hA (Ne.symm hZ1) (Ne.symm hZ2) a1 a2 b1
    · exact nonsimple_of (by omega) (j, i) (j', sec n j j' i) (m', sec n m m' l) hj1 hjk hi hj1'
        hjk' (sec_lt hi) hm1' hmk' (sec_lt hl) hA (Ne.symm hZ1) (Ne.symm hZ2) a1 a2 b2
  have := (main_proof n (by omega)).mp hns
  omega

private lemma divPoint_zero (n k i : ℕ) : divPoint n k 0 i = regVertex n i := by
  unfold divPoint lerp2; simp

theorem vertex_count (n k : ℕ) (hn3 : 3 ≤ n) (h3 : n ≠ 3) (h4 : n ≠ 4) (h6 : n ≠ 6) :
    T n k = ((n * k ^ 2 + n : ℕ) : ℕ∞) := by
  have hn : 5 ≤ n := by omega
  set Bd := (Finset.range (k + 1) ×ˢ Finset.range n).image
    (fun x : ℕ × ℕ => divPoint n k x.1 x.2) with hBd
  set Cr := ((Finset.Icc 1 k).offDiag ×ˢ Finset.range n).image (crossPt n k) with hCr
  have hset : figureVertices n k = ↑(Bd ∪ Cr) := by
    ext p
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_image,
      Finset.mem_image]
    show (IsCorner n p ∨ IsDivisionPoint n k p ∨ IsCrossingPoint n k p) ↔ _
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, i, hj1, hjk, rfl⟩ | ⟨j1, j2, i1, i2, hj1, hj1k, hj2, hj2k, hne, h1, h2⟩)
      · left
        exact ⟨(0, i.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr i.2⟩, divPoint_zero n k i.1⟩
      · left
        exact ⟨(j, i.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr i.2⟩, rfl⟩
      · right; exact cross_char hn hj1 hj1k hj2 hj2k hne h1 h2
    · rintro (⟨⟨j, i⟩, hx, rfl⟩ | ⟨⟨⟨j, j'⟩, i⟩, hx, rfl⟩)
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
        rcases Nat.eq_zero_or_pos j with hj | hj
        · left; subst hj; exact ⟨⟨i, hx.2⟩, divPoint_zero n k i⟩
        · right; left; exact ⟨j, ⟨i, hx.2⟩, hj, by omega, rfl⟩
      · simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_range] at hx
        obtain ⟨⟨⟨hj1, hjk⟩, ⟨hj1', hjk'⟩, hjj⟩, hi⟩ := hx
        obtain ⟨a1, a2⟩ := cross_on hn hj1 hjk hj1' hjk' hjj hi
        right; right
        exact ⟨j, j', ⟨i, hi⟩, ⟨sec n j j' i, sec_lt hi⟩, hj1, hjk, hj1', hjk',
          fun h => hjj (congrArg Prod.fst h), a1, a2⟩
  have hBinj : Set.InjOn (fun x : ℕ × ℕ => divPoint n k x.1 x.2)
      ↑(Finset.range (k + 1) ×ˢ Finset.range n) := by
    rintro ⟨j, i⟩ hx ⟨j', i'⟩ hy h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hx hy
    obtain ⟨e1, e2⟩ := bd_inj (j := j) (j' := j') hn (by omega) (by omega) hx.2 hy.2 h
    rw [e1, e2]
  have hdisj : Disjoint Bd Cr := by
    rw [Finset.disjoint_left]
    intro p hpB hpC
    rw [hBd, Finset.mem_image] at hpB
    rw [hCr, Finset.mem_image] at hpC
    obtain ⟨⟨j, i⟩, hx, rfl⟩ := hpB
    obtain ⟨⟨⟨m, m'⟩, l⟩, hy, hy'⟩ := hpC
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨⟨⟨hm1, hmk⟩, ⟨hm1', hmk'⟩, hmm⟩, hl⟩ := hy
    obtain ⟨a1, -⟩ := cross_on hn hm1 hmk hm1' hmk' hmm hl
    exact int_ne_bd hn hm1 hmk (by omega) hl hx.2 a1 hy'
  rw [T, hset, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hBinj,
    Finset.card_image_of_injOn (cross_inj hn h6), Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel]
  zify [Nat.le_mul_self k]
  ring

end OMA.A357235C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357235_c2.main :=
  ⟨OMA.A357235C2Proof.main_proof, fun n k h3n h3 h4 h6 =>
    OMA.A357235C2Proof.vertex_count n k h3n h3 h4 h6⟩
