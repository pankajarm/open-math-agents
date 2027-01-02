import OMAStatements.S_mo_254235_c2

/-!
Proof of `OMA.S_mo_254235_c2.main`:
1. Question 2 (verbatim parent proof by @yhay81, PR #166084): explicit `2π`-periodic reflection
   orbit `X t = !![cos t, sin t; sin t, -cos t]`, `Y t = !![-sin t, cos t; cos t, sin t]`
   avoiding the diagonal space.
2. Question 1 (NO periodic attractor):
   - Scalar periodic orbits `(x t • 1, y t • 1)` are approximated arbitrarily closely by
     phase-shifted diagonal periodic orbits `(diag(x t, x (t + δ)), diag(y t, y (t + δ)))`
     that stay bounded away from the scalar orbit at arbitrarily large forward times.
   - Non-scalar periodic orbits `(X, Y)` are approximated arbitrarily closely by `GL_2(ℝ)`-conjugate
     periodic orbits `(P * X t * P⁻¹, P * Y t * P⁻¹)`; an explicit 2-parameter family of
     conjugators maps onto a nonempty 2D rectangle in a pair of matrix entries, which cannot be
     covered by the Lipschitz curve `t ↦ (X t, Y t)` on `[0, T]` by a `Fin N × Fin N` pigeonhole
     argument.
3. Question 3 (NO structural instability at infinity):
   - On the strictly upper-triangular nilpotent subspace, `X^3 = 0`, giving the explicit global
     solution `x(t) = exp(t/2) cos(√3 t / 2)`, `y(t) = -exp(t/2) (1/2 cos(√3 t / 2) + √3/2 sin(√3 t / 2))`.
   - Time-shifts of this orbit start outside any given compact `K'` yet enter the compact unit
     box `K` at negative time `t ≤ 0`.

Credit: @pankajarm (corrected edition and proofs of Questions 1 and 3); preserves the Question 2
proof from `proofs/mo-254235.lean` by @yhay81 (PR #166084).
-/

noncomputable section

namespace OMA.Mo254235C2

/-! ### Section 1: Question 2 (verbatim parent proof) -/

private def Xm (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]

private def Ym (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin t, Real.cos t; Real.cos t, Real.sin t]

private lemma Xm_cube (t : ℝ) : Xm t ^ 3 = Xm t := by
  have h := Real.sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xm, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination Real.cos t * h | linear_combination Real.sin t * h |
      linear_combination -Real.cos t * h

private lemma part1 :
    ∃ (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ),
      0 < T ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧
      (∃ s t, (X s, Y s) ≠ (X t, Y t)) ∧
      (∀ t i j,
        HasDerivAt (fun s => X s i j) ((Y t - (X t ^ 3 - X t)) i j) t ∧
        HasDerivAt (fun s => Y s i j) ((-X t) i j) t) ∧
      ∀ t, ¬ ((X t).IsDiag ∧ (Y t).IsDiag) := by
  refine ⟨Xm, Ym, 2 * Real.pi, by positivity, ?_, ?_, ⟨0, Real.pi, ?_⟩, ?_, ?_⟩
  · intro t; simp [Xm, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t; simp [Ym, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro h
    have := congrArg (fun p => p.1 0 0) h
    simp [Xm] at this
    norm_num at this
  · intro t i j
    rw [Xm_cube, sub_self, sub_zero]
    constructor
    · fin_cases i <;> fin_cases j <;> simp [Xm, Ym]
      · exact Real.hasDerivAt_cos t
      · exact Real.hasDerivAt_sin t
      · exact Real.hasDerivAt_sin t
      · exact ((Real.hasDerivAt_cos t).neg).congr_deriv (by simp)
    · fin_cases i <;> fin_cases j <;> simp [Xm, Ym]
      · exact ((Real.hasDerivAt_sin t).neg).congr_deriv (by simp)
      · exact Real.hasDerivAt_cos t
      · exact Real.hasDerivAt_cos t
      · exact Real.hasDerivAt_sin t
  · intro t ⟨hX, hY⟩
    have h1 : Real.sin t = 0 := by
      have := hX (i := 0) (j := 1) (by decide)
      simpa [Xm] using this
    have h2 : Real.cos t = 0 := by
      have := hY (i := 0) (j := 1) (by decide)
      simpa [Ym] using this
    have := Real.sin_sq_add_cos_sq t
    rw [h1, h2] at this
    norm_num at this

/-! ### Section 2: Question 1 (no periodic attractor) -/

private lemma lipschitz_not_cover_rect {T L a₁ b₁ a₂ b₂ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) {g₁ g₂ : ℝ → ℝ}
    (hg : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |g₁ t₁ - g₁ t₂| ≤ L * |t₁ - t₂| ∧ |g₂ t₁ - g₂ t₂| ≤ L * |t₁ - t₂|) :
    ∃ w₁ ∈ Set.Icc a₁ b₁, ∃ w₂ ∈ Set.Icc a₂ b₂,
      ∀ t ∈ Set.Icc 0 T, (g₁ t, g₂ t) ≠ (w₁, w₂) := by
  by_contra hcov
  push Not at hcov
  let r : ℝ := min (b₁ - a₁) (b₂ - a₂)
  have hr_pos : 0 < r := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((L * T + 1) / r)
  let N : ℕ := N₀ + 2
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let M : ℕ := N * N - 1
  have hM_pos_nat : 0 < M := by
    have : 4 ≤ N * N := by nlinarith
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
  have hlt_step : L * T / (M : ℝ) < r / (N : ℝ) := by
    have hM_ge : (N : ℝ) * ((N : ℝ) - 1) ≤ (M : ℝ) := by
      have hnat : N * (N - 1) ≤ M := by
        have : N * N = N * (N - 1) + N := by
          have := Nat.mul_sub_left_distrib N N 1
          have h1N : 1 ≤ N := by omega
          have hle : N ≤ N * N := Nat.le_mul_self N
          omega
        omega
      have hcast : ((N * (N - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hcast
      exact hcast
    have hN1_gt : (L * T + 1) / r < (N : ℝ) - 1 := by
      have : (N₀ : ℝ) < (N : ℝ) - 1 := by
        have : N₀ + 1 < N := by omega
        have : (N₀ : ℝ) + 1 < (N : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have hLT_lt : L * T < r * ((N : ℝ) - 1) := by
      have := (div_lt_iff₀ hr_pos).mp hN1_gt
      linarith
    rw [div_lt_div_iff₀ hM_pos hN_pos]
    calc L * T * (N : ℝ) < r * ((N : ℝ) - 1) * (N : ℝ) :=
          mul_lt_mul_of_pos_right hLT_lt hN_pos
      _ = r * ((N : ℝ) * ((N : ℝ) - 1)) := by ring
      _ ≤ r * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge hr_pos.le
  let pt₁ : Fin N → ℝ := fun i => a₁ + (i.1 : ℝ) / (N : ℝ) * (b₁ - a₁)
  let pt₂ : Fin N → ℝ := fun j => a₂ + (j.1 : ℝ) / (N : ℝ) * (b₂ - a₂)
  have hpt₁_mem : ∀ i : Fin N, pt₁ i ∈ Set.Icc a₁ b₁ := fun i => by
    dsimp only [pt₁]
    have hle : (i.1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast i.2.le)
    have hnn : 0 ≤ (i.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    constructor <;> nlinarith
  have hpt₂_mem : ∀ j : Fin N, pt₂ j ∈ Set.Icc a₂ b₂ := fun j => by
    dsimp only [pt₂]
    have hle : (j.1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast j.2.le)
    have hnn : 0 ≤ (j.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    constructor <;> nlinarith
  have hex : ∀ p : Fin N × Fin N, ∃ t ∈ Set.Icc 0 T, g₁ t = pt₁ p.1 ∧ g₂ t = pt₂ p.2 := by
    intro p
    obtain ⟨t, ht, heq⟩ := hcov (pt₁ p.1) (hpt₁_mem p.1) (pt₂ p.2) (hpt₂_mem p.2)
    exact ⟨t, ht, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  choose t ht_mem hg1 hg2 using hex
  let bin : Fin N × Fin N → Fin M := fun p =>
    ⟨min (M - 1) ⌊(t p / T) * (M : ℝ)⌋₊, by omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin N × Fin N) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    omega
  obtain ⟨p, q, hpq, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hbin_bounds : ∀ u : Fin N × Fin N,
      ((bin u).1 : ℝ) ≤ (t u / T) * (M : ℝ) ∧ (t u / T) * (M : ℝ) ≤ ((bin u).1 : ℝ) + 1 := by
    intro u
    dsimp only [bin]
    have hu_nn : 0 ≤ (t u / T) * (M : ℝ) :=
      mul_nonneg (div_nonneg (ht_mem u).1 hT.le) hM_pos.le
    have hu_le : (t u / T) * (M : ℝ) ≤ (M : ℝ) := by
      have : t u / T ≤ 1 := (div_le_one hT).mpr (ht_mem u).2
      nlinarith
    by_cases hfl : ⌊(t u / T) * (M : ℝ)⌋₊ ≤ M - 1
    · rw [min_eq_right hfl]
      exact ⟨Nat.floor_le hu_nn, (Nat.lt_floor_add_one _).le⟩
    · push Not at hfl
      rw [min_eq_left (Nat.le_of_lt hfl)]
      have h1 : ((M - 1 : ℕ) : ℝ) ≤ (⌊(t u / T) * (M : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl.le
      have h2 : (⌊(t u / T) * (M : ℝ)⌋₊ : ℝ) ≤ (t u / T) * (M : ℝ) := Nat.floor_le hu_nn
      have h3 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
      exact ⟨le_trans h1 h2, by linarith⟩
  have htdiff : |t p - t q| ≤ T / (M : ℝ) := by
    have hp := hbin_bounds p
    have hq := hbin_bounds q
    rw [hbin] at hp
    have habs : |(t p / T) * (M : ℝ) - (t q / T) * (M : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hfact : (t p / T) * (M : ℝ) - (t q / T) * (M : ℝ) = (t p - t q) * ((M : ℝ) / T) := by
      field_simp [hT.ne']
    rw [hfact, abs_mul, abs_of_pos (div_pos hM_pos hT)] at habs
    have hdiv := (le_div_iff₀ (div_pos hM_pos hT)).mpr habs
    have hinv : 1 / ((M : ℝ) / T) = T / (M : ℝ) := by field_simp [hT.ne', hM_pos.ne']
    linarith
  have hg_close := hg (t p) (ht_mem p) (t q) (ht_mem q)
  have hclose1 : |g₁ (t p) - g₁ (t q)| ≤ L * T / (M : ℝ) := by
    calc |g₁ (t p) - g₁ (t q)| ≤ L * |t p - t q| := hg_close.1
      _ ≤ L * (T / (M : ℝ)) := mul_le_mul_of_nonneg_left htdiff hL
      _ = L * T / (M : ℝ) := by ring
  have hclose2 : |g₂ (t p) - g₂ (t q)| ≤ L * T / (M : ℝ) := by
    calc |g₂ (t p) - g₂ (t q)| ≤ L * |t p - t q| := hg_close.2
      _ ≤ L * (T / (M : ℝ)) := mul_le_mul_of_nonneg_left htdiff hL
      _ = L * T / (M : ℝ) := by ring
  have hsep : r / (N : ℝ) ≤ |g₁ (t p) - g₁ (t q)| ∨ r / (N : ℝ) ≤ |g₂ (t p) - g₂ (t q)| := by
    by_cases hfst : p.1 ≠ q.1
    · left
      rw [hg1 p, hg1 q]
      dsimp only [pt₁]
      have hdiff : (a₁ + (p.1.1 : ℝ) / (N : ℝ) * (b₁ - a₁)) -
          (a₁ + (q.1.1 : ℝ) / (N : ℝ) * (b₁ - a₁)) =
          ((p.1.1 : ℝ) - (q.1.1 : ℝ)) * ((b₁ - a₁) / (N : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos (sub_pos.mpr h1) hN_pos)]
      have hne_val : p.1.1 ≠ q.1.1 := fun h => hfst (Fin.ext h)
      have hge1 : (1 : ℝ) ≤ |(p.1.1 : ℝ) - (q.1.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hr1 : r / (N : ℝ) ≤ (b₁ - a₁) / (N : ℝ) :=
        div_le_div_of_nonneg_right (min_le_left _ _) hN_pos.le
      calc r / (N : ℝ) ≤ (b₁ - a₁) / (N : ℝ) := hr1
        _ = 1 * ((b₁ - a₁) / (N : ℝ)) := (one_mul _).symm
        _ ≤ |(p.1.1 : ℝ) - (q.1.1 : ℝ)| * ((b₁ - a₁) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hge1 (div_nonneg (sub_pos.mpr h1).le hN_pos.le)
    · push Not at hfst
      have hsnd : p.2 ≠ q.2 := fun h => hpq (Prod.ext hfst h)
      right
      rw [hg2 p, hg2 q]
      dsimp only [pt₂]
      have hdiff : (a₂ + (p.2.1 : ℝ) / (N : ℝ) * (b₂ - a₂)) -
          (a₂ + (q.2.1 : ℝ) / (N : ℝ) * (b₂ - a₂)) =
          ((p.2.1 : ℝ) - (q.2.1 : ℝ)) * ((b₂ - a₂) / (N : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos (sub_pos.mpr h2) hN_pos)]
      have hne_val : p.2.1 ≠ q.2.1 := fun h => hsnd (Fin.ext h)
      have hge1 : (1 : ℝ) ≤ |(p.2.1 : ℝ) - (q.2.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : (p.2.1 : ℝ) + 1 ≤ (q.2.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hr2 : r / (N : ℝ) ≤ (b₂ - a₂) / (N : ℝ) :=
        div_le_div_of_nonneg_right (min_le_right _ _) hN_pos.le
      calc r / (N : ℝ) ≤ (b₂ - a₂) / (N : ℝ) := hr2
        _ = 1 * ((b₂ - a₂) / (N : ℝ)) := (one_mul _).symm
        _ ≤ |(p.2.1 : ℝ) - (q.2.1 : ℝ)| * ((b₂ - a₂) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hge1 (div_nonneg (sub_pos.mpr h2).le hN_pos.le)
  rcases hsep with h | h <;> linarith

private lemma entry_lipschitz_of_hasDerivAt {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f') :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |f t₁ - f t₂| ≤ L * |t₁ - t₂| := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := f') hcont.continuousOn
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right L₀ 0
  refine ⟨L, hL_nn, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => hd x)
    have hcIcc : c ∈ Set.Icc 0 T := ⟨by linarith [ht₁.1, hc.1], by linarith [ht₂.2, hc.2]⟩
    have hbound : |f' c| ≤ L := le_trans (by simpa [Real.norm_eq_abs] using hL₀ c hcIcc) (le_max_left _ _)
    have hdiff : f t₂ - f t₁ = f' c * (t₂ - t₁) := by
      rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
    rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm t₁ t₂]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => hd x)
    have hcIcc : c ∈ Set.Icc 0 T := ⟨by linarith [ht₂.1, hc.1], by linarith [ht₁.2, hc.2]⟩
    have hbound : |f' c| ≤ L := le_trans (by simpa [Real.norm_eq_abs] using hL₀ c hcIcc) (le_max_left _ _)
    have hdiff : f t₁ - f t₂ = f' c * (t₁ - t₂) := by
      rw [hslope]; field_simp [(sub_pos.mpr hgt).ne']
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

private lemma exists_conj_avoiding_curve {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hns : ¬ ∃ a : ℝ, M = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hZ : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ∀ i j, |Z t₁ i j - Z t₂ i j| ≤ L * |t₁ - t₂|)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ i j, |P i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 2 * δ) ∧
      (∀ i j, |Q i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4 * δ) ∧
      ∀ s ∈ Set.Icc 0 T, P * M * Q ≠ Z s := by
  have hexp_bound : ∀ u : ℝ, |u| ≤ δ → |Real.exp u - 1| ≤ 2 * δ := by
    intro u hu
    have hu_le1 : |u| ≤ 1 := by linarith
    have h1 := Real.abs_exp_sub_one_le hu_le1
    linarith
  by_cases hb : M 0 1 ≠ 0
  · let a₁ : ℝ := M 0 0 - |M 0 1| * δ
    let b₁ : ℝ := M 0 0 + |M 0 1| * δ
    let a₂ : ℝ := min (M 0 1 * Real.exp (-δ)) (M 0 1 * Real.exp δ)
    let b₂ : ℝ := max (M 0 1 * Real.exp (-δ)) (M 0 1 * Real.exp δ)
    have h1 : a₁ < b₁ := by
      dsimp only [a₁, b₁]
      have : 0 < |M 0 1| * δ := mul_pos (abs_pos.mpr hb) hδ
      linarith
    have h2 : a₂ < b₂ := by
      dsimp only [a₂, b₂]
      have hexp_lt : Real.exp (-δ) < Real.exp δ := Real.exp_lt_exp.mpr (by linarith)
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; nlinarith
      · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]; nlinarith
    obtain ⟨w₁, hw₁, w₂, hw₂, havoid⟩ := lipschitz_not_cover_rect hT hL h1 h2
      (g₁ := fun t => Z t 0 0) (g₂ := fun t => Z t 0 1)
      (fun t₁ ht₁ t₂ ht₂ => ⟨hZ t₁ ht₁ t₂ ht₂ 0 0, hZ t₁ ht₁ t₂ ht₂ 0 1⟩)
    let v : ℝ := (M 0 0 - w₁) / M 0 1
    have hv_le : |v| ≤ δ := by
      dsimp only [v]
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hb), abs_le]
      dsimp only [a₁, b₁] at hw₁
      exact ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩
    have hw2_ratio_pos : 0 < w₂ / M 0 1 := by
      dsimp only [a₂, b₂] at hw₂
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · have hle : w₂ ≤ M 0 1 * Real.exp (-δ) := le_trans hw₂.2 (max_le le_rfl (by nlinarith [Real.exp_lt_exp.mpr (show -δ < δ by linarith)]))
        have hneg2 : w₂ < 0 := lt_of_le_of_lt hle (mul_neg_of_neg_of_pos hneg (Real.exp_pos _))
        exact div_pos_of_neg_of_neg hneg2 hneg
      · have hge : M 0 1 * Real.exp (-δ) ≤ w₂ :=
          le_trans (le_min le_rfl (by nlinarith [Real.exp_lt_exp.mpr (show -δ < δ by linarith)])) hw₂.1
        have hpos2 : 0 < w₂ := lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _)) hge
        exact div_pos hpos2 hpos
    let u : ℝ := Real.log (w₂ / M 0 1)
    have hu_le : |u| ≤ δ := by
      dsimp only [u]
      rw [abs_le]
      dsimp only [a₂, b₂] at hw₂
      have hexp_lt : Real.exp (-δ) < Real.exp δ := Real.exp_lt_exp.mpr (by linarith)
      have hratio_bounds : Real.exp (-δ) ≤ w₂ / M 0 1 ∧ w₂ / M 0 1 ≤ Real.exp δ := by
        rcases lt_or_gt_of_ne hb with hneg | hpos
        · have hlo : M 0 1 * Real.exp δ ≤ w₂ := by
            have := hw₂.1; rw [min_eq_right (by nlinarith)] at this; exact this
          have hhi : w₂ ≤ M 0 1 * Real.exp (-δ) := by
            have := hw₂.2; rw [max_eq_left (by nlinarith)] at this; exact this
          exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith), (div_le_iff_of_neg hneg).mpr (by linarith)⟩
        · have hlo : M 0 1 * Real.exp (-δ) ≤ w₂ := by
            have := hw₂.1; rw [min_eq_left (by nlinarith)] at this; exact this
          have hhi : w₂ ≤ M 0 1 * Real.exp δ := by
            have := hw₂.2; rw [max_eq_right (by nlinarith)] at this; exact this
          exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
      exact ⟨by rw [← Real.log_exp (-δ)]; exact Real.log_le_log (Real.exp_pos _) hratio_bounds.1,
             by rw [← Real.log_exp δ]; exact Real.log_le_log hw2_ratio_pos hratio_bounds.2⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp u, 0; v, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![Real.exp (-u), 0; -v * Real.exp (-u), 1]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, ← Real.exp_add]
    refine ⟨P, Q, hPQ, hQP, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [P]
      · exact hexp_bound u hu_le
      · linarith
      · linarith
      · linarith
    · intro i j; fin_cases i <;> fin_cases j <;> simp [Q]
      · have := hexp_bound (-u) (by rwa [abs_neg]); linarith
      · linarith
      · have hexp_neg_le : Real.exp (-u) ≤ 2 := by
          have := hexp_bound (-u) (by rwa [abs_neg])
          have := (abs_le.mp this).2
          linarith
        nlinarith [abs_nonneg v]
      · linarith
    · intro s hs hEq
      have h00 : (P * M * Q) 0 0 = w₁ := by
        simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
        have hcalc : (Real.exp u * M 0 0 + 0 * M 1 0) * Real.exp (-u) +
            (Real.exp u * M 0 1 + 0 * M 1 1) * (-v * Real.exp (-u)) =
            (M 0 0 - M 0 1 * v) * (Real.exp u * Real.exp (-u)) := by ring
        rw [hcalc, he, mul_one]
        dsimp only [v]
        field_simp [hb]
        ring
      have h01 : (P * M * Q) 0 1 = w₂ := by
        simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf
        rw [Real.exp_log hw2_ratio_pos]
        field_simp [hb]
      have h1' : Z s 0 0 = w₁ := by rw [← hEq, h00]
      have h2' : Z s 0 1 = w₂ := by rw [← hEq, h01]
      exact havoid s hs (Prod.ext h1' h2')
  · push Not at hb
    by_cases hc : M 1 0 ≠ 0
    · let a₁ : ℝ := M 0 0 - |M 1 0| * δ
      let b₁ : ℝ := M 0 0 + |M 1 0| * δ
      let a₂ : ℝ := min (M 1 0 * Real.exp (-δ)) (M 1 0 * Real.exp δ)
      let b₂ : ℝ := max (M 1 0 * Real.exp (-δ)) (M 1 0 * Real.exp δ)
      have h1 : a₁ < b₁ := by
        dsimp only [a₁, b₁]
        have : 0 < |M 1 0| * δ := mul_pos (abs_pos.mpr hc) hδ
        linarith
      have h2 : a₂ < b₂ := by
        dsimp only [a₂, b₂]
        have hexp_lt : Real.exp (-δ) < Real.exp δ := Real.exp_lt_exp.mpr (by linarith)
        rcases lt_or_gt_of_ne hc with hneg | hpos
        · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; nlinarith
        · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]; nlinarith
      obtain ⟨w₁, hw₁, w₂, hw₂, havoid⟩ := lipschitz_not_cover_rect hT hL h1 h2
        (g₁ := fun t => Z t 0 0) (g₂ := fun t => Z t 1 0)
        (fun t₁ ht₁ t₂ ht₂ => ⟨hZ t₁ ht₁ t₂ ht₂ 0 0, hZ t₁ ht₁ t₂ ht₂ 1 0⟩)
      let v : ℝ := (w₁ - M 0 0) / M 1 0
      have hv_le : |v| ≤ δ := by
        dsimp only [v]
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hc), abs_le]
        dsimp only [a₁, b₁] at hw₁
        exact ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩
      have hw2_ratio_pos : 0 < w₂ / M 1 0 := by
        dsimp only [a₂, b₂] at hw₂
        rcases lt_or_gt_of_ne hc with hneg | hpos
        · have hle : w₂ ≤ M 1 0 * Real.exp (-δ) := le_trans hw₂.2 (max_le le_rfl (by nlinarith [Real.exp_lt_exp.mpr (show -δ < δ by linarith)]))
          have hneg2 : w₂ < 0 := lt_of_le_of_lt hle (mul_neg_of_neg_of_pos hneg (Real.exp_pos _))
          exact div_pos_of_neg_of_neg hneg2 hneg
        · have hge : M 1 0 * Real.exp (-δ) ≤ w₂ :=
            le_trans (le_min le_rfl (by nlinarith [Real.exp_lt_exp.mpr (show -δ < δ by linarith)])) hw₂.1
          have hpos2 : 0 < w₂ := lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _)) hge
          exact div_pos hpos2 hpos
      let u : ℝ := Real.log (w₂ / M 1 0)
      have hu_le : |u| ≤ δ := by
        dsimp only [u]
        rw [abs_le]
        dsimp only [a₂, b₂] at hw₂
        have hexp_lt : Real.exp (-δ) < Real.exp δ := Real.exp_lt_exp.mpr (by linarith)
        have hratio_bounds : Real.exp (-δ) ≤ w₂ / M 1 0 ∧ w₂ / M 1 0 ≤ Real.exp δ := by
          rcases lt_or_gt_of_ne hc with hneg | hpos
          · have hlo : M 1 0 * Real.exp δ ≤ w₂ := by
              have := hw₂.1; rw [min_eq_right (by nlinarith)] at this; exact this
            have hhi : w₂ ≤ M 1 0 * Real.exp (-δ) := by
              have := hw₂.2; rw [max_eq_left (by nlinarith)] at this; exact this
            exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith), (div_le_iff_of_neg hneg).mpr (by linarith)⟩
          · have hlo : M 1 0 * Real.exp (-δ) ≤ w₂ := by
              have := hw₂.1; rw [min_eq_left (by nlinarith)] at this; exact this
            have hhi : w₂ ≤ M 1 0 * Real.exp δ := by
              have := hw₂.2; rw [max_eq_right (by nlinarith)] at this; exact this
            exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
        exact ⟨by rw [← Real.log_exp (-δ)]; exact Real.log_le_log (Real.exp_pos _) hratio_bounds.1,
               by rw [← Real.log_exp δ]; exact Real.log_le_log hw2_ratio_pos hratio_bounds.2⟩
      let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, v; 0, Real.exp u]
      let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -v * Real.exp (-u); 0, Real.exp (-u)]
      have hPQ : P * Q = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
      have hQP : Q * P = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, ← Real.exp_add]
      refine ⟨P, Q, hPQ, hQP, ?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp [P]
        · linarith
        · linarith
        · linarith
        · exact hexp_bound u hu_le
      · intro i j; fin_cases i <;> fin_cases j <;> simp [Q]
        · linarith
        · have hexp_neg_le : Real.exp (-u) ≤ 2 := by
            have := hexp_bound (-u) (by rwa [abs_neg])
            have := (abs_le.mp this).2
            linarith
          nlinarith [abs_nonneg v]
        · linarith
        · have := hexp_bound (-u) (by rwa [abs_neg]); linarith
      · intro s hs hEq
        have h00 : (P * M * Q) 0 0 = w₁ := by
          simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          dsimp only [v]
          field_simp [hc]
          ring
        have h10 : (P * M * Q) 1 0 = w₂ := by
          simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring_nf
          rw [Real.exp_log hw2_ratio_pos]
          field_simp [hc]
        have h1' : Z s 0 0 = w₁ := by rw [← hEq, h00]
        have h2' : Z s 1 0 = w₂ := by rw [← hEq, h10]
        exact havoid s hs (Prod.ext h1' h2')
    · push Not at hc
      have had : M 0 0 ≠ M 1 1 := by
        intro heq
        apply hns
        refine ⟨M 0 0, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, heq]
      have hda : M 1 1 - M 0 0 ≠ 0 := sub_ne_zero.mpr had.symm
      let a₁ : ℝ := min ((M 1 1 - M 0 0) * (δ / 2)) ((M 1 1 - M 0 0) * δ)
      let b₁ : ℝ := max ((M 1 1 - M 0 0) * (δ / 2)) ((M 1 1 - M 0 0) * δ)
      let a₂ : ℝ := M 0 0 - |M 0 0 - M 1 1| * (δ ^ 2 / 2)
      let b₂ : ℝ := M 0 0 + |M 0 0 - M 1 1| * (δ ^ 2 / 2)
      have h1 : a₁ < b₁ := by
        dsimp only [a₁, b₁]
        rcases lt_or_gt_of_ne hda with hneg | hpos
        · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; nlinarith
        · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]; nlinarith
      have h2 : a₂ < b₂ := by
        dsimp only [a₂, b₂]
        have : 0 < |M 0 0 - M 1 1| * (δ ^ 2 / 2) :=
          mul_pos (abs_pos.mpr (sub_ne_zero.mpr had)) (by positivity)
        linarith
      obtain ⟨w₁, hw₁, w₂, hw₂, havoid⟩ := lipschitz_not_cover_rect hT hL h1 h2
        (g₁ := fun t => Z t 0 1) (g₂ := fun t => Z t 0 0)
        (fun t₁ ht₁ t₂ ht₂ => ⟨hZ t₁ ht₁ t₂ ht₂ 0 1, hZ t₁ ht₁ t₂ ht₂ 0 0⟩)
      let u : ℝ := w₁ / (M 1 1 - M 0 0)
      have hu_bounds : δ / 2 ≤ u ∧ u ≤ δ := by
        dsimp only [u]
        dsimp only [a₁, b₁] at hw₁
        rcases lt_or_gt_of_ne hda with hneg | hpos
        · have hlo : (M 1 1 - M 0 0) * δ ≤ w₁ := by
            have := hw₁.1; rw [min_eq_right (by nlinarith)] at this; exact this
          have hhi : w₁ ≤ (M 1 1 - M 0 0) * (δ / 2) := by
            have := hw₁.2; rw [max_eq_left (by nlinarith)] at this; exact this
          exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith), (div_le_iff_of_neg hneg).mpr (by linarith)⟩
        · have hlo : (M 1 1 - M 0 0) * (δ / 2) ≤ w₁ := by
            have := hw₁.1; rw [min_eq_left (by nlinarith)] at this; exact this
          have hhi : w₁ ≤ (M 1 1 - M 0 0) * δ := by
            have := hw₁.2; rw [max_eq_right (by nlinarith)] at this; exact this
          exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
      have hu_pos : 0 < u := by linarith
      let v : ℝ := (w₂ - M 0 0) / ((M 0 0 - M 1 1) * u)
      have hv_le : |v| ≤ δ := by
        dsimp only [v]
        have hden_pos : 0 < |(M 0 0 - M 1 1) * u| :=
          abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr had) hu_pos.ne')
        rw [abs_div, div_le_iff₀ hden_pos, abs_mul, abs_of_pos hu_pos, abs_le]
        dsimp only [a₂, b₂] at hw₂
        have hge : |M 0 0 - M 1 1| * (δ ^ 2 / 2) ≤ δ * (|M 0 0 - M 1 1| * u) := by
          calc |M 0 0 - M 1 1| * (δ ^ 2 / 2)
              = δ * (|M 0 0 - M 1 1| * (δ / 2)) := by ring
            _ ≤ δ * (|M 0 0 - M 1 1| * u) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_bounds.1 (abs_nonneg _)) hδ.le
        exact ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
      let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, u; v, 1 + u * v]
      let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1 + u * v, -u; -v, 1]
      have hPQ : P * Q = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hQP : Q * P = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have huv_le : |u * v| ≤ δ := by
        rw [abs_mul, abs_of_pos hu_pos]
        nlinarith [abs_nonneg v]
      refine ⟨P, Q, hPQ, hQP, ?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp [P]
        · linarith
        · rw [abs_of_pos hu_pos]; linarith
        · linarith
        · rw [← abs_mul]; linarith
      · intro i j; fin_cases i <;> fin_cases j <;> simp [Q]
        · rw [← abs_mul]; linarith
        · rw [abs_of_pos hu_pos]; linarith
        · linarith
        · linarith
      · intro s hs hEq
        have h01 : (P * M * Q) 0 1 = w₁ := by
          simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hb, hc]
          dsimp only [u]
          field_simp [hda]
          ring
        have h00 : (P * M * Q) 0 0 = w₂ := by
          simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hb, hc]
          have hcalc : (1 * M 0 0 + u * 0) * (1 + u * v) + (1 * 0 + u * M 1 1) * -v =
              M 0 0 + ((M 0 0 - M 1 1) * u) * v := by ring
          rw [hcalc]
          dsimp only [v]
          have hden : (M 0 0 - M 1 1) * u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr had) hu_pos.ne'
          field_simp [hden]
          ring
        have h1' : Z s 0 1 = w₁ := by rw [← hEq, h01]
        have h2' : Z s 0 0 = w₂ := by rw [← hEq, h00]
        exact havoid s hs (Prod.ext h1' h2')

private lemma conj_sol {X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQP : Q * P = 1)
    (hsol : ∀ t i j,
      HasDerivAt (fun s => X s i j) ((Y t - (X t ^ 3 - X t)) i j) t ∧
      HasDerivAt (fun s => Y s i j) ((-X t) i j) t) :
    ∀ t i j,
      HasDerivAt (fun s => (P * X s * Q) i j)
        (((P * Y t * Q) - ((P * X t * Q) ^ 3 - (P * X t * Q))) i j) t ∧
      HasDerivAt (fun s => (P * Y s * Q) i j) ((-(P * X t * Q)) i j) t := by
  have hmul_deriv : ∀ (F F' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2),
      (∀ a b, HasDerivAt (fun s => F s a b) (F' t a b) t) →
      HasDerivAt (fun s => (P * F s * Q) i j) ((P * F' t * Q) i j) t := by
    intro F F' t i j hF
    have heq : (fun s => (P * F s * Q) i j) =
        fun s => ∑ k : Fin 2, ∑ l : Fin 2, (P i l * Q k j) * F s l k := by
      funext s
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hval : (P * F' t * Q) i j =
        ∑ k : Fin 2, ∑ l : Fin 2, (P i l * Q k j) * F' t l k := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [heq, hval]
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
    exact (hF l k).const_mul (P i l * Q k j)
  intro t i j
  constructor
  · have hcube : (P * X t * Q) ^ 3 = P * X t ^ 3 * Q := by
      calc (P * X t * Q) ^ 3
          = (P * X t * Q) * (P * X t * Q) * (P * X t * Q) := by rw [pow_succ, pow_succ, pow_one]
        _ = P * X t * (Q * P) * X t * (Q * P) * X t * Q := by simp only [Matrix.mul_assoc]
        _ = P * (X t * X t * X t) * Q := by rw [hQP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = P * X t ^ 3 * Q := by rw [pow_succ, pow_succ, pow_one]
    have hlin : P * (Y t - (X t ^ 3 - X t)) * Q =
        (P * Y t * Q) - ((P * X t * Q) ^ 3 - (P * X t * Q)) := by
      rw [hcube, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    rw [← hlin]
    exact hmul_deriv X (fun s => Y s - (X s ^ 3 - X s)) t i j (fun a b => (hsol t a b).1)
  · have hneg : P * (-X t) * Q = -(P * X t * Q) := by simp
    rw [← hneg]
    exact hmul_deriv Y (fun s => -X s) t i j (fun a b => (hsol t a b).2)

private lemma periodic_gap_of_not_on_orbit {X Y X' Y' : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}
    (hT : 0 < T) (hPX : Function.Periodic X T) (hPY : Function.Periodic Y T)
    (hPX' : Function.Periodic X' T) (hPY' : Function.Periodic Y' T)
    (hcont : ∀ i j, Continuous (fun t => X t i j) ∧ Continuous (fun t => Y t i j))
    {t₀ : ℝ} (hmiss : ∀ s ∈ Set.Icc 0 T, (X' t₀, Y' t₀) ≠ (X s, Y s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, ∃ t : ℝ, M ≤ t ∧
      ∀ s : ℝ, ∃ i j, c ≤ |X' t i j - X s i j| ∨ c ≤ |Y' t i j - Y s i j| := by
  let φ : ℝ → ℝ := fun s =>
    ∑ i : Fin 2, ∑ j : Fin 2, (|X' t₀ i j - X s i j| + |Y' t₀ i j - Y s i j|)
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.sub (hcont i j).1).abs.add (continuous_const.sub (hcont i j).2).abs
  have hφ_pos : ∀ s ∈ Set.Icc 0 T, 0 < φ s := by
    intro s hs
    have hne := hmiss s hs
    have hex : ∃ i j : Fin 2, X' t₀ i j ≠ X s i j ∨ Y' t₀ i j ≠ Y s i j := by
      by_contra hall
      push Not at hall
      apply hne
      exact Prod.ext (Matrix.ext fun i j => (hall i j).1) (Matrix.ext fun i j => (hall i j).2)
    obtain ⟨i₀, j₀, h0⟩ := hex
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    refine Finset.sum_pos' (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    rcases h0 with h | h
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h)) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hT.le⟩ hφ_cont.continuousOn
  let m : ℝ := φ s₀
  have hm_pos : 0 < m := hφ_pos s₀ hs₀
  refine ⟨m / 8, by linarith, fun M => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - t₀) / T)
  refine ⟨t₀ + (k : ℝ) * T, by have := (div_lt_iff₀ hT).mp hk; linarith, fun s => ?_⟩
  have hX'k : X' (t₀ + (k : ℝ) * T) = X' t₀ := by
    have := hPX'.nat_mul k t₀
    simpa [nsmul_eq_mul] using this
  have hY'k : Y' (t₀ + (k : ℝ) * T) = Y' t₀ := by
    have := hPY'.nat_mul k t₀
    simpa [nsmul_eq_mul] using this
  rw [hX'k, hY'k]
  let n : ℤ := ⌊s / T⌋
  let s' : ℝ := s - (n : ℝ) * T
  have hs'_mem : s' ∈ Set.Icc 0 T := by
    dsimp only [s', n]
    have h1 : (⌊s / T⌋ : ℝ) ≤ s / T := Int.floor_le (s / T)
    have h2 : s / T < (⌊s / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (s / T)
    have h1' : (⌊s / T⌋ : ℝ) * T ≤ s := (le_div_iff₀ hT).mp h1
    have h2' : s < ((⌊s / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h2
    exact ⟨by linarith, by linarith⟩
  have hXs' : X s = X s' := by
    have hadd : s = s' + (n : ℝ) * T := by dsimp only [s']; ring
    rw [hadd]
    have := hPX.int_mul n s'
    simpa [zsmul_eq_mul] using this
  have hYs' : Y s = Y s' := by
    have hadd : s = s' + (n : ℝ) * T := by dsimp only [s']; ring
    rw [hadd]
    have := hPY.int_mul n s'
    simpa [zsmul_eq_mul] using this
  rw [hXs', hYs']
  have hge : m ≤ φ s' := hmin hs'_mem
  by_contra hlt_all
  push Not at hlt_all
  have hsum_lt : φ s' < m := by
    dsimp only [φ]
    calc ∑ i : Fin 2, ∑ j : Fin 2, (|X' t₀ i j - X s' i j| + |Y' t₀ i j - Y s' i j|)
        < ∑ _i : Fin 2, ∑ _j : Fin 2, (m / 8 + m / 8) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          exact add_lt_add (hlt_all i j).1 (hlt_all i j).2
      _ = m := by simp; ring
  linarith

private lemma hasDerivAt_shift {f : ℝ → ℝ} {f' t δ : ℝ} (h : HasDerivAt f f' (t + δ)) :
    HasDerivAt (fun s => f (s + δ)) f' t := by
  have hc : HasDerivAt (f ∘ fun s : ℝ => s + δ) (f' * 1) t :=
    h.comp t ((hasDerivAt_id' t).add_const δ)
  rw [mul_one] at hc
  exact hc

private lemma part2 :
    ∀ (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ),
      0 < T → Function.Periodic X T → Function.Periodic Y T →
      (∃ s t, (X s, Y s) ≠ (X t, Y t)) →
      (∀ t i j,
        HasDerivAt (fun s => X s i j) ((Y t - (X t ^ 3 - X t)) i j) t ∧
        HasDerivAt (fun s => Y s i j) ((-X t) i j) t) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (X' Y' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
          Function.Periodic X' T ∧ Function.Periodic Y' T ∧
          (∀ t i j,
            HasDerivAt (fun s => X' s i j) ((Y' t - (X' t ^ 3 - X' t)) i j) t ∧
            HasDerivAt (fun s => Y' s i j) ((-X' t) i j) t) ∧
          (∀ i j, |X' 0 i j - X 0 i j| < ε ∧ |Y' 0 i j - Y 0 i j| < ε) ∧
          0 < c ∧ ∀ M : ℝ, ∃ t : ℝ, M ≤ t ∧
            ∀ s : ℝ, ∃ i j, c ≤ |X' t i j - X s i j| ∨ c ≤ |Y' t i j - Y s i j| := by
  intro X Y T hT hPX hPY hnc hsol ε hε
  have hcont : ∀ i j, Continuous (fun t => X t i j) ∧ Continuous (fun t => Y t i j) := by
    intro i j
    exact ⟨continuous_iff_continuousAt.mpr fun t => (hsol t i j).1.continuousAt,
           continuous_iff_continuousAt.mpr fun t => (hsol t i j).2.continuousAt⟩
  by_cases hscalar : ∀ t : ℝ, (∃ a : ℝ, X t = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∃ b : ℝ, Y t = b • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  · let x : ℝ → ℝ := fun t => X t 0 0
    let y : ℝ → ℝ := fun t => Y t 0 0
    have hX_sc : ∀ t, X t = x t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t => by
      obtain ⟨a, ha⟩ := (hscalar t).1
      have h00 : x t = a := by dsimp only [x]; rw [ha]; simp
      rw [h00]; exact ha
    have hY_sc : ∀ t, Y t = y t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t => by
      obtain ⟨b, hb⟩ := (hscalar t).2
      have h00 : y t = b := by dsimp only [y]; rw [hb]; simp
      rw [h00]; exact hb
    have hcont_x : Continuous x := (hcont 0 0).1
    have hcont_y : Continuous y := (hcont 0 0).2
    have hδ_close : ∃ η > 0, ∀ δ : ℝ, |δ| < η → |x δ - x 0| < ε ∧ |y δ - y 0| < ε := by
      obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt ε hε
      obtain ⟨η₂, hη₂, h2⟩ := Metric.continuousAt_iff.mp hcont_y.continuousAt ε hε
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun δ hδ => ?_⟩
      exact ⟨by simpa [Real.dist_eq] using h1 (by simpa [Real.dist_eq] using lt_of_lt_of_le hδ (min_le_left _ _)),
             by simpa [Real.dist_eq] using h2 (by simpa [Real.dist_eq] using lt_of_lt_of_le hδ (min_le_right _ _))⟩
    obtain ⟨η, hη, hclose_η⟩ := hδ_close
    have hex_shift : ∃ δ : ℝ, |δ| < η ∧ ∃ t₀ : ℝ, x (t₀ + δ) ≠ x t₀ ∨ y (t₀ + δ) ≠ y t₀ := by
      by_contra hall
      push Not at hall
      obtain ⟨s, t, hst⟩ := hnc
      obtain ⟨k, hk⟩ := exists_nat_gt (|t - s| / η)
      let N : ℕ := k + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      let step : ℝ := (t - s) / (N : ℝ)
      have hstep_lt : |step| < η := by
        dsimp only [step]
        rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
        have hk' := (div_lt_iff₀ hη).mp hk
        have hN_gt : (k : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        nlinarith
      have hwalk : ∀ m : ℕ, x (s + (m : ℝ) * step) = x s ∧ y (s + (m : ℝ) * step) = y s := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hadd : s + ((m + 1 : ℕ) : ℝ) * step = (s + (m : ℝ) * step) + step := by push_cast; ring
          rw [hadd]
          have h1 := hall step hstep_lt (s + (m : ℝ) * step)
          exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩
      have hfin := hwalk N
      have hts : s + (N : ℝ) * step = t := by dsimp only [step]; field_simp [hN_pos.ne']; ring
      rw [hts] at hfin
      apply hst
      exact Prod.ext (by rw [hX_sc s, hX_sc t, hfin.1]) (by rw [hY_sc s, hY_sc t, hfin.2])
    obtain ⟨δ, hδ_lt, t₀, ht₀_ne⟩ := hex_shift
    let X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Matrix.diagonal ![x t, x (t + δ)]
    let Y' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Matrix.diagonal ![y t, y (t + δ)]
    have hpx : Function.Periodic x T := fun t => by dsimp only [x]; rw [hPX t]
    have hpy : Function.Periodic y T := fun t => by dsimp only [y]; rw [hPY t]
    have hPX' : Function.Periodic X' T := fun t => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X', hpx t]
      rw [add_right_comm t T δ, hpx (t + δ)]
    have hPY' : Function.Periodic Y' T := fun t => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y', hpy t]
      rw [add_right_comm t T δ, hpy (t + δ)]
    have hderiv_xy : ∀ t : ℝ, HasDerivAt x (y t - (x t ^ 3 - x t)) t ∧ HasDerivAt y (-x t) t := by
      intro t
      have h0 := hsol t 0 0
      have hX3 : (X t ^ 3) 0 0 = x t ^ 3 := by
        rw [hX_sc t, smul_pow, one_pow]; simp
      refine ⟨?_, ?_⟩
      · simpa [x, y, hX3] using h0.1
      · simpa [x, y] using h0.2
    have hsol' : ∀ t i j,
        HasDerivAt (fun s => X' s i j) ((Y' t - (X' t ^ 3 - X' t)) i j) t ∧
        HasDerivAt (fun s => Y' s i j) ((-X' t) i j) t := by
      intro t i j
      have hcube : X' t ^ 3 = Matrix.diagonal ![x t ^ 3, x (t + δ) ^ 3] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [X', pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcube]
      fin_cases i <;> fin_cases j
      · simpa [X', Y'] using hderiv_xy t
      · simp [X', Y', hasDerivAt_const]
      · simp [X', Y', hasDerivAt_const]
      · simp only [X', Y', Fin.mk_one, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsh := hderiv_xy (t + δ)
        exact ⟨hasDerivAt_shift hsh.1, hasDerivAt_shift hsh.2⟩
    have hclose0 : ∀ i j, |X' 0 i j - X 0 i j| < ε ∧ |Y' 0 i j - Y 0 i j| < ε := by
      intro i j
      have h0 := hclose_η δ hδ_lt
      rw [hX_sc 0, hY_sc 0]
      fin_cases i <;> fin_cases j <;> simp [X', Y', hε, h0.1, h0.2]
    have hmiss : ∀ s ∈ Set.Icc 0 T, (X' t₀, Y' t₀) ≠ (X s, Y s) := by
      intro s _ hEq
      have hXeq := congrArg Prod.fst hEq
      have hYeq := congrArg Prod.snd hEq
      have hX00 : x t₀ = x s := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hXeq
        simpa [X', hX_sc s] using this
      have hX11 : x (t₀ + δ) = x s := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hXeq
        simpa [X', hX_sc s] using this
      have hY00 : y t₀ = y s := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hYeq
        simpa [Y', hY_sc s] using this
      have hY11 : y (t₀ + δ) = y s := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hYeq
        simpa [Y', hY_sc s] using this
      rcases ht₀_ne with h | h
      · exact h (hX11.trans hX00.symm)
      · exact h (hY11.trans hY00.symm)
    obtain ⟨c, hc, hgap⟩ := periodic_gap_of_not_on_orbit hT hPX hPY hPX' hPY' hcont hmiss
    exact ⟨X', Y', c, hPX', hPY', hsol', hclose0, hc, hgap⟩
  · push Not at hscalar
    obtain ⟨t₀, ht₀⟩ := hscalar
    have hcont_deriv : ∀ i j, Continuous (fun t => (Y t - (X t ^ 3 - X t)) i j) ∧
        Continuous (fun t => (-X t) i j) := by
      intro i j
      constructor
      · have hX3_cont : ∀ a b, Continuous (fun t => (X t ^ 3) a b) := by
          intro a b
          have heq : (fun t => (X t ^ 3) a b) =
              fun t => ∑ k : Fin 2, ∑ l : Fin 2, X t a k * X t k l * X t l b := by
            funext t
            have hc3 : X t ^ 3 = X t * X t * X t := by rw [pow_succ, pow_succ, pow_one]
            rw [hc3]
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          rw [heq]
          exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
            ((hcont a k).1.mul (hcont k l).1).mul (hcont l b).1
        have hsub : (fun t => (Y t - (X t ^ 3 - X t)) i j) =
            fun t => Y t i j - ((X t ^ 3) i j - X t i j) := by funext t; simp
        rw [hsub]
        exact (hcont i j).2.sub ((hX3_cont i j).sub (hcont i j).1)
      · have hneg : (fun t => (-X t) i j) = fun t => -(X t i j) := by funext t; simp
        rw [hneg]
        exact (hcont i j).1.neg
    have hLip_all : ∃ L : ℝ, 0 ≤ L ∧ ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, ∀ i j,
        |X t₁ i j - X t₂ i j| ≤ L * |t₁ - t₂| ∧ |Y t₁ i j - Y t₂ i j| ≤ L * |t₁ - t₂| := by
      have hexX : ∀ p : Fin 2 × Fin 2, ∃ L : ℝ, 0 ≤ L ∧
          ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |X t₁ p.1 p.2 - X t₂ p.1 p.2| ≤ L * |t₁ - t₂| :=
        fun p => entry_lipschitz_of_hasDerivAt hT (fun t => (hsol t p.1 p.2).1) (hcont_deriv p.1 p.2).1
      have hexY : ∀ p : Fin 2 × Fin 2, ∃ L : ℝ, 0 ≤ L ∧
          ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |Y t₁ p.1 p.2 - Y t₂ p.1 p.2| ≤ L * |t₁ - t₂| :=
        fun p => entry_lipschitz_of_hasDerivAt hT (fun t => (hsol t p.1 p.2).2) (hcont_deriv p.1 p.2).2
      choose LX hLX_nn hLX using hexX
      choose LY hLY_nn hLY using hexY
      let L : ℝ := ∑ p : Fin 2 × Fin 2, (LX p + LY p)
      have hL_nn : 0 ≤ L := Finset.sum_nonneg fun p _ => add_nonneg (hLX_nn p) (hLY_nn p)
      refine ⟨L, hL_nn, fun t₁ ht₁ t₂ ht₂ i j => ?_⟩
      have hleX : LX (i, j) ≤ L := by
        have h1 : LX (i, j) ≤ LX (i, j) + LY (i, j) := le_add_of_nonneg_right (hLY_nn (i, j))
        have h2 : LX (i, j) + LY (i, j) ≤ L :=
          Finset.single_le_sum (fun p _ => add_nonneg (hLX_nn p) (hLY_nn p)) (Finset.mem_univ (i, j))
        exact le_trans h1 h2
      have hleY : LY (i, j) ≤ L := by
        have h1 : LY (i, j) ≤ LX (i, j) + LY (i, j) := le_add_of_nonneg_left (hLX_nn (i, j))
        have h2 : LX (i, j) + LY (i, j) ≤ L :=
          Finset.single_le_sum (fun p _ => add_nonneg (hLX_nn p) (hLY_nn p)) (Finset.mem_univ (i, j))
        exact le_trans h1 h2
      exact ⟨le_trans (hLX (i, j) t₁ ht₁ t₂ ht₂) (mul_le_mul_of_nonneg_right hleX (abs_nonneg _)),
             le_trans (hLY (i, j) t₁ ht₁ t₂ ht₂) (mul_le_mul_of_nonneg_right hleY (abs_nonneg _))⟩
    obtain ⟨L, hL_nn, hLip⟩ := hLip_all
    let B₀ : ℝ := 1 + ∑ i : Fin 2, ∑ j : Fin 2, (|X 0 i j| + |Y 0 i j|)
    have hB₀_pos : 0 < B₀ := by
      dsimp only [B₀]
      have : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, (|X 0 i j| + |Y 0 i j|) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith
    have hX0_le : ∀ i j, |X 0 i j| ≤ B₀ := fun i j => by
      have h1 : |X 0 i j| ≤ |X 0 i j| + |Y 0 i j| := le_add_of_nonneg_right (abs_nonneg _)
      have h2 : |X 0 i j| + |Y 0 i j| ≤ ∑ j' : Fin 2, (|X 0 i j'| + |Y 0 i j'|) :=
        Finset.single_le_sum (f := fun j' => |X 0 i j'| + |Y 0 i j'|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
      have h3 : (∑ j' : Fin 2, (|X 0 i j'| + |Y 0 i j'|)) ≤
          ∑ i' : Fin 2, ∑ j' : Fin 2, (|X 0 i' j'| + |Y 0 i' j'|) :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 2, (|X 0 i' j'| + |Y 0 i' j'|))
          (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i)
      dsimp only [B₀]; linarith
    have hY0_le : ∀ i j, |Y 0 i j| ≤ B₀ := fun i j => by
      have h1 : |Y 0 i j| ≤ |X 0 i j| + |Y 0 i j| := le_add_of_nonneg_left (abs_nonneg _)
      have h2 : |X 0 i j| + |Y 0 i j| ≤ ∑ j' : Fin 2, (|X 0 i j'| + |Y 0 i j'|) :=
        Finset.single_le_sum (f := fun j' => |X 0 i j'| + |Y 0 i j'|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
      have h3 : (∑ j' : Fin 2, (|X 0 i j'| + |Y 0 i j'|)) ≤
          ∑ i' : Fin 2, ∑ j' : Fin 2, (|X 0 i' j'| + |Y 0 i' j'|) :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 2, (|X 0 i' j'| + |Y 0 i' j'|))
          (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i)
      dsimp only [B₀]; linarith
    let δ : ℝ := min (1 / 4) (ε / (64 * B₀))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_eps : 64 * B₀ * δ ≤ ε := by
      have : δ ≤ ε / (64 * B₀) := min_le_right _ _
      have := (le_div_iff₀ (show (0 : ℝ) < 64 * B₀ by positivity)).mp this
      linarith
    have hconj_close : ∀ (P Q A : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i j, |P i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 2 * δ) →
        (∀ i j, |Q i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4 * δ) →
        (∀ i j, |A i j| ≤ B₀) →
        ∀ i j, |(P * A * Q) i j - A i j| < ε := by
      intro P Q A hP hQ hA i j
      have hsplit : P * A * Q - A =
          (P - 1) * A * Q + A * (Q - 1) := by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      have hQ_le : ∀ a b, |Q a b| ≤ 2 := by
        intro a b
        have h1 : |Q a b - (1 : Matrix (Fin 2) (Fin 2) ℝ) a b| ≤ 4 * δ := hQ a b
        have h2 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) a b| ≤ 1 := by
          fin_cases a <;> fin_cases b <;> simp
        have h3 := abs_sub_abs_le_abs_sub (Q a b) ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)
        linarith
      have hterm1 : |((P - 1) * A * Q) i j| ≤ 16 * δ * B₀ := by
        simp only [Matrix.mul_apply, Matrix.sub_apply]
        calc |∑ k : Fin 2, (∑ l : Fin 2, (P i l - (1 : Matrix (Fin 2) (Fin 2) ℝ) i l) * A l k) * Q k j|
            ≤ ∑ k : Fin 2, |(∑ l : Fin 2, (P i l - (1 : Matrix (Fin 2) (Fin 2) ℝ) i l) * A l k) * Q k j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin 2, (8 * δ * B₀) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              have hinner : |∑ l : Fin 2, (P i l - (1 : Matrix (Fin 2) (Fin 2) ℝ) i l) * A l k| ≤
                  4 * δ * B₀ := by
                calc |∑ l : Fin 2, (P i l - (1 : Matrix (Fin 2) (Fin 2) ℝ) i l) * A l k|
                    ≤ ∑ l : Fin 2, |(P i l - (1 : Matrix (Fin 2) (Fin 2) ℝ) i l) * A l k| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _l : Fin 2, (2 * δ * B₀) := by
                      refine Finset.sum_le_sum fun l _ => ?_
                      rw [abs_mul]
                      exact mul_le_mul (hP i l) (hA l k) (abs_nonneg _) (by positivity)
                  _ = 4 * δ * B₀ := by simp; ring
              calc |∑ l : Fin 2, (P i l - (1 : Matrix (Fin 2) (Fin 2) ℝ) i l) * A l k| * |Q k j|
                  ≤ (4 * δ * B₀) * 2 := mul_le_mul hinner (hQ_le k j) (abs_nonneg _) (by positivity)
                _ = 8 * δ * B₀ := by ring
          _ = 16 * δ * B₀ := by simp; ring
      have hterm2 : |(A * (Q - 1)) i j| ≤ 8 * δ * B₀ := by
        simp only [Matrix.mul_apply, Matrix.sub_apply]
        calc |∑ k : Fin 2, A i k * (Q k j - (1 : Matrix (Fin 2) (Fin 2) ℝ) k j)|
            ≤ ∑ k : Fin 2, |A i k * (Q k j - (1 : Matrix (Fin 2) (Fin 2) ℝ) k j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin 2, (B₀ * (4 * δ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hA i k) (hQ k j) (abs_nonneg _) hB₀_pos.le
          _ = 8 * δ * B₀ := by simp; ring
      have heval : (P * A * Q) i j - A i j = ((P - 1) * A * Q) i j + (A * (Q - 1)) i j := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hsplit
        simpa using this
      rw [heval]
      have htri := abs_add_le (((P - 1) * A * Q) i j) ((A * (Q - 1)) i j)
      have hpos_gap : 0 < 40 * δ * B₀ := by positivity
      linarith
    have hex_PQ : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
        P * Q = 1 ∧ Q * P = 1 ∧
        (∀ i j, |P i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 2 * δ) ∧
        (∀ i j, |Q i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4 * δ) ∧
        ∀ s ∈ Set.Icc 0 T, (P * X t₀ * Q, P * Y t₀ * Q) ≠ (X s, Y s) := by
      by_cases hXns : ¬ ∃ a : ℝ, X t₀ = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      · obtain ⟨P, Q, hPQ, hQP, hPb, hQb, havoid⟩ :=
          exists_conj_avoiding_curve hXns hT hL_nn
            (fun t₁ ht₁ t₂ ht₂ i j => (hLip t₁ ht₁ t₂ ht₂ i j).1) hδ_pos hδ_le
        exact ⟨P, Q, hPQ, hQP, hPb, hQb, fun s hs hEq => havoid s hs (congrArg Prod.fst hEq)⟩
      · push Not at hXns
        have hYns : ¬ ∃ b : ℝ, Y t₀ = b • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
          fun ⟨b, hb⟩ => ht₀ hXns b hb
        obtain ⟨P, Q, hPQ, hQP, hPb, hQb, havoid⟩ :=
          exists_conj_avoiding_curve hYns hT hL_nn
            (fun t₁ ht₁ t₂ ht₂ i j => (hLip t₁ ht₁ t₂ ht₂ i j).2) hδ_pos hδ_le
        exact ⟨P, Q, hPQ, hQP, hPb, hQb, fun s hs hEq => havoid s hs (congrArg Prod.snd hEq)⟩
    obtain ⟨P, Q, hPQ, hQP, hPb, hQb, hmiss⟩ := hex_PQ
    let X' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => P * X t * Q
    let Y' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => P * Y t * Q
    have hPX' : Function.Periodic X' T := fun t => by dsimp only [X']; rw [hPX t]
    have hPY' : Function.Periodic Y' T := fun t => by dsimp only [Y']; rw [hPY t]
    have hsol' := conj_sol hQP hsol
    have hclose0 : ∀ i j, |X' 0 i j - X 0 i j| < ε ∧ |Y' 0 i j - Y 0 i j| < ε := fun i j =>
      ⟨hconj_close P Q (X 0) hPb hQb hX0_le i j, hconj_close P Q (Y 0) hPb hQb hY0_le i j⟩
    obtain ⟨c, hc, hgap⟩ := periodic_gap_of_not_on_orbit hT hPX hPY hPX' hPY' hcont hmiss
    exact ⟨X', Y', c, hPX', hPY', hsol', hclose0, hc, hgap⟩

/-! ### Section 3: Question 3 (infinity is not structurally unstable) -/

private def xn (t : ℝ) : ℝ :=
  Real.exp (t / 2) * Real.cos (Real.sqrt 3 / 2 * t)

private def yn (t : ℝ) : ℝ :=
  Real.exp (t / 2) *
    (-(1 / 2) * Real.cos (Real.sqrt 3 / 2 * t) -
      (Real.sqrt 3 / 2) * Real.sin (Real.sqrt 3 / 2 * t))

private def Xn (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, xn t; 0, 0]
private def Yn (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, yn t; 0, 0]

private lemma Xn_cube (t : ℝ) : Xn t ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xn, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma nilpotent_deriv (t : ℝ) :
    HasDerivAt xn (yn t + xn t) t ∧ HasDerivAt yn (-xn t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    simpa [mul_comm] using h1.exp
  have harg : HasDerivAt (fun s : ℝ => Real.sqrt 3 / 2 * s) (Real.sqrt 3 / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt 3 / 2)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (Real.sqrt 3 / 2 * s))
      (-Real.sin (Real.sqrt 3 / 2 * t) * (Real.sqrt 3 / 2)) t :=
    (Real.hasDerivAt_cos _).comp t harg
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.sqrt 3 / 2 * s))
      (Real.cos (Real.sqrt 3 / 2 * t) * (Real.sqrt 3 / 2)) t :=
    (Real.hasDerivAt_sin _).comp t harg
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · refine (he.mul hcos).congr_deriv ?_
    dsimp only [xn, yn]
    ring
  · have hlin : HasDerivAt
        (fun s : ℝ => -(1 / 2) * Real.cos (Real.sqrt 3 / 2 * s) -
          (Real.sqrt 3 / 2) * Real.sin (Real.sqrt 3 / 2 * s))
        (-(1 / 2) * (-Real.sin (Real.sqrt 3 / 2 * t) * (Real.sqrt 3 / 2)) -
          (Real.sqrt 3 / 2) * (Real.cos (Real.sqrt 3 / 2 * t) * (Real.sqrt 3 / 2))) t :=
      (hcos.const_mul (-(1 / 2))).sub (hsin.const_mul (Real.sqrt 3 / 2))
    refine (he.mul hlin).congr_deriv ?_
    dsimp only [xn]
    have hmul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(1 / 4) * Real.exp (t / 2) * Real.cos (Real.sqrt 3 / 2 * t) * hmul

private lemma part3 :
    ∃ K : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ),
      IsCompact K ∧
      ∀ K' : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ),
        IsCompact K' → K ⊆ K' →
        ∃ X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ t i j,
            HasDerivAt (fun s => X s i j) ((Y t - (X t ^ 3 - X t)) i j) t ∧
            HasDerivAt (fun s => Y s i j) ((-X t) i j) t) ∧
          (X 0, Y 0) ∉ K' ∧
          ∃ t : ℝ, t ≤ 0 ∧ (X t, Y t) ∈ K := by
  let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) := B ×ˢ B
  have hB_comp : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK_comp : IsCompact K := hB_comp.prod hB_comp
  refine ⟨K, hK_comp, fun K' hK'_comp _ => ?_⟩
  have hproj_cont : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => p.1 0 1) :=
    ((continuous_apply (1 : Fin 2)).comp
      (continuous_apply (0 : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0)).comp
      continuous_fst
  have hbdd : BddAbove ((fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => p.1 0 1) '' K') :=
    (hK'_comp.image hproj_cont).bddAbove
  obtain ⟨R, hR⟩ := hbdd
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (Real.sqrt 3 / (2 * Real.pi) * Real.log (max R 1 + 1)))
  let t₀ : ℝ := 4 * Real.pi * (N : ℝ) / Real.sqrt 3
  have ht₀_nn : 0 ≤ t₀ := by positivity
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Xn (t + t₀)
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Yn (t + t₀)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro t i j
    have hcube : X t ^ 3 = 0 := Xn_cube (t + t₀)
    rw [hcube, zero_sub, sub_neg_eq_add]
    have hdn := nilpotent_deriv (t + t₀)
    fin_cases i <;> fin_cases j
    · simp [X, Y, Xn, Yn, hasDerivAt_const]
    · simp only [X, Y, Xn, Yn, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.neg_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hasDerivAt_shift hdn.1, hasDerivAt_shift hdn.2⟩
    · simp [X, Y, Xn, Yn, hasDerivAt_const]
    · simp [X, Y, Xn, Yn, hasDerivAt_const]
  · intro hmem
    have hleR : X 0 0 1 ≤ R := hR ⟨(X 0, Y 0), hmem, rfl⟩
    have harg : Real.sqrt 3 / 2 * t₀ = (N : ℝ) * (2 * Real.pi) := by
      dsimp only [t₀]; field_simp [hsqrt3_pos.ne']; ring
    have hcos1 : Real.cos (Real.sqrt 3 / 2 * t₀) = 1 := by
      rw [harg]
      simp [Real.cos_nat_mul_two_pi]
    have hX01 : X 0 0 1 = Real.exp (t₀ / 2) := by
      simp only [X, Xn, zero_add, xn, hcos1, mul_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    have hlog_lt : Real.log (max R 1 + 1) < t₀ / 2 := by
      have h1 : Real.sqrt 3 / (2 * Real.pi) * Real.log (max R 1 + 1) < (N : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hN
      have h2 : 0 < 2 * Real.pi / Real.sqrt 3 := by positivity
      have h3 := mul_lt_mul_of_pos_left h1 h2
      have hlhs : 2 * Real.pi / Real.sqrt 3 * (Real.sqrt 3 / (2 * Real.pi) * Real.log (max R 1 + 1)) =
          Real.log (max R 1 + 1) := by
        field_simp [hsqrt3_pos.ne', Real.pi_pos.ne']
      have hrhs : 2 * Real.pi / Real.sqrt 3 * (N : ℝ) = t₀ / 2 := by
        dsimp only [t₀]; ring
      linarith
    have hexp_gt : max R 1 + 1 < Real.exp (t₀ / 2) := by
      have hpos : 0 < max R 1 + 1 := by linarith [le_max_right R 1]
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hR_le : R ≤ max R 1 := le_max_left R 1
    linarith
  · refine ⟨-t₀ - 2, by linarith, ?_⟩
    have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      exact hexp1_gt2
    have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hadd : -t₀ - 2 + t₀ = -2 := by ring
    have hxn_abs : |xn (-2)| ≤ 1 := by
      dsimp only [xn]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : (-2 : ℝ) / 2 = -1 := by norm_num
      rw [h1]
      have hc := Real.abs_cos_le_one (Real.sqrt 3 / 2 * (-2))
      nlinarith [Real.exp_pos (-1 : ℝ)]
    have hyn_abs : |yn (-2)| ≤ 1 := by
      dsimp only [yn]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : (-2 : ℝ) / 2 = -1 := by norm_num
      rw [h1]
      have hc := Real.abs_cos_le_one (Real.sqrt 3 / 2 * (-2))
      have hs := Real.abs_sin_le_one (Real.sqrt 3 / 2 * (-2))
      have hinner : |-(1 / 2) * Real.cos (Real.sqrt 3 / 2 * (-2)) -
          (Real.sqrt 3 / 2) * Real.sin (Real.sqrt 3 / 2 * (-2))| ≤ 2 := by
        calc |-(1 / 2) * Real.cos (Real.sqrt 3 / 2 * (-2)) -
              (Real.sqrt 3 / 2) * Real.sin (Real.sqrt 3 / 2 * (-2))|
            ≤ |-(1 / 2) * Real.cos (Real.sqrt 3 / 2 * (-2))| +
              |(Real.sqrt 3 / 2) * Real.sin (Real.sqrt 3 / 2 * (-2))| := abs_sub _ _
          _ = (1 / 2) * |Real.cos (Real.sqrt 3 / 2 * (-2))| +
              (Real.sqrt 3 / 2) * |Real.sin (Real.sqrt 3 / 2 * (-2))| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)]
          _ ≤ (1 / 2) * 1 + (Real.sqrt 3 / 2) * 1 := by nlinarith
          _ ≤ 2 := by linarith
      nlinarith [Real.exp_pos (-1 : ℝ)]
    constructor
    · intro i _ j _
      dsimp only [X, Xn]
      rw [hadd]
      fin_cases i <;> fin_cases j <;> simp [Set.mem_Icc]
      exact abs_le.mp hxn_abs
    · intro i _ j _
      dsimp only [Y, Yn]
      rw [hadd]
      fin_cases i <;> fin_cases j <;> simp [Set.mem_Icc]
      exact abs_le.mp hyn_abs

end OMA.Mo254235C2

theorem OMA.solution : type_of% @OMA.S_mo_254235_c2.main :=
  ⟨OMA.Mo254235C2.part1, OMA.Mo254235C2.part2, OMA.Mo254235C2.part3⟩
