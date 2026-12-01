import OMAStatements.S_mo_403485
import Mathlib

namespace OMA.S_mo_403485.Proof

private def vec2 (a b : ℝ) : Fin 2 → ℝ
  | 0 => a
  | 1 => b

private lemma dot2_comm (u v : Fin 2 → ℝ) : dot2 u v = dot2 v u := by
  unfold dot2; ring

private lemma dot2_self_nonneg (u : Fin 2 → ℝ) : 0 ≤ dot2 u u := by
  unfold dot2; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

private lemma dot2_sq_le (u v : Fin 2 → ℝ) : dot2 u v ^ 2 ≤ dot2 u u * dot2 v v := by
  unfold dot2; nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

private lemma norm2_nonneg (u : Fin 2 → ℝ) : 0 ≤ norm2 u :=
  Real.sqrt_nonneg _

private lemma norm2_sq (u : Fin 2 → ℝ) : norm2 u ^ 2 = dot2 u u :=
  Real.sq_sqrt (dot2_self_nonneg u)

private lemma dist2_nonneg (u v : Fin 2 → ℝ) : 0 ≤ dist2 u v :=
  norm2_nonneg _

private lemma dist2_sq (u v : Fin 2 → ℝ) : dist2 u v ^ 2 = dot2 (u - v) (u - v) :=
  norm2_sq _

private lemma dist2_comm (u v : Fin 2 → ℝ) : dist2 u v = dist2 v u := by
  unfold dist2 norm2 dot2
  congr 1; simp [Pi.sub_apply]; ring

private lemma dist2_self (u : Fin 2 → ℝ) : dist2 u u = 0 := by
  unfold dist2 norm2 dot2; simp

private lemma eq_of_dist2_sq_eq_zero {u v : Fin 2 → ℝ} (h : dist2 u v ^ 2 = 0) : u = v := by
  rw [dist2_sq] at h
  unfold dot2 at h
  simp only [Pi.sub_apply] at h
  funext i
  fin_cases i
  · change u 0 = v 0; nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  · change u 1 = v 1; nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]

private lemma dot2_le_norm2_mul_norm2 (u v : Fin 2 → ℝ) :
    dot2 u v ≤ norm2 u * norm2 v := by
  have hsq : dot2 u v ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]
    exact dot2_sq_le u v
  have hnn : 0 ≤ norm2 u * norm2 v := mul_nonneg (norm2_nonneg u) (norm2_nonneg v)
  nlinarith [sq_nonneg (dot2 u v - norm2 u * norm2 v)]

private lemma dot2_sub_left (u v w : Fin 2 → ℝ) :
    dot2 (u - v) w = dot2 u w - dot2 v w := by
  unfold dot2; simp [Pi.sub_apply]; ring

private lemma dot2_add_left (u v w : Fin 2 → ℝ) :
    dot2 (u + v) w = dot2 u w + dot2 v w := by
  unfold dot2; simp [Pi.add_apply]; ring

private lemma dot2_neg_right (u v : Fin 2 → ℝ) :
    dot2 u (-v) = -dot2 u v := by
  unfold dot2; simp [Pi.neg_apply]; ring

private lemma dot2_smul_left (c : ℝ) (u v : Fin 2 → ℝ) :
    dot2 (c • u) v = c * dot2 u v := by
  unfold dot2; simp [Pi.smul_apply]; ring

private lemma dot2_smul_right (c : ℝ) (u v : Fin 2 → ℝ) :
    dot2 u (c • v) = c * dot2 u v := by
  unfold dot2; simp [Pi.smul_apply]; ring

private lemma unitVec_dot_self (θ : ℝ) : dot2 (unitVec θ) (unitVec θ) = 1 := by
  unfold dot2 unitVec
  dsimp only
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma unitVec_norm (θ : ℝ) : norm2 (unitVec θ) = 1 := by
  unfold norm2; rw [unitVec_dot_self, Real.sqrt_one]

private lemma unitVec_add_pi (θ : ℝ) : unitVec (θ + Real.pi) = -unitVec θ := by
  funext i; fin_cases i <;> simp [unitVec, Real.cos_add_pi, Real.sin_add_pi]

private lemma exists_unitVec_dot_eq_norm2 (v : Fin 2 → ℝ) :
    ∃ θ : ℝ, dot2 v (unitVec θ) = norm2 v := by
  by_cases h0 : norm2 v = 0
  · refine ⟨0, ?_⟩
    have hd : dot2 v v = 0 := by rw [← norm2_sq, h0]; ring
    unfold dot2 at hd
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [h0]; unfold dot2; rw [hv0, hv1]; ring
  · have hr_pos : 0 < norm2 v := lt_of_le_of_ne (norm2_nonneg v) (Ne.symm h0)
    have hr_sq : norm2 v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [norm2_sq]; unfold dot2; ring
    have ha_le : v 0 / norm2 v ≤ 1 := by
      rw [div_le_one hr_pos]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 - norm2 v)]
    have ha_ge : -1 ≤ v 0 / norm2 v := by
      rw [le_div_iff₀ hr_pos]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 + norm2 v)]
    set θ₀ := Real.arccos (v 0 / norm2 v)
    have hcos : Real.cos θ₀ = v 0 / norm2 v := Real.cos_arccos ha_ge ha_le
    have hsin : Real.sin θ₀ = |v 1| / norm2 v := by
      rw [Real.sin_arccos]
      have h1 : 1 - (v 0 / norm2 v) ^ 2 = (|v 1| / norm2 v) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
        field_simp [h0]
        linarith
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg _) (le_of_lt hr_pos))]
    rcases le_or_gt 0 (v 1) with hv1 | hv1
    · refine ⟨θ₀, ?_⟩
      unfold dot2 unitVec; dsimp only
      rw [hcos, hsin, abs_of_nonneg hv1]
      field_simp [h0]; linarith
    · refine ⟨-θ₀, ?_⟩
      unfold dot2 unitVec; dsimp only
      rw [Real.cos_neg, Real.sin_neg, hcos, hsin, abs_of_neg hv1]
      field_simp [h0]; linarith

private lemma continuous_dot2_right (u : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => dot2 x u) := by
  unfold dot2
  exact ((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const)

private lemma bddAbove_dot2_image {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (θ : ℝ) :
    BddAbove ((fun x => dot2 x (unitVec θ)) '' K) :=
  (hK.image (continuous_dot2_right (unitVec θ))).bddAbove

private lemma dot2_le_supportFun {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) {x : Fin 2 → ℝ}
    (hx : x ∈ K) (θ : ℝ) :
    dot2 x (unitVec θ) ≤ supportFun K θ :=
  le_csSup (bddAbove_dot2_image hK θ) ⟨x, hx, rfl⟩

private lemma dist2_le_width {K : Set (Fin 2 → ℝ)} {w : ℝ} (hK : IsConstantWidthBody K w)
    {x y : Fin 2 → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    dist2 x y ≤ w := by
  obtain ⟨θ, hθ⟩ := exists_unitVec_dot_eq_norm2 (x - y)
  have h1 : dot2 x (unitVec θ) ≤ supportFun K θ := dot2_le_supportFun hK.2.1 hx θ
  have h2 : dot2 y (unitVec (θ + Real.pi)) ≤ supportFun K (θ + Real.pi) :=
    dot2_le_supportFun hK.2.1 hy (θ + Real.pi)
  rw [unitVec_add_pi, dot2_neg_right] at h2
  have hw := hK.2.2.2 θ
  unfold dist2
  rw [← hθ, dot2_sub_left]
  linarith

private lemma continuous_supportFun {K : Set (Fin 2 → ℝ)} (hne : K.Nonempty) (hK : IsCompact K) :
    Continuous (supportFun K) := by
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
  have hM_nn : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hne
    have h := Metric.mem_closedBall.mp (hM hx)
    exact le_trans dist_nonneg h
  have hbound : ∀ x ∈ K, |x 0| ≤ M ∧ |x 1| ≤ M := by
    intro x hx
    have h := Metric.mem_closedBall.mp (hM hx)
    rw [dist_zero_right] at h
    constructor
    · exact le_trans (norm_le_pi_norm x 0) h
    · exact le_trans (norm_le_pi_norm x 1) h
  have hlip : ∀ θ₁ θ₂ : ℝ, supportFun K θ₁ ≤ supportFun K θ₂ + 2 * M * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h2 : dot2 x (unitVec θ₂) ≤ supportFun K θ₂ := dot2_le_supportFun hK hx θ₂
    have hcos : |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by
      have := Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
      simpa [Real.dist_eq] using this
    have hsin : |Real.sin θ₁ - Real.sin θ₂| ≤ |θ₁ - θ₂| := by
      have := Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
      simpa [Real.dist_eq] using this
    have hxM := hbound x hx
    have hdiff : dot2 x (unitVec θ₁) - dot2 x (unitVec θ₂) ≤ 2 * M * |θ₁ - θ₂| := by
      have heq : dot2 x (unitVec θ₁) - dot2 x (unitVec θ₂) =
          x 0 * (Real.cos θ₁ - Real.cos θ₂) + x 1 * (Real.sin θ₁ - Real.sin θ₂) := by
        unfold dot2 unitVec; dsimp only; ring
      rw [heq]
      have t0 : x 0 * (Real.cos θ₁ - Real.cos θ₂) ≤ M * |θ₁ - θ₂| :=
        le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul hxM.1 hcos (abs_nonneg _) hM_nn)
      have t1 : x 1 * (Real.sin θ₁ - Real.sin θ₂) ≤ M * |θ₁ - θ₂| :=
        le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul hxM.2 hsin (abs_nonneg _) hM_nn)
      linarith
    linarith
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (2 * M + 1), div_pos hε (by linarith), fun θ' hθ' => ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  have h1 := hlip θ' θ
  have h2 := hlip θ θ'
  rw [abs_sub_comm θ θ'] at h2
  have habs : |supportFun K θ' - supportFun K θ| ≤ 2 * M * |θ' - θ| := by
    rw [abs_le]; constructor <;> linarith
  have hlt : 2 * M * |θ' - θ| < (2 * M + 1) * (ε / (2 * M + 1)) := by
    have hstep1 : 2 * M * |θ' - θ| ≤ (2 * M + 1) * |θ' - θ| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hstep2 : (2 * M + 1) * |θ' - θ| < (2 * M + 1) * (ε / (2 * M + 1)) :=
      mul_lt_mul_of_pos_left hθ' (by linarith)
    linarith
  rw [mul_div_cancel₀ ε (by linarith)] at hlt
  linarith

private lemma cauchyPerimeter_eq_pi_mul {K : Set (Fin 2 → ℝ)} {w : ℝ}
    (hK : IsConstantWidthBody K w) :
    cauchyPerimeter K = Real.pi * w := by
  have hcont : Continuous (supportFun K) := continuous_supportFun hK.1 hK.2.1
  have hint1 : IntervalIntegrable (supportFun K) MeasureTheory.volume 0 Real.pi :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (supportFun K) MeasureTheory.volume Real.pi (2 * Real.pi) :=
    hcont.intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun θ => supportFun K (θ + Real.pi)) MeasureTheory.volume 0 Real.pi :=
    (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  unfold cauchyPerimeter
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hshift : (∫ θ in Real.pi..(2 * Real.pi), supportFun K θ) =
      ∫ θ in (0 : ℝ)..Real.pi, supportFun K (θ + Real.pi) := by
    have h := intervalIntegral.integral_comp_add_right (f := supportFun K) (a := (0 : ℝ))
      (b := Real.pi) Real.pi
    rw [zero_add, ← two_mul] at h
    exact h.symm
  rw [hshift, ← intervalIntegral.integral_add hint1 hint3]
  have hfun : (fun θ => supportFun K θ + supportFun K (θ + Real.pi)) = fun _ => w := by
    funext θ; exact hK.2.2.2 θ
  rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private def ball2 (O : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) :=
  { x | dist2 x O ≤ r }

private lemma continuous_dist2_left (O : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => dist2 x O) := by
  unfold dist2 norm2 dot2
  refine Real.continuous_sqrt.comp ?_
  have h0 : Continuous (fun x : Fin 2 → ℝ => x 0 - O 0) :=
    (continuous_apply 0).sub continuous_const
  have h1 : Continuous (fun x : Fin 2 → ℝ => x 1 - O 1) :=
    (continuous_apply 1).sub continuous_const
  exact Continuous.add (Continuous.mul h0 h0) (Continuous.mul h1 h1)

private lemma isClosed_ball2 (O : Fin 2 → ℝ) (r : ℝ) : IsClosed (ball2 O r) :=
  isClosed_le (continuous_dist2_left O) continuous_const

private lemma isBounded_ball2 (O : Fin 2 → ℝ) (r : ℝ) : Bornology.IsBounded (ball2 O r) := by
  rw [Metric.isBounded_iff_subset_closedBall O]
  refine ⟨max r 0, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (le_max_right r 0)]
  intro i
  rw [Real.dist_eq]
  have hsq : (x i - O i) ^ 2 ≤ dist2 x O ^ 2 := by
    rw [dist2_sq]; unfold dot2; fin_cases i <;> simp [Pi.sub_apply] <;> nlinarith
  have hle : |x i - O i| ≤ dist2 x O :=
    (sq_le_sq₀ (abs_nonneg (x i - O i)) (dist2_nonneg x O)).mp (by rwa [sq_abs])
  exact le_trans hle (le_trans hx (le_max_left r 0))

private lemma isCompact_ball2 (O : Fin 2 → ℝ) (r : ℝ) : IsCompact (ball2 O r) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_ball2 O r) (isBounded_ball2 O r)

private lemma convex_ball2 (O : Fin 2 → ℝ) (r : ℝ) : Convex ℝ (ball2 O r) := by
  intro x hx y hy a b ha hb hab
  change dist2 (a • x + b • y) O ≤ r
  have hr_nn : 0 ≤ r := le_trans (dist2_nonneg x O) hx
  have hsub : a • x + b • y - O = a • (x - O) + b • (y - O) := by
    funext i; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    linear_combination O i * hab
  have hsq : dist2 (a • x + b • y) O ^ 2 ≤ r ^ 2 := by
    rw [dist2_sq, hsub]
    have hexp : dot2 (a • (x - O) + b • (y - O)) (a • (x - O) + b • (y - O)) =
        a ^ 2 * dist2 x O ^ 2 + 2 * a * b * dot2 (x - O) (y - O) + b ^ 2 * dist2 y O ^ 2 := by
      rw [dist2_sq, dist2_sq]
      unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
    rw [hexp]
    have hcs := dot2_le_norm2_mul_norm2 (x - O) (y - O)
    change dot2 (x - O) (y - O) ≤ dist2 x O * dist2 y O at hcs
    have h1 : dist2 x O ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (dist2_nonneg x O) hx 2
    have h2 : dist2 y O ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (dist2_nonneg y O) hy 2
    have h3 : dist2 x O * dist2 y O ≤ r * r :=
      mul_le_mul hx hy (dist2_nonneg y O) hr_nn
    have h4 : 2 * a * b * dot2 (x - O) (y - O) ≤ 2 * a * b * (r * r) :=
      mul_le_mul_of_nonneg_left (le_trans hcs h3) (by positivity)
    have h5 : a ^ 2 * dist2 x O ^ 2 ≤ a ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have h6 : b ^ 2 * dist2 y O ^ 2 ≤ b ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
    have hsum : (a + b) ^ 2 * r ^ 2 = r ^ 2 := by rw [hab]; ring
    nlinarith
  exact (sq_le_sq₀ (dist2_nonneg _ _) hr_nn).mp hsq

private lemma reuleaux_support_of_cone {v0 v1 v2 : Fin 2 → ℝ} {d : ℝ} (hd : 0 < d)
    (h01 : dist2 v0 v1 = d) (h02 : dist2 v0 v2 = d) (h12 : dist2 v1 v2 = d)
    (u : Fin 2 → ℝ) (hu : dot2 u u = 1)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcomb : u = (α / d) • (v1 - v0) + (β / d) • (v2 - v0)) :
    let R := ball2 v0 d ∩ ball2 v1 d ∩ ball2 v2 d;
    (∀ x ∈ R, dot2 x u ≤ dot2 v0 u + d) ∧
    (v0 + d • u ∈ R) ∧
    (∀ y ∈ R, dot2 y (-u) ≤ dot2 v0 (-u)) ∧
    (v0 ∈ R) := by
  intro R
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hd01 : dot2 (v1 - v0) (v1 - v0) = d ^ 2 := by
    rw [← dist2_sq, dist2_comm, h01]
  have hd02 : dot2 (v2 - v0) (v2 - v0) = d ^ 2 := by
    rw [← dist2_sq, dist2_comm, h02]
  have hd12 : dot2 (v1 - v0) (v2 - v0) = d ^ 2 / 2 := by
    have h := dist2_sq v1 v2
    rw [h12] at h
    have hsub : v1 - v2 = (v1 - v0) - (v2 - v0) := by funext i; simp [Pi.sub_apply]
    rw [hsub] at h
    have hexp : dot2 ((v1 - v0) - (v2 - v0)) ((v1 - v0) - (v2 - v0)) =
        dot2 (v1 - v0) (v1 - v0) - 2 * dot2 (v1 - v0) (v2 - v0) + dot2 (v2 - v0) (v2 - v0) := by
      unfold dot2; simp [Pi.sub_apply]; ring
    linarith
  have hnorm_ab : α ^ 2 + α * β + β ^ 2 = 1 := by
    have h1 := hu
    rw [hcomb] at h1
    have hexp : dot2 ((α / d) • (v1 - v0) + (β / d) • (v2 - v0))
        ((α / d) • (v1 - v0) + (β / d) • (v2 - v0)) =
        (α / d) ^ 2 * dot2 (v1 - v0) (v1 - v0) +
        2 * (α / d) * (β / d) * dot2 (v1 - v0) (v2 - v0) +
        (β / d) ^ 2 * dot2 (v2 - v0) (v2 - v0) := by
      unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
    rw [hexp, hd01, hd02, hd12] at h1
    field_simp [hd_ne] at h1
    nlinarith
  have h2ab : 1 ≤ 2 * α + β := by
    have hsq : 1 ^ 2 ≤ (2 * α + β) ^ 2 := by nlinarith
    nlinarith
  have ha2b : 1 ≤ α + 2 * β := by
    have hsq : 1 ^ 2 ≤ (α + 2 * β) ^ 2 := by nlinarith
    nlinarith
  have hdu1 : dot2 u (v1 - v0) = d * (α + β / 2) := by
    rw [hcomb, dot2_add_left, dot2_smul_left, dot2_smul_left, hd01, dot2_comm (v2 - v0), hd12]
    field_simp [hd_ne]
  have hdu2 : dot2 u (v2 - v0) = d * (α / 2 + β) := by
    rw [hcomb, dot2_add_left, dot2_smul_left, dot2_smul_left, hd02, hd12]
    field_simp [hd_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : dist2 x v0 ≤ d := hx.1.1
    have hcs := dot2_le_norm2_mul_norm2 (x - v0) u
    have hnu : norm2 u = 1 := by unfold norm2; rw [hu, Real.sqrt_one]
    rw [hnu, mul_one, dot2_sub_left] at hcs
    change dot2 x u - dot2 v0 u ≤ dist2 x v0 at hcs
    linarith
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · change dist2 (v0 + d • u) v0 ≤ d
      have hsub : v0 + d • u - v0 = d • u := by funext i; simp [Pi.add_apply, Pi.sub_apply]
      have hsq : dist2 (v0 + d • u) v0 ^ 2 ≤ d ^ 2 := by
        rw [dist2_sq, hsub, dot2_smul_left, dot2_smul_right, hu]; nlinarith
      exact (sq_le_sq₀ (dist2_nonneg _ _) (le_of_lt hd)).mp hsq
    · change dist2 (v0 + d • u) v1 ≤ d
      have hsub : v0 + d • u - v1 = d • u - (v1 - v0) := by
        funext i; simp [Pi.add_apply, Pi.sub_apply]; ring
      have hsq : dist2 (v0 + d • u) v1 ^ 2 ≤ d ^ 2 := by
        rw [dist2_sq, hsub]
        have hexp : dot2 (d • u - (v1 - v0)) (d • u - (v1 - v0)) =
            d ^ 2 * dot2 u u - 2 * d * dot2 u (v1 - v0) + dot2 (v1 - v0) (v1 - v0) := by
          unfold dot2; simp [Pi.sub_apply, Pi.smul_apply]; ring
        rw [hexp, hu, hdu1, hd01]
        nlinarith
      exact (sq_le_sq₀ (dist2_nonneg _ _) (le_of_lt hd)).mp hsq
    · change dist2 (v0 + d • u) v2 ≤ d
      have hsub : v0 + d • u - v2 = d • u - (v2 - v0) := by
        funext i; simp [Pi.add_apply, Pi.sub_apply]; ring
      have hsq : dist2 (v0 + d • u) v2 ^ 2 ≤ d ^ 2 := by
        rw [dist2_sq, hsub]
        have hexp : dot2 (d • u - (v2 - v0)) (d • u - (v2 - v0)) =
            d ^ 2 * dot2 u u - 2 * d * dot2 u (v2 - v0) + dot2 (v2 - v0) (v2 - v0) := by
          unfold dot2; simp [Pi.sub_apply, Pi.smul_apply]; ring
        rw [hexp, hu, hdu2, hd02]
        nlinarith
      exact (sq_le_sq₀ (dist2_nonneg _ _) (le_of_lt hd)).mp hsq
  · intro y hy
    have h1 : 0 ≤ dot2 (y - v0) (v1 - v0) := by
      have hsq : dist2 y v1 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (dist2_nonneg _ _) hy.1.2 2
      rw [dist2_sq] at hsq
      have hsub : y - v1 = (y - v0) - (v1 - v0) := by funext i; simp [Pi.sub_apply]
      rw [hsub] at hsq
      have hexp : dot2 ((y - v0) - (v1 - v0)) ((y - v0) - (v1 - v0)) =
          dot2 (y - v0) (y - v0) - 2 * dot2 (y - v0) (v1 - v0) + dot2 (v1 - v0) (v1 - v0) := by
        unfold dot2; simp [Pi.sub_apply]; ring
      rw [hexp, hd01] at hsq
      linarith [dot2_self_nonneg (y - v0)]
    have h2 : 0 ≤ dot2 (y - v0) (v2 - v0) := by
      have hsq : dist2 y v2 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (dist2_nonneg _ _) hy.2 2
      rw [dist2_sq] at hsq
      have hsub : y - v2 = (y - v0) - (v2 - v0) := by funext i; simp [Pi.sub_apply]
      rw [hsub] at hsq
      have hexp : dot2 ((y - v0) - (v2 - v0)) ((y - v0) - (v2 - v0)) =
          dot2 (y - v0) (y - v0) - 2 * dot2 (y - v0) (v2 - v0) + dot2 (v2 - v0) (v2 - v0) := by
        unfold dot2; simp [Pi.sub_apply]; ring
      rw [hexp, hd02] at hsq
      linarith [dot2_self_nonneg (y - v0)]
    have hdot_nn : 0 ≤ dot2 (y - v0) u := by
      rw [hcomb, dot2_comm, dot2_add_left, dot2_smul_left, dot2_smul_left,
        dot2_comm (v1 - v0), dot2_comm (v2 - v0)]
      exact add_nonneg (mul_nonneg (div_nonneg hα (le_of_lt hd)) h1)
        (mul_nonneg (div_nonneg hβ (le_of_lt hd)) h2)
    rw [dot2_sub_left] at hdot_nn
    rw [dot2_neg_right, dot2_neg_right]
    linarith
  · exact ⟨⟨by change dist2 v0 v0 ≤ d; rw [dist2_self]; exact le_of_lt hd,
      by change dist2 v0 v1 ≤ d; rw [h01]⟩,
      by change dist2 v0 v2 ≤ d; rw [h02]⟩

private lemma support_sum_of_bounds {R : Set (Fin 2 → ℝ)} {v0 : Fin 2 → ℝ} {d θ : ℝ}
    (hR_comp : IsCompact R)
    (h1 : ∀ x ∈ R, dot2 x (unitVec θ) ≤ dot2 v0 (unitVec θ) + d)
    (hp : v0 + d • unitVec θ ∈ R)
    (h2 : ∀ y ∈ R, dot2 y (-(unitVec θ)) ≤ dot2 v0 (-(unitVec θ)))
    (hv0 : v0 ∈ R) :
    supportFun R θ + supportFun R (θ + Real.pi) = d := by
  have hsup1 : supportFun R θ = dot2 v0 (unitVec θ) + d := by
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨v0, hv0, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact h1 x hx
    · have hmem := dot2_le_supportFun hR_comp hp θ
      rw [dot2_add_left, dot2_smul_left, unitVec_dot_self, mul_one] at hmem
      exact hmem
  have hsup2 : supportFun R (θ + Real.pi) = -dot2 v0 (unitVec θ) := by
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨v0, hv0, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      change dot2 y (unitVec (θ + Real.pi)) ≤ -dot2 v0 (unitVec θ)
      rw [unitVec_add_pi, ← dot2_neg_right]
      exact h2 y hy
    · have hmem := dot2_le_supportFun hR_comp hv0 (θ + Real.pi)
      rwa [unitVec_add_pi, dot2_neg_right] at hmem
  linarith

private lemma reuleaux_width_eq (A B D e n : Fin 2 → ℝ) (d : ℝ) (hd : 0 < d)
    (honb : ∀ v : Fin 2 → ℝ, v = dot2 v e • e + dot2 v n • n)
    (hBA : B - A = d • e)
    (hDA : D - A = (d / 2) • e + (Real.sqrt 3 * d / 2) • n)
    (hDB : D - B = (-(d / 2)) • e + (Real.sqrt 3 * d / 2) • n)
    (hAB_d : dist2 A B = d) (hAD : dist2 A D = d) (hBD : dist2 B D = d) :
    ∀ θ : ℝ,
      let R := ball2 A d ∩ ball2 B d ∩ ball2 D d;
      supportFun R θ + supportFun R (θ + Real.pi) = d := by
  intro θ
  dsimp only
  set R := ball2 A d ∩ ball2 B d ∩ ball2 D d
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hR_comp : IsCompact R :=
    ((isCompact_ball2 A d).inter_right (isClosed_ball2 B d)).inter_right (isClosed_ball2 D d)
  set u := unitVec θ
  set c := dot2 u e
  set s := dot2 u n
  have hu_eq : u = c • e + s • n := honb u
  have hu_dot : dot2 u u = 1 := unitVec_dot_self θ
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3_pos
  have hR_permB : R = ball2 B d ∩ ball2 A d ∩ ball2 D d := by
    ext z; simp only [R, Set.mem_inter_iff]; tauto
  have hR_permD : R = ball2 D d ∩ ball2 A d ∩ ball2 B d := by
    ext z; simp only [R, Set.mem_inter_iff]; tauto
  have hneg_width : ∀ (v0 : Fin 2 → ℝ),
      (∀ x ∈ R, dot2 x (-u) ≤ dot2 v0 (-u) + d) →
      (v0 + d • (-u) ∈ R) →
      (∀ y ∈ R, dot2 y (-(-u)) ≤ dot2 v0 (-(-u))) →
      (v0 ∈ R) →
      supportFun R θ + supportFun R (θ + Real.pi) = d := by
    intro v0 h1 hp h2 hv0
    have hsum := support_sum_of_bounds (R := R) (v0 := v0) (d := d) (θ := θ + Real.pi) hR_comp
      (by simpa [unitVec_add_pi, u] using h1)
      (by simpa [unitVec_add_pi, u] using hp)
      (by simpa [unitVec_add_pi, u] using h2)
      hv0
    have h2pi : θ + Real.pi + Real.pi = θ + 2 * Real.pi := by ring
    have hper : supportFun R (θ + Real.pi + Real.pi) = supportFun R θ := by
      unfold supportFun
      have huv : unitVec (θ + Real.pi + Real.pi) = unitVec θ := by
        funext i; fin_cases i <;>
          simp [unitVec, h2pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [huv]
    rw [hper] at hsum
    linarith
  have hAB_vec : A - B = (-d) • e := by
    have : A - B = -(B - A) := by funext i; simp [Pi.sub_apply]
    rw [this, hBA]; funext i; simp [Pi.smul_apply]
  have hAD_vec : A - D = (-(d / 2)) • e + (-(Real.sqrt 3 * d / 2)) • n := by
    have : A - D = -(D - A) := by funext i; simp [Pi.sub_apply]
    rw [this, hDA]; funext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  have hBD_vec : B - D = (d / 2) • e + (-(Real.sqrt 3 * d / 2)) • n := by
    have : B - D = -(D - B) := by funext i; simp [Pi.sub_apply]
    rw [this, hDB]; funext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  have hneg_dot : dot2 (-u) (-u) = 1 := by
    rw [dot2_neg_right, dot2_comm, dot2_neg_right]; simpa using hu_dot
  rcases le_or_gt 0 s with hs_nn | hs_neg
  · rcases le_or_gt s (Real.sqrt 3 * c) with hA | hA'
    · have hcomb : u = ((c - s / Real.sqrt 3) / d) • (B - A) +
          ((2 * s / Real.sqrt 3) / d) • (D - A) := by
        rw [hu_eq, hBA, hDA]
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hd_ne, hsq3_ne]; ring
      have hα : 0 ≤ c - s / Real.sqrt 3 := by
        rw [sub_nonneg, div_le_iff₀ hsq3_pos]; linarith
      have hβ : 0 ≤ 2 * s / Real.sqrt 3 := by positivity
      obtain ⟨h1, hp, h2, hv0⟩ := reuleaux_support_of_cone hd hAB_d hAD hBD
        u hu_dot _ _ hα hβ hcomb
      exact support_sum_of_bounds hR_comp h1 hp h2 hv0
    · rcases le_or_gt s (-(Real.sqrt 3 * c)) with hB | hB'
      · have hcomb : u = ((-c - s / Real.sqrt 3) / d) • (A - B) +
            ((2 * s / Real.sqrt 3) / d) • (D - B) := by
          rw [hu_eq, hAB_vec, hDB]
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hd_ne, hsq3_ne]; ring
        have hα : 0 ≤ -c - s / Real.sqrt 3 := by
          rw [sub_nonneg, div_le_iff₀ hsq3_pos]; linarith
        have hβ : 0 ≤ 2 * s / Real.sqrt 3 := by positivity
        obtain ⟨h1, hp, h2, hv0⟩ := reuleaux_support_of_cone hd
          (by rw [dist2_comm]; exact hAB_d) hBD hAD u hu_dot _ _ hα hβ hcomb
        rw [← hR_permB] at h1 hp h2 hv0
        exact support_sum_of_bounds hR_comp h1 hp h2 hv0
      · have hcomb : -u = ((c + s / Real.sqrt 3) / d) • (A - D) +
            ((-c + s / Real.sqrt 3) / d) • (B - D) := by
          rw [hu_eq, hAD_vec, hBD_vec]
          funext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hd_ne, hsq3_ne]; ring
        have hα : 0 ≤ c + s / Real.sqrt 3 := by
          have h1 : -c ≤ s / Real.sqrt 3 := (le_div_iff₀ hsq3_pos).mpr (by linarith)
          linarith
        have hβ : 0 ≤ -c + s / Real.sqrt 3 := by
          have h1 : c ≤ s / Real.sqrt 3 := (le_div_iff₀ hsq3_pos).mpr (by linarith)
          linarith
        obtain ⟨h1, hp, h2, hv0⟩ := reuleaux_support_of_cone hd
          (by rw [dist2_comm]; exact hAD) (by rw [dist2_comm]; exact hBD) hAB_d
          (-u) hneg_dot _ _ hα hβ hcomb
        rw [← hR_permD] at h1 hp h2 hv0
        exact hneg_width D h1 hp h2 hv0
  · rcases le_or_gt (-s) (-(Real.sqrt 3 * c)) with hA | hA'
    · have hcomb : -u = ((-c + s / Real.sqrt 3) / d) • (B - A) +
          ((-2 * s / Real.sqrt 3) / d) • (D - A) := by
        rw [hu_eq, hBA, hDA]
        funext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hd_ne, hsq3_ne]; ring
      have hα : 0 ≤ -c + s / Real.sqrt 3 := by
        have h1 : (-s) / Real.sqrt 3 ≤ -c := (div_le_iff₀ hsq3_pos).mpr (by linarith)
        rw [neg_div] at h1; linarith
      have hβ : 0 ≤ -2 * s / Real.sqrt 3 :=
        div_nonneg (by linarith) (le_of_lt hsq3_pos)
      obtain ⟨h1, hp, h2, hv0⟩ := reuleaux_support_of_cone hd hAB_d hAD hBD
        (-u) hneg_dot _ _ hα hβ hcomb
      exact hneg_width A h1 hp h2 hv0
    · rcases le_or_gt (-s) (Real.sqrt 3 * c) with hB | hB'
      · have hcomb : -u = ((c + s / Real.sqrt 3) / d) • (A - B) +
            ((-2 * s / Real.sqrt 3) / d) • (D - B) := by
          rw [hu_eq, hAB_vec, hDB]
          funext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hd_ne, hsq3_ne]; ring
        have hα : 0 ≤ c + s / Real.sqrt 3 := by
          have h1 : (-s) / Real.sqrt 3 ≤ c := (div_le_iff₀ hsq3_pos).mpr (by linarith)
          rw [neg_div] at h1; linarith
        have hβ : 0 ≤ -2 * s / Real.sqrt 3 :=
          div_nonneg (by linarith) (le_of_lt hsq3_pos)
        obtain ⟨h1, hp, h2, hv0⟩ := reuleaux_support_of_cone hd
          (by rw [dist2_comm]; exact hAB_d) hBD hAD (-u) hneg_dot _ _ hα hβ hcomb
        rw [← hR_permB] at h1 hp h2 hv0
        exact hneg_width B h1 hp h2 hv0
      · have hcomb : u = ((-c - s / Real.sqrt 3) / d) • (A - D) +
            ((c - s / Real.sqrt 3) / d) • (B - D) := by
          rw [hu_eq, hAD_vec, hBD_vec]
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hd_ne, hsq3_ne]; ring
        have hα : 0 ≤ -c - s / Real.sqrt 3 := by
          have h1 : c ≤ (-s) / Real.sqrt 3 := (le_div_iff₀ hsq3_pos).mpr (by linarith)
          rw [neg_div] at h1; linarith
        have hβ : 0 ≤ c - s / Real.sqrt 3 := by
          have h1 : -c ≤ (-s) / Real.sqrt 3 := (le_div_iff₀ hsq3_pos).mpr (by linarith)
          rw [neg_div] at h1; linarith
        obtain ⟨h1, hp, h2, hv0⟩ := reuleaux_support_of_cone hd
          (by rw [dist2_comm]; exact hAD) (by rw [dist2_comm]; exact hBD) hAB_d
          u hu_dot _ _ hα hβ hcomb
        rw [← hR_permD] at h1 hp h2 hv0
        exact support_sum_of_bounds hR_comp h1 hp h2 hv0

private lemma lens_third_vertex_bound (x y d : ℝ) (hd : 0 < d) (hy : 0 ≤ y)
    (h1 : x ^ 2 + y ^ 2 ≤ d ^ 2) (h2 : (x - d) ^ 2 + y ^ 2 ≤ d ^ 2) :
    x ^ 2 + y ^ 2 - d * x - Real.sqrt 3 * d * y + d ^ 2 ≤ d ^ 2 := by
  set u := x ^ 2 + y ^ 2 - d * x
  have hsq3_nn : 0 ≤ Real.sqrt 3 * d * y := by positivity
  by_cases hu : u ≤ 0
  · linarith
  · push Not at hu
    have hx_nn : 0 ≤ x := by nlinarith
    have hx_le : x ≤ d := by nlinarith
    have hu_le : u ≤ d ^ 2 := by nlinarith
    have hkey : u ^ 2 ≤ (Real.sqrt 3 * d * y) ^ 2 := by
      have h3 : (Real.sqrt 3 * d * y) ^ 2 = 3 * d ^ 2 * y ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [h3]
      have hid : 3 * d ^ 2 * y ^ 2 - u ^ 2 =
          u * (3 * d ^ 2 - u) + 3 * d ^ 2 * (x * (d - x)) := by
        simp only [u]; ring
      have ht1 : 0 ≤ u * (3 * d ^ 2 - u) := mul_nonneg (le_of_lt hu) (by nlinarith)
      have ht2 : 0 ≤ 3 * d ^ 2 * (x * (d - x)) :=
        mul_nonneg (by positivity) (mul_nonneg hx_nn (by linarith))
      linarith
    have hu_le_rhs : u ≤ Real.sqrt 3 * d * y :=
      (sq_le_sq₀ (le_of_lt hu) hsq3_nn).mp hkey
    linarith

private lemma exists_reuleaux_of_max (A B C : Fin 2 → ℝ) (hd : 0 < dist2 A B)
    (hBC : dist2 B C ≤ dist2 A B) (hCA : dist2 C A ≤ dist2 A B) :
    ∃ (K : Set (Fin 2 → ℝ)),
      IsConstantWidthBody K (dist2 A B) ∧
      convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ K ∧
      cauchyPerimeter K = Real.pi * dist2 A B := by
  set d := dist2 A B
  have hd_ne : d ≠ 0 := ne_of_gt hd
  let e : Fin 2 → ℝ := (1 / d) • (B - A)
  have he_dot : dot2 e e = 1 := by
    simp only [e]
    rw [dot2_smul_left, dot2_smul_right, ← dist2_sq, dist2_comm]
    change (1 / d) * ((1 / d) * d ^ 2) = 1
    field_simp [hd_ne]
  have he_sq : e 0 * e 0 + e 1 * e 1 = 1 := he_dot
  let ep : Fin 2 → ℝ := vec2 (-e 1) (e 0)
  let σ : ℝ := if 0 ≤ dot2 (C - A) ep then 1 else -1
  let n : Fin 2 → ℝ := σ • ep
  have hσ_sq : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hn_dot : dot2 n n = 1 := by
    simp only [n]
    rw [dot2_smul_left, dot2_smul_right]
    have hep : dot2 ep ep = 1 := by
      unfold dot2 ep vec2; linarith
    rw [hep]; nlinarith
  have hen : dot2 e n = 0 := by
    simp only [n]
    rw [dot2_smul_right]
    have hep : dot2 e ep = 0 := by unfold dot2 ep vec2; ring
    rw [hep, mul_zero]
  have honb : ∀ v : Fin 2 → ℝ, v = dot2 v e • e + dot2 v n • n := by
    intro v
    have hn0 : n 0 = σ * (-e 1) := rfl
    have hn1 : n 1 = σ * e 0 := rfl
    funext i
    fin_cases i
    · change v 0 = dot2 v e * e 0 + dot2 v n * n 0
      unfold dot2; rw [hn0, hn1]
      linear_combination -v 0 * he_sq - (v 0 * e 1 ^ 2 - v 1 * e 0 * e 1) * hσ_sq
    · change v 1 = dot2 v e * e 1 + dot2 v n * n 1
      unfold dot2; rw [hn0, hn1]
      linear_combination -v 1 * he_sq - (v 1 * e 0 ^ 2 - v 0 * e 0 * e 1) * hσ_sq
  have hCn_nn : 0 ≤ dot2 (C - A) n := by
    simp only [n, dot2_smul_right, σ]
    split_ifs with h
    · linarith
    · linarith
  let D : Fin 2 → ℝ := A + (d / 2) • e + (Real.sqrt 3 * d / 2) • n
  have hBA : B - A = d • e := by
    simp only [e, smul_smul]; rw [mul_one_div_cancel hd_ne, one_smul]
  have hDA : D - A = (d / 2) • e + (Real.sqrt 3 * d / 2) • n := by
    funext i; simp [D, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hDB : D - B = (-(d / 2)) • e + (Real.sqrt 3 * d / 2) • n := by
    have h1 : D - B = (D - A) - (B - A) := by funext i; simp [Pi.sub_apply]
    rw [h1, hDA, hBA]
    funext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have h3d2 : (Real.sqrt 3 * d / 2) ^ 2 = 3 * d ^ 2 / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hAD : dist2 A D = d := by
    have hsq : dist2 A D ^ 2 = d ^ 2 := by
      rw [dist2_comm, dist2_sq, hDA]
      have hexp : dot2 ((d / 2) • e + (Real.sqrt 3 * d / 2) • n)
          ((d / 2) • e + (Real.sqrt 3 * d / 2) • n) =
          (d / 2) ^ 2 * dot2 e e + 2 * (d / 2) * (Real.sqrt 3 * d / 2) * dot2 e n +
          (Real.sqrt 3 * d / 2) ^ 2 * dot2 n n := by
        unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [hexp, he_dot, hen, hn_dot, h3d2]; ring
    exact (sq_eq_sq₀ (dist2_nonneg _ _) (le_of_lt hd)).mp hsq
  have hBD : dist2 B D = d := by
    have hsq : dist2 B D ^ 2 = d ^ 2 := by
      rw [dist2_comm, dist2_sq, hDB]
      have hexp : dot2 ((-(d / 2)) • e + (Real.sqrt 3 * d / 2) • n)
          ((-(d / 2)) • e + (Real.sqrt 3 * d / 2) • n) =
          (-(d / 2)) ^ 2 * dot2 e e + 2 * (-(d / 2)) * (Real.sqrt 3 * d / 2) * dot2 e n +
          (Real.sqrt 3 * d / 2) ^ 2 * dot2 n n := by
        unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [hexp, he_dot, hen, hn_dot, h3d2]; ring
    exact (sq_eq_sq₀ (dist2_nonneg _ _) (le_of_lt hd)).mp hsq
  let R : Set (Fin 2 → ℝ) := ball2 A d ∩ ball2 B d ∩ ball2 D d
  have hR_comp : IsCompact R :=
    ((isCompact_ball2 A d).inter_right (isClosed_ball2 B d)).inter_right (isClosed_ball2 D d)
  have hR_conv : Convex ℝ R :=
    ((convex_ball2 A d).inter (convex_ball2 B d)).inter (convex_ball2 D d)
  have hA_mem : A ∈ R :=
    ⟨⟨by change dist2 A A ≤ d; rw [dist2_self]; exact le_of_lt hd,
      by change dist2 A B ≤ d; exact le_refl d⟩,
      by change dist2 A D ≤ d; rw [hAD]⟩
  have hB_mem : B ∈ R :=
    ⟨⟨by change dist2 B A ≤ d; rw [dist2_comm],
      by change dist2 B B ≤ d; rw [dist2_self]; exact le_of_lt hd⟩,
      by change dist2 B D ≤ d; rw [hBD]⟩
  have hC_mem : C ∈ R := by
    refine ⟨⟨hCA, by change dist2 C B ≤ d; rw [dist2_comm]; exact hBC⟩, ?_⟩
    change dist2 C D ≤ d
    set x := dot2 (C - A) e
    set y := dot2 (C - A) n
    have hCA_eq : C - A = x • e + y • n := honb (C - A)
    have hxy_le1 : x ^ 2 + y ^ 2 ≤ d ^ 2 := by
      have h1 : dist2 C A ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (dist2_nonneg _ _) hCA 2
      rw [dist2_sq, hCA_eq] at h1
      have hexp : dot2 (x • e + y • n) (x • e + y • n) =
          x ^ 2 * dot2 e e + 2 * x * y * dot2 e n + y ^ 2 * dot2 n n := by
        unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [hexp, he_dot, hen, hn_dot] at h1
      linarith
    have hxy_le2 : (x - d) ^ 2 + y ^ 2 ≤ d ^ 2 := by
      have h1 : dist2 C B ^ 2 ≤ d ^ 2 := by
        rw [dist2_comm]; exact pow_le_pow_left₀ (dist2_nonneg _ _) hBC 2
      have hCB : C - B = (x - d) • e + y • n := by
        have hsub : C - B = (C - A) - (B - A) := by funext i; simp [Pi.sub_apply]
        rw [hsub, hCA_eq, hBA]
        funext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      rw [dist2_sq, hCB] at h1
      have hexp : dot2 ((x - d) • e + y • n) ((x - d) • e + y • n) =
          (x - d) ^ 2 * dot2 e e + 2 * (x - d) * y * dot2 e n + y ^ 2 * dot2 n n := by
        unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [hexp, he_dot, hen, hn_dot] at h1
      linarith
    have hCD_sq : dist2 C D ^ 2 = x ^ 2 + y ^ 2 - d * x - Real.sqrt 3 * d * y + d ^ 2 := by
      have hCD : C - D = (x - d / 2) • e + (y - Real.sqrt 3 * d / 2) • n := by
        have hsub : C - D = (C - A) - (D - A) := by funext i; simp [Pi.sub_apply]
        rw [hsub, hCA_eq, hDA]
        funext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      rw [dist2_sq, hCD]
      have hexp : dot2 ((x - d / 2) • e + (y - Real.sqrt 3 * d / 2) • n)
          ((x - d / 2) • e + (y - Real.sqrt 3 * d / 2) • n) =
          (x - d / 2) ^ 2 * dot2 e e +
          2 * (x - d / 2) * (y - Real.sqrt 3 * d / 2) * dot2 e n +
          (y - Real.sqrt 3 * d / 2) ^ 2 * dot2 n n := by
        unfold dot2; simp [Pi.add_apply, Pi.smul_apply]; ring
      rw [hexp, he_dot, hen, hn_dot]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      linear_combination (d ^ 2 / 4) * h3
    have hgoal_sq : dist2 C D ^ 2 ≤ d ^ 2 := by
      rw [hCD_sq]
      exact lens_third_vertex_bound x y d hd hCn_nn hxy_le1 hxy_le2
    exact (sq_le_sq₀ (dist2_nonneg _ _) (le_of_lt hd)).mp hgoal_sq
  have hR_width : ∀ θ : ℝ, supportFun R θ + supportFun R (θ + Real.pi) = d :=
    reuleaux_width_eq A B D e n d hd honb hBA hDA hDB rfl hAD hBD
  have hcw : IsConstantWidthBody R d := ⟨⟨A, hA_mem⟩, hR_comp, hR_conv, hR_width⟩
  have hsub : convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ R := by
    refine convexHull_min ?_ hR_conv
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact hA_mem
    · rw [hz]; exact hB_mem
    · rw [hz]; exact hC_mem
  exact ⟨R, hcw, hsub, cauchyPerimeter_eq_pi_mul hcw⟩

private lemma isConstantWidthBody_closedDisk (O : Fin 2 → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    IsConstantWidthBody (closedDisk O w) w := by
  have hcomp : IsCompact (closedDisk O w) := isCompact_ball2 O (w / 2)
  have hconv : Convex ℝ (closedDisk O w) := convex_ball2 O (w / 2)
  have hO : O ∈ closedDisk O w := by
    change dist2 O O ≤ w / 2; rw [dist2_self]; linarith
  refine ⟨⟨O, hO⟩, hcomp, hconv, fun θ => ?_⟩
  have hsup : ∀ φ : ℝ, supportFun (closedDisk O w) φ = dot2 O (unitVec φ) + w / 2 := by
    intro φ
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨O, hO, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hcs := dot2_le_norm2_mul_norm2 (x - O) (unitVec φ)
      rw [unitVec_norm, mul_one, dot2_sub_left] at hcs
      change dot2 x (unitVec φ) - dot2 O (unitVec φ) ≤ dist2 x O at hcs
      have hx' : dist2 x O ≤ w / 2 := hx
      linarith
    · have hp : O + (w / 2) • unitVec φ ∈ closedDisk O w := by
        change dist2 (O + (w / 2) • unitVec φ) O ≤ w / 2
        have hsub : O + (w / 2) • unitVec φ - O = (w / 2) • unitVec φ := by
          funext i; simp [Pi.add_apply, Pi.sub_apply]
        have hsq : dist2 (O + (w / 2) • unitVec φ) O ^ 2 ≤ (w / 2) ^ 2 := by
          rw [dist2_sq, hsub, dot2_smul_left, dot2_smul_right, unitVec_dot_self]; ring_nf; rfl
        exact (sq_le_sq₀ (dist2_nonneg _ _) (by linarith)).mp hsq
      have hle := dot2_le_supportFun hcomp hp φ
      rw [dot2_add_left, dot2_smul_left, unitVec_dot_self, mul_one] at hle
      exact hle
  rw [hsup θ, hsup (θ + Real.pi), unitVec_add_pi, dot2_neg_right]
  ring

private lemma parallelogram_law (P A B : Fin 2 → ℝ) :
    4 * dist2 P ((1 / 2 : ℝ) • (A + B)) ^ 2 + dist2 A B ^ 2 =
      2 * dist2 P A ^ 2 + 2 * dist2 P B ^ 2 := by
  rw [dist2_sq, dist2_sq, dist2_sq, dist2_sq]
  unfold dot2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring

private lemma disk_of_obtuse_at_C (A B C : Fin 2 → ℝ)
    (h : dist2 C A ^ 2 + dist2 C B ^ 2 ≤ dist2 A B ^ 2) :
    ∃ O : Fin 2 → ℝ,
      IsConstantWidthBody (closedDisk O (longestSide A B C)) (longestSide A B C) ∧
      convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ closedDisk O (longestSide A B C) := by
  have hCA : dist2 C A ≤ dist2 A B :=
    (sq_le_sq₀ (dist2_nonneg _ _) (dist2_nonneg _ _)).mp (by nlinarith [sq_nonneg (dist2 C B)])
  have hBC : dist2 B C ≤ dist2 A B := by
    rw [dist2_comm]
    exact (sq_le_sq₀ (dist2_nonneg _ _) (dist2_nonneg _ _)).mp (by nlinarith [sq_nonneg (dist2 C A)])
  have hd : longestSide A B C = dist2 A B := by
    unfold longestSide
    rw [max_eq_left (max_le hBC hCA)]
  rw [hd]
  let O : Fin 2 → ℝ := (1 / 2 : ℝ) • (A + B)
  refine ⟨O, isConstantWidthBody_closedDisk O (dist2 A B) (dist2_nonneg A B), ?_⟩
  refine convexHull_min ?_ (convex_ball2 O (dist2 A B / 2))
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz | hz
  · rw [hz]; change dist2 A O ≤ dist2 A B / 2
    have hsq : dist2 A O ^ 2 ≤ (dist2 A B / 2) ^ 2 := by
      have hp := parallelogram_law A A B
      rw [dist2_self] at hp
      nlinarith
    exact (sq_le_sq₀ (dist2_nonneg _ _) (by linarith [dist2_nonneg A B])).mp hsq
  · rw [hz]; change dist2 B O ≤ dist2 A B / 2
    have hsq : dist2 B O ^ 2 ≤ (dist2 A B / 2) ^ 2 := by
      have hp := parallelogram_law B A B
      rw [dist2_self, dist2_comm B A] at hp
      nlinarith
    exact (sq_le_sq₀ (dist2_nonneg _ _) (by linarith [dist2_nonneg A B])).mp hsq
  · rw [hz]; change dist2 C O ≤ dist2 A B / 2
    have hsq : dist2 C O ^ 2 ≤ (dist2 A B / 2) ^ 2 := by
      have hp := parallelogram_law C A B
      nlinarith
    exact (sq_le_sq₀ (dist2_nonneg _ _) (by linarith [dist2_nonneg A B])).mp hsq

private lemma obtuse_of_disk_max (A B C O : Fin 2 → ℝ)
    (hA : dist2 A O ≤ dist2 A B / 2)
    (hB : dist2 B O ≤ dist2 A B / 2)
    (hC : dist2 C O ≤ dist2 A B / 2) :
    dist2 C A ^ 2 + dist2 C B ^ 2 ≤ dist2 A B ^ 2 := by
  have hA2 : dist2 O A ^ 2 ≤ (dist2 A B / 2) ^ 2 := by
    rw [dist2_comm]; exact pow_le_pow_left₀ (dist2_nonneg _ _) hA 2
  have hB2 : dist2 O B ^ 2 ≤ (dist2 A B / 2) ^ 2 := by
    rw [dist2_comm]; exact pow_le_pow_left₀ (dist2_nonneg _ _) hB 2
  have hpO := parallelogram_law O A B
  have hOmid_sq : dist2 O ((1 / 2 : ℝ) • (A + B)) ^ 2 = 0 := by
    have hnn := sq_nonneg (dist2 O ((1 / 2 : ℝ) • (A + B)))
    linarith
  have hOeq : O = (1 / 2 : ℝ) • (A + B) := eq_of_dist2_sq_eq_zero hOmid_sq
  rw [hOeq] at hC
  have hC2 : dist2 C ((1 / 2 : ℝ) • (A + B)) ^ 2 ≤ (dist2 A B / 2) ^ 2 :=
    pow_le_pow_left₀ (dist2_nonneg _ _) hC 2
  have hpC := parallelogram_law C A B
  linarith

private lemma main_proof :
    ∀ (A B C : Fin 2 → ℝ),
      let d := longestSide A B C;
      (∀ (K : Set (Fin 2 → ℝ)) (w : ℝ),
        IsConstantWidthBody K w →
        convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ K →
        d ≤ w ∧ Real.pi * d ≤ cauchyPerimeter K) ∧
      (∃ (K : Set (Fin 2 → ℝ)),
        IsConstantWidthBody K d ∧
        convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ K ∧
        cauchyPerimeter K = Real.pi * d) ∧
      ((∃ (O : Fin 2 → ℝ),
        IsConstantWidthBody (closedDisk O d) d ∧
        convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ closedDisk O d) ↔
        IsRightOrObtuse A B C) := by
  intro A B C
  dsimp only
  set d := longestSide A B C
  have hd_nn : 0 ≤ d := le_trans (dist2_nonneg A B) (le_max_left _ _)
  have hmemA : A ∈ convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hmemB : B ∈ convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hmemC : C ∈ convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro K w hK hsub
    have hw : d ≤ w := by
      unfold d longestSide
      refine max_le (dist2_le_width hK (hsub hmemA) (hsub hmemB))
        (max_le (dist2_le_width hK (hsub hmemB) (hsub hmemC))
                (dist2_le_width hK (hsub hmemC) (hsub hmemA)))
    refine ⟨hw, ?_⟩
    rw [cauchyPerimeter_eq_pi_mul hK]
    exact mul_le_mul_of_nonneg_left hw (le_of_lt Real.pi_pos)
  · by_cases hd0 : d = 0
    · have hAB : A = B := by
        have hle : dist2 A B ≤ 0 := by rw [← hd0]; exact le_max_left _ _
        exact eq_of_dist2_sq_eq_zero (by nlinarith [dist2_nonneg A B])
      have hCA : C = A := by
        have hle : dist2 C A ≤ 0 := by
          rw [← hd0]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact eq_of_dist2_sq_eq_zero (by nlinarith [dist2_nonneg C A])
      rw [hd0]
      have hcw0 := isConstantWidthBody_closedDisk A 0 (le_refl 0)
      refine ⟨closedDisk A 0, hcw0, ?_, cauchyPerimeter_eq_pi_mul hcw0⟩
      refine convexHull_min ?_ hcw0.2.2.1
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; change dist2 A A ≤ 0 / 2; rw [dist2_self]; norm_num
      · rw [hz]; change dist2 B A ≤ 0 / 2; rw [← hAB, dist2_self]; norm_num
      · rw [hz]; change dist2 C A ≤ 0 / 2; rw [hCA, dist2_self]; norm_num
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
      rcases le_total (max (dist2 B C) (dist2 C A)) (dist2 A B) with h1 | h1
      · have hd_eq : d = dist2 A B := max_eq_left h1
        rw [hd_eq] at hd_pos ⊢
        exact exists_reuleaux_of_max A B C hd_pos (le_trans (le_max_left _ _) h1)
          (le_trans (le_max_right _ _) h1)
      · rcases le_total (dist2 C A) (dist2 B C) with h2 | h2
        · have hd_eq : d = dist2 B C := by
            unfold d longestSide; rw [max_eq_right h1, max_eq_left h2]
          have hAB_le : dist2 A B ≤ dist2 B C := by rw [← hd_eq]; exact le_max_left _ _
          have hset : ({B, C, A} : Set (Fin 2 → ℝ)) = {A, B, C} := by ext z; simp; tauto
          rw [hd_eq] at hd_pos ⊢
          rw [← hset]
          exact exists_reuleaux_of_max B C A hd_pos h2 hAB_le
        · have hd_eq : d = dist2 C A := by
            unfold d longestSide; rw [max_eq_right h1, max_eq_right h2]
          have hAB_le : dist2 A B ≤ dist2 C A := by rw [← hd_eq]; exact le_max_left _ _
          have hset : ({C, A, B} : Set (Fin 2 → ℝ)) = {A, B, C} := by ext z; simp; tauto
          rw [hd_eq] at hd_pos ⊢
          rw [← hset]
          exact exists_reuleaux_of_max C A B hd_pos hAB_le h2
  · constructor
    · rintro ⟨O, _, hsub⟩
      have hA : dist2 A O ≤ d / 2 := hsub hmemA
      have hB : dist2 B O ≤ d / 2 := hsub hmemB
      have hC : dist2 C O ≤ d / 2 := hsub hmemC
      rcases le_total (max (dist2 B C) (dist2 C A)) (dist2 A B) with h1 | h1
      · have hd_eq : d = dist2 A B := max_eq_left h1
        rw [hd_eq] at hA hB hC
        exact Or.inr (Or.inr (obtuse_of_disk_max A B C O hA hB hC))
      · rcases le_total (dist2 C A) (dist2 B C) with h2 | h2
        · have hd_eq : d = dist2 B C := by
            unfold d longestSide; rw [max_eq_right h1, max_eq_left h2]
          rw [hd_eq] at hA hB hC
          exact Or.inl (obtuse_of_disk_max B C A O hB hC hA)
        · have hd_eq : d = dist2 C A := by
            unfold d longestSide; rw [max_eq_right h1, max_eq_right h2]
          rw [hd_eq] at hA hB hC
          have hobt := obtuse_of_disk_max C A B O hC hA hB
          rw [dist2_comm C A] at hobt
          exact Or.inr (Or.inl (by linarith))
    · intro hro
      rcases hro with hA | hB | hC
      · have hset : ({B, C, A} : Set (Fin 2 → ℝ)) = {A, B, C} := by ext z; simp; tauto
        have hlong : longestSide B C A = d := by
          unfold d longestSide; ac_rfl
        rw [← hset, ← hlong]
        exact disk_of_obtuse_at_C B C A hA
      · have hset : ({A, C, B} : Set (Fin 2 → ℝ)) = {A, B, C} := by ext z; simp; tauto
        have hlong : longestSide A C B = d := by
          unfold d longestSide
          rw [dist2_comm A C, dist2_comm C B, dist2_comm B A]; ac_rfl
        rw [← hset, ← hlong]
        exact disk_of_obtuse_at_C A C B (by linarith)
      · exact disk_of_obtuse_at_C A B C hC

end OMA.S_mo_403485.Proof

theorem OMA.solution : type_of% @OMA.S_mo_403485.main :=
  OMA.S_mo_403485.Proof.main_proof
