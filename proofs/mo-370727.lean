import OMAStatements.S_mo_370727
import Mathlib

-- Credit: @pankajarm
-- Disproof: for h = 1 + eps cos(k theta) the average arch area is exactly
-- 3 pi + pi eps^2 (5 - k^2) / 2 (Steiner roulette area formula), so k = 2 beats the circle
-- and k = 3 loses to it; the circle is a saddle.

namespace OMA.X370727

open Real MeasureTheory Set OMA.S_mo_370727

noncomputable def hW (ε : ℝ) (k : ℕ) : ℝ → ℝ := fun θ => 1 + ε * cos (k * θ)
noncomputable def hW1 (ε : ℝ) (k : ℕ) : ℝ → ℝ := fun θ => -(ε * k) * sin (k * θ)
noncomputable def hW2 (ε : ℝ) (k : ℕ) : ℝ → ℝ := fun θ => -(ε * k ^ 2) * cos (k * θ)

lemma hd_cos (k θ : ℝ) : HasDerivAt (fun θ => cos (k * θ)) (-(k * sin (k * θ))) θ := by
  exact ((hasDerivAt_id' θ).const_mul k).cos.congr_deriv (by ring)

lemma hd_sin (k θ : ℝ) : HasDerivAt (fun θ => sin (k * θ)) (k * cos (k * θ)) θ := by
  exact ((hasDerivAt_id' θ).const_mul k).sin.congr_deriv (by ring)

lemma hd_hW (ε : ℝ) (k : ℕ) (θ : ℝ) : HasDerivAt (hW ε k) (hW1 ε k θ) θ := by
  exact (((hd_cos k θ).const_mul ε).const_add 1).congr_deriv (by simp only [hW1]; ring)

lemma hd_hW1 (ε : ℝ) (k : ℕ) (θ : ℝ) : HasDerivAt (hW1 ε k) (hW2 ε k θ) θ := by
  exact ((hd_sin k θ).const_mul (-(ε * k))).congr_deriv (by simp only [hW2]; ring)

lemma deriv_hW (ε : ℝ) (k : ℕ) : deriv (hW ε k) = hW1 ε k :=
  funext fun θ => (hd_hW ε k θ).deriv

lemma deriv_hW1 (ε : ℝ) (k : ℕ) : deriv (hW1 ε k) = hW2 ε k :=
  funext fun θ => (hd_hW1 ε k θ).deriv

lemma cont_hW (ε : ℝ) (k : ℕ) : Continuous (hW ε k) := by
  unfold hW; fun_prop

lemma cont_hW1 (ε : ℝ) (k : ℕ) : Continuous (hW1 ε k) := by
  unfold hW1; fun_prop

lemma cont_hW2 (ε : ℝ) (k : ℕ) : Continuous (hW2 ε k) := by
  unfold hW2; fun_prop

lemma rimX_eq (ε : ℝ) (k : ℕ) :
    rimX (hW ε k) = fun θ => hW ε k θ * cos θ - hW1 ε k θ * sin θ := by
  funext θ; simp only [rimX, deriv_hW]

lemma rimY_eq (ε : ℝ) (k : ℕ) :
    rimY (hW ε k) = fun θ => hW ε k θ * sin θ + hW1 ε k θ * cos θ := by
  funext θ; simp only [rimY, deriv_hW]

lemma hd_rimX (ε : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (rimX (hW ε k)) (-(hW ε k θ + hW2 ε k θ) * sin θ) θ := by
  rw [rimX_eq]
  have := ((hd_hW ε k θ).mul (Real.hasDerivAt_cos θ)).sub ((hd_hW1 ε k θ).mul (Real.hasDerivAt_sin θ))
  exact this.congr_deriv (by ring)

lemma hd_rimY (ε : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (rimY (hW ε k)) ((hW ε k θ + hW2 ε k θ) * cos θ) θ := by
  rw [rimY_eq]
  have := ((hd_hW ε k θ).mul (Real.hasDerivAt_sin θ)).add ((hd_hW1 ε k θ).mul (Real.hasDerivAt_cos θ))
  exact this.congr_deriv (by ring)

lemma rho_pos (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) (θ : ℝ) :
    0 < hW ε k θ + hW2 ε k θ := by
  simp only [hW, hW2]
  have hc := abs_le.mp (abs_cos_le_one (k * θ))
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1 ∨ (k : ℝ) ^ 2 - 1 < 0 := le_or_gt _ _
  have he : |ε * cos (k * θ)| ≤ |ε| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have h2 : |((k : ℝ) ^ 2 - 1) * (ε * cos (k * θ))| < 1 := by
    rw [abs_mul]
    rcases eq_or_ne ((k : ℝ) ^ 2 - 1) 0 with h0 | h0
    · rw [h0]; simp
    · calc |(k : ℝ) ^ 2 - 1| * |ε * cos (k * θ)| ≤ |(k : ℝ) ^ 2 - 1| * |ε| :=
            mul_le_mul_of_nonneg_left he (abs_nonneg _)
        _ = ((k : ℝ) ^ 2 - 1) * |ε| := by
            rw [abs_of_nonneg]
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            nlinarith
        _ < 1 := hε
  have := (abs_lt.mp h2).2
  nlinarith

lemma speed_eq (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) :
    speed (hW ε k) = fun θ => hW ε k θ + hW2 ε k θ := by
  funext θ
  simp only [speed, (hd_rimX ε k θ).deriv, (hd_rimY ε k θ).deriv]
  have e : (-(hW ε k θ + hW2 ε k θ) * sin θ) ^ 2 + ((hW ε k θ + hW2 ε k θ) * cos θ) ^ 2
      = (hW ε k θ + hW2 ε k θ) ^ 2 := by
    have := sin_sq_add_cos_sq θ
    linear_combination (hW ε k θ + hW2 ε k θ) ^ 2 * this
  rw [e, Real.sqrt_sq (rho_pos ε k hk1 hε θ).le]

lemma tanX_eq (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) :
    tanX (hW ε k) = fun θ => -sin θ := by
  funext θ
  simp only [tanX, (hd_rimX ε k θ).deriv, speed_eq ε k hk1 hε]
  have := (rho_pos ε k hk1 hε θ).ne'
  field_simp

lemma tanY_eq (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) :
    tanY (hW ε k) = fun θ => cos θ := by
  funext θ
  simp only [tanY, (hd_rimY ε k θ).deriv, speed_eq ε k hk1 hε]
  have := (rho_pos ε k hk1 hε θ).ne'
  field_simp

lemma hd_arc (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) (θ : ℝ) :
    HasDerivAt (arcLength (hW ε k)) (hW ε k θ + hW2 ε k θ) θ := by
  have hc : Continuous (fun t => hW ε k t + hW2 ε k t) := (cont_hW ε k).add (cont_hW2 ε k)
  have := (hc.integral_hasStrictDerivAt 0 θ).hasDerivAt
  unfold arcLength
  rw [speed_eq ε k hk1 hε]
  exact this

lemma rouletteY_eq (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) (ψ θ : ℝ) :
    rouletteY (hW ε k) ψ θ = hW ε k θ - rimX (hW ε k) ψ * cos θ - rimY (hW ε k) ψ * sin θ := by
  simp only [rouletteY, tanX_eq ε k hk1 hε, tanY_eq ε k hk1 hε]
  rw [rimX_eq, rimY_eq]
  have := sin_sq_add_cos_sq θ
  linear_combination (hW ε k θ) * this

lemma hd_roulX (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) (ψ θ : ℝ) :
    HasDerivAt (rouletteX (hW ε k) ψ) (rouletteY (hW ε k) ψ θ) θ := by
  have e : rouletteX (hW ε k) ψ = fun θ => arcLength (hW ε k) θ +
      (rimX (hW ε k) ψ - rimX (hW ε k) θ) * (-sin θ) + (rimY (hW ε k) ψ - rimY (hW ε k) θ) * cos θ := by
    funext θ; simp only [rouletteX, tanX_eq ε k hk1 hε, tanY_eq ε k hk1 hε]
  rw [e]
  have h1 := hd_arc ε k hk1 hε θ
  have h2 := ((hd_rimX ε k θ).const_sub (rimX (hW ε k) ψ)).mul (Real.hasDerivAt_sin θ).neg
  have h3 := ((hd_rimY ε k θ).const_sub (rimY (hW ε k) ψ)).mul (Real.hasDerivAt_cos θ)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [rouletteY, tanX_eq ε k hk1 hε, tanY_eq ε k hk1 hε, Pi.neg_apply]
  have := sin_sq_add_cos_sq θ
  linear_combination (-(hW ε k θ + hW2 ε k θ)) * this

end OMA.X370727

namespace OMA.X370727

open Real MeasureTheory Set Filter

lemma area_lemma (X Y : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hX : ∀ θ, HasDerivAt X (Y θ) θ) (hY : Continuous Y)
    (hY0 : ∀ θ ∈ Icc a b, 0 ≤ Y θ) (hYp : ∀ θ ∈ Ioo a b, 0 < Y θ) :
    (volume {p : ℝ × ℝ | ∃ θ ∈ Icc a b, p.1 = X θ ∧ 0 ≤ p.2 ∧ p.2 ≤ Y θ}).toReal
      = ∫ θ in a..b, Y θ ^ 2 := by
  set S := {p : ℝ × ℝ | ∃ θ ∈ Icc a b, p.1 = X θ ∧ 0 ≤ p.2 ∧ p.2 ≤ Y θ} with hSdef
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun θ => (hX θ).continuousAt
  have hS : S = (fun q : ℝ × ℝ => (X q.1, q.2 * Y q.1)) '' (Icc a b ×ˢ Icc 0 1) := by
    ext ⟨x, y⟩
    simp only [S, mem_setOf_eq, mem_image, mem_prod, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨θ, hθ, rfl, h0, h1⟩
      rcases eq_or_lt_of_le (hY0 θ hθ) with h | h
      · refine ⟨θ, 0, ⟨hθ, by simp⟩, rfl, ?_⟩
        have : y = 0 := by rw [← h] at h1; linarith
        simp [this]
      · refine ⟨θ, y / Y θ, ⟨hθ, div_nonneg h0 h.le, (div_le_one h).2 h1⟩, rfl, ?_⟩
        field_simp
    · rintro ⟨θ, t, ⟨hθ, ht0, ht1⟩, rfl, rfl⟩
      exact ⟨θ, hθ, rfl, mul_nonneg ht0 (hY0 θ hθ), mul_le_of_le_one_left (hY0 θ hθ) ht1⟩
  have hSc : IsCompact S := by
    rw [hS]; exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hmono : StrictMonoOn X (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hXc.continuousOn
    intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hX θ).deriv]; exact hYp θ hθ
  have hslice : ∀ θ ∈ Icc a b, Prod.mk (X θ) ⁻¹' S = Icc 0 (Y θ) := by
    intro θ hθ; ext y
    simp only [S, mem_preimage, mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨θ', hθ', he, h0, h1⟩
      have : θ' = θ := hmono.injOn hθ' hθ he.symm
      subst this; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨θ, hθ, rfl, h0, h1⟩
  have hslice0 : ∀ x, x ∉ X '' Icc a b → Prod.mk x ⁻¹' S = ∅ := by
    intro x hx; ext y
    simp only [S, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨θ, hθ, he, -⟩; exact hx ⟨θ, hθ, he.symm⟩
  have hIm : MeasurableSet (X '' Icc a b) := (isCompact_Icc.image hXc).isClosed.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  have hsupp : (fun x => volume (Prod.mk x ⁻¹' S)) =
      (X '' Icc a b).indicator (fun x => volume (Prod.mk x ⁻¹' S)) := by
    funext x; by_cases hx : x ∈ X '' Icc a b
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hslice0 x hx, measure_empty]
  rw [hsupp, lintegral_indicator hIm,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun θ _ => (hX θ).hasDerivWithinAt) hmono.injOn]
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun θ => ENNReal.ofReal (Y θ ^ 2)) ?_]
  · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ => sq_nonneg _)
        (hY.pow 2).aestronglyMeasurable]
  · intro θ hθ
    show ENNReal.ofReal |Y θ| * volume (Prod.mk (X θ) ⁻¹' S) = ENNReal.ofReal (Y θ ^ 2)
    rw [hslice θ hθ, Real.volume_Icc, abs_of_nonneg (hY0 θ hθ), sub_zero,
      ← ENNReal.ofReal_mul (hY0 θ hθ), sq]

end OMA.X370727

namespace OMA.X370727

open Real MeasureTheory Set Filter

lemma hd_G1 (ε : ℝ) (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) :
    HasDerivAt (fun θ => θ + 2 * ε * sin (k * θ) / k +
      ε ^ 2 * (θ / 2 + sin (k * θ) * cos (k * θ) / (2 * k))) (hW ε k θ ^ 2) θ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have := ((hasDerivAt_id' θ).add (((hd_sin k θ).const_mul (2 * ε)).div_const (k : ℝ))).add
    ((((hasDerivAt_id' θ).div_const 2).add
      (((hd_sin k θ).mul (hd_cos k θ)).div_const (2 * (k : ℝ)))).const_mul (ε ^ 2))
  refine this.congr_deriv ?_
  simp only [hW]
  field_simp
  linear_combination (-ε ^ 2) * sin_sq_add_cos_sq ((k : ℝ) * θ)

lemma hd_G2 (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) :
    HasDerivAt (fun θ => sin θ + ε * (k * sin (k * θ) * cos θ - cos (k * θ) * sin θ) / ((k : ℝ) ^ 2 - 1))
      (hW ε k θ * cos θ) θ := by
  have hk0 : (k : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have := (Real.hasDerivAt_sin θ).add
    (((((hd_sin k θ).const_mul (k : ℝ)).mul (Real.hasDerivAt_cos θ)).sub
      ((hd_cos k θ).mul (Real.hasDerivAt_sin θ))).const_mul ε |>.div_const ((k : ℝ) ^ 2 - 1))
  refine this.congr_deriv ?_
  simp only [hW]
  field_simp
  ring

lemma hd_G3 (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) :
    HasDerivAt (fun θ => -cos θ + ε * (k * sin (k * θ) * sin θ + cos (k * θ) * cos θ) / ((k : ℝ) ^ 2 - 1))
      (hW ε k θ * sin θ) θ := by
  have hk0 : (k : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have := (Real.hasDerivAt_cos θ).neg.add
    (((((hd_sin k θ).const_mul (k : ℝ)).mul (Real.hasDerivAt_sin θ)).add
      ((hd_cos k θ).mul (Real.hasDerivAt_cos θ))).const_mul ε |>.div_const ((k : ℝ) ^ 2 - 1))
  refine this.congr_deriv ?_
  simp only [hW]
  field_simp
  ring

lemma hd_G4 (θ : ℝ) : HasDerivAt (fun θ => θ / 2 + sin θ * cos θ / 2) (cos θ ^ 2) θ := by
  refine (((hasDerivAt_id' θ).div_const 2).add
    (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2)).congr_deriv ?_
  linear_combination (-1 / 2 : ℝ) * sin_sq_add_cos_sq θ

lemma hd_G5 (θ : ℝ) : HasDerivAt (fun θ => θ / 2 - sin θ * cos θ / 2) (sin θ ^ 2) θ := by
  refine (((hasDerivAt_id' θ).div_const 2).sub
    (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2)).congr_deriv ?_
  linear_combination (-1 / 2 : ℝ) * sin_sq_add_cos_sq θ

lemma hd_G6 (θ : ℝ) : HasDerivAt (fun θ => sin θ ^ 2 / 2) (cos θ * sin θ) θ := by
  refine (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv ?_
  ring

lemma sin_shift (k : ℕ) (θ : ℝ) : sin ((k : ℝ) * (θ + 2 * π)) = sin (k * θ) := by
  rw [mul_add, ← Real.sin_add_nat_mul_two_pi (k * θ) k]

lemma cos_shift (k : ℕ) (θ : ℝ) : cos ((k : ℝ) * (θ + 2 * π)) = cos (k * θ) := by
  rw [mul_add, ← Real.cos_add_nat_mul_two_pi (k * θ) k]

lemma inner_int (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) (A B ψ : ℝ) :
    ∫ θ in ψ..ψ + 2 * π, (hW ε k θ - A * cos θ - B * sin θ) ^ 2
      = 2 * π + π * ε ^ 2 + π * (A ^ 2 + B ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have hd : ∀ θ, HasDerivAt (fun θ =>
      (θ + 2 * ε * sin (k * θ) / k + ε ^ 2 * (θ / 2 + sin (k * θ) * cos (k * θ) / (2 * k)))
      - 2 * A * (sin θ + ε * (k * sin (k * θ) * cos θ - cos (k * θ) * sin θ) / ((k : ℝ) ^ 2 - 1))
      - 2 * B * (-cos θ + ε * (k * sin (k * θ) * sin θ + cos (k * θ) * cos θ) / ((k : ℝ) ^ 2 - 1))
      + A ^ 2 * (θ / 2 + sin θ * cos θ / 2) + B ^ 2 * (θ / 2 - sin θ * cos θ / 2)
      + 2 * A * B * (sin θ ^ 2 / 2))
      ((hW ε k θ - A * cos θ - B * sin θ) ^ 2) θ := by
    intro θ
    refine (((((hd_G1 ε k hk1 θ).sub ((hd_G2 ε k hk θ).const_mul (2 * A))).sub
      ((hd_G3 ε k hk θ).const_mul (2 * B))).add ((hd_G4 θ).const_mul (A ^ 2))).add
      ((hd_G5 θ).const_mul (B ^ 2))).add ((hd_G6 θ).const_mul (2 * A * B)) |>.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)]
  · simp only [sin_shift, cos_shift, Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring
  · apply Continuous.intervalIntegrable
    have := cont_hW ε k
    fun_prop

end OMA.X370727

namespace OMA.X370727

open Real MeasureTheory Set Filter

lemma hd_K1 (k : ℕ) (hk : 1 ≤ k) (ψ : ℝ) :
    HasDerivAt (fun ψ => sin (k * ψ) / k) (cos (k * ψ)) ψ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ((hd_sin k ψ).div_const (k : ℝ)).congr_deriv ?_
  field_simp

lemma hd_K2 (k : ℕ) (hk : 1 ≤ k) (ψ : ℝ) :
    HasDerivAt (fun ψ => ψ / 2 + sin (k * ψ) * cos (k * ψ) / (2 * k)) (cos (k * ψ) ^ 2) ψ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (((hasDerivAt_id' ψ).div_const 2).add
    (((hd_sin k ψ).mul (hd_cos k ψ)).div_const (2 * (k : ℝ)))).congr_deriv ?_
  field_simp
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq ((k : ℝ) * ψ)

lemma hd_K3 (k : ℕ) (hk : 1 ≤ k) (ψ : ℝ) :
    HasDerivAt (fun ψ => ψ / 2 - sin (k * ψ) * cos (k * ψ) / (2 * k)) (sin (k * ψ) ^ 2) ψ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (((hasDerivAt_id' ψ).div_const 2).sub
    (((hd_sin k ψ).mul (hd_cos k ψ)).div_const (2 * (k : ℝ)))).congr_deriv ?_
  field_simp
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq ((k : ℝ) * ψ)

lemma hd_K4 (k : ℕ) (hk : 1 ≤ k) (ψ : ℝ) :
    HasDerivAt (fun ψ => (sin (k * ψ) - sin (k * ψ) ^ 3 / 3) / k) (cos (k * ψ) ^ 3) ψ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (((hd_sin k ψ).sub (((hd_sin k ψ).pow 3).div_const 3)).div_const (k : ℝ)).congr_deriv ?_
  field_simp
  linear_combination (-3 * cos ((k : ℝ) * ψ)) * sin_sq_add_cos_sq ((k : ℝ) * ψ)

lemma hd_K5 (k : ℕ) (hk : 1 ≤ k) (ψ : ℝ) :
    HasDerivAt (fun ψ => sin (k * ψ) ^ 3 / (3 * k)) (cos (k * ψ) * sin (k * ψ) ^ 2) ψ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (((hd_sin k ψ).pow 3).div_const (3 * (k : ℝ))).congr_deriv ?_
  field_simp
  ring

lemma sin_k2pi (k : ℕ) : sin ((k : ℝ) * (2 * π)) = 0 := by
  rw [show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
  exact Real.sin_nat_mul_pi _

lemma cos_k2pi (k : ℕ) : cos ((k : ℝ) * (2 * π)) = 1 := by
  have := Real.cos_add_nat_mul_two_pi 0 k
  simp at this
  simp

lemma outer_int (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∫ ψ in (0)..2 * π, (2 * π + π * ε ^ 2 + π * (hW ε k ψ ^ 2 + hW1 ε k ψ ^ 2)) *
      (hW ε k ψ + hW2 ε k ψ) = 6 * π ^ 2 + π ^ 2 * ε ^ 2 * (5 - (k : ℝ) ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  set m := ε - ε * (k : ℝ) ^ 2 with hm
  set A0 := 2 * π + π * ε ^ 2 with hA0
  have hd : ∀ ψ, HasDerivAt (fun ψ => (A0 + π) * ψ
      + (2 * π * ε + (A0 + π) * m) * (sin (k * ψ) / k)
      + (π * ε ^ 2 + 2 * π * ε * m) * (ψ / 2 + sin (k * ψ) * cos (k * ψ) / (2 * k))
      + π * ε ^ 2 * (k : ℝ) ^ 2 * (ψ / 2 - sin (k * ψ) * cos (k * ψ) / (2 * k))
      + π * ε ^ 2 * m * ((sin (k * ψ) - sin (k * ψ) ^ 3 / 3) / k)
      + π * ε ^ 2 * (k : ℝ) ^ 2 * m * (sin (k * ψ) ^ 3 / (3 * k)))
      ((2 * π + π * ε ^ 2 + π * (hW ε k ψ ^ 2 + hW1 ε k ψ ^ 2)) * (hW ε k ψ + hW2 ε k ψ)) ψ := by
    intro ψ
    refine (((((((hasDerivAt_id' ψ).const_mul (A0 + π)).add
      ((hd_K1 k hk1 ψ).const_mul (2 * π * ε + (A0 + π) * m))).add
      ((hd_K2 k hk1 ψ).const_mul (π * ε ^ 2 + 2 * π * ε * m))).add
      ((hd_K3 k hk1 ψ).const_mul (π * ε ^ 2 * (k : ℝ) ^ 2))).add
      ((hd_K4 k hk1 ψ).const_mul (π * ε ^ 2 * m))).add
      ((hd_K5 k hk1 ψ).const_mul (π * ε ^ 2 * (k : ℝ) ^ 2 * m))).congr_deriv ?_
    simp only [hW, hW1, hW2, hm, hA0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ψ _ => hd ψ)]
  · simp only [sin_k2pi, cos_k2pi, mul_zero, Real.sin_zero, Real.cos_zero, hm, hA0]
    ring
  · apply Continuous.intervalIntegrable
    have := cont_hW ε k
    have := cont_hW1 ε k
    have := cont_hW2 ε k
    fun_prop

lemma perim_int (ε : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∫ ψ in (0)..2 * π, (hW ε k ψ + hW2 ε k ψ) = 2 * π := by
  have hd : ∀ ψ, HasDerivAt (fun ψ => ψ + (ε - ε * (k : ℝ) ^ 2) * (sin (k * ψ) / k))
      (hW ε k ψ + hW2 ε k ψ) ψ := by
    intro ψ
    refine ((hasDerivAt_id' ψ).add ((hd_K1 k hk ψ).const_mul (ε - ε * (k : ℝ) ^ 2))).congr_deriv ?_
    simp only [hW, hW2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ψ _ => hd ψ)]
  · simp only [sin_k2pi, mul_zero, Real.sin_zero]
    ring
  · apply Continuous.intervalIntegrable
    have := cont_hW ε k
    have := cont_hW2 ε k
    fun_prop

end OMA.X370727

namespace OMA.X370727

open Real MeasureTheory Set Filter OMA.S_mo_370727

lemma avg_eq (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1)
    (hpos : ∀ ψ θ, 0 ≤ hW ε k θ - rimX (hW ε k) ψ * cos θ - rimY (hW ε k) ψ * sin θ)
    (hpos' : ∀ ψ θ, cos (θ - ψ) < 1 →
      0 < hW ε k θ - rimX (hW ε k) ψ * cos θ - rimY (hW ε k) ψ * sin θ) :
    perimeter (hW ε k) = 2 * π ∧
      avgArchArea (hW ε k) = 3 * π + π * ε ^ 2 * (5 - (k : ℝ) ^ 2) / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hper : perimeter (hW ε k) = 2 * π := by
    unfold perimeter arcLength
    rw [speed_eq ε k hk1 hε]
    exact perim_int ε k hk1
  refine ⟨hper, ?_⟩
  have harea : ∀ ψ, archArea (hW ε k) ψ =
      2 * π + π * ε ^ 2 + π * (hW ε k ψ ^ 2 + hW1 ε k ψ ^ 2) := by
    intro ψ
    have hYe : rouletteY (hW ε k) ψ =
        fun θ => hW ε k θ - rimX (hW ε k) ψ * cos θ - rimY (hW ε k) ψ * sin θ :=
      funext fun θ => rouletteY_eq ε k hk1 hε ψ θ
    have hYc : Continuous (rouletteY (hW ε k) ψ) := by
      rw [hYe]
      have := cont_hW ε k
      fun_prop
    unfold archArea archRegion
    rw [area_lemma (rouletteX (hW ε k) ψ) (rouletteY (hW ε k) ψ) ψ (ψ + 2 * π)
      (by linarith [pi_pos]) (hd_roulX ε k hk1 hε ψ) hYc
      (fun θ _ => by rw [hYe]; exact hpos ψ θ) ?_]
    · rw [hYe, inner_int ε k hk]
      rw [rimX_eq, rimY_eq]
      simp only
      linear_combination π * (hW ε k ψ ^ 2 + hW1 ε k ψ ^ 2) * sin_sq_add_cos_sq ψ
    · intro θ hθ
      rw [hYe]
      apply hpos' ψ θ
      refine lt_of_le_of_ne (cos_le_one _) ?_
      intro h1
      have := (Real.cos_eq_one_iff_of_lt_of_lt (x := θ - ψ) (by linarith [hθ.1, pi_pos])
        (by linarith [hθ.2])).mp h1
      linarith [hθ.1]
  unfold avgArchArea
  rw [hper]
  have hcongr : ∫ ψ in (0)..2 * π, archArea (hW ε k) ψ * speed (hW ε k) ψ =
      ∫ ψ in (0)..2 * π, (2 * π + π * ε ^ 2 + π * (hW ε k ψ ^ 2 + hW1 ε k ψ ^ 2)) *
        (hW ε k ψ + hW2 ε k ψ) := by
    apply intervalIntegral.integral_congr
    intro ψ _
    simp only [harea, speed_eq ε k hk1 hε]
  rw [hcongr, outer_int ε k hk]
  have := pi_pos.ne'
  field_simp
  ring

lemma isWheel_hW (ε : ℝ) (k : ℕ) (hk : 1 ≤ k) (hε : ((k : ℝ) ^ 2 - 1) * |ε| < 1) :
    IsWheel (hW ε k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hW
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)))
  · intro θ
    simp only [hW, cos_shift]
  · intro θ
    rw [deriv_hW, deriv_hW1]
    exact rho_pos ε k hk hε θ

end OMA.X370727

namespace OMA.X370727

open Real MeasureTheory Set Filter OMA.S_mo_370727

lemma Y2 (ε ψ θ : ℝ) : hW ε 2 θ - rimX (hW ε 2) ψ * cos θ - rimY (hW ε 2) ψ * sin θ =
    (1 - cos (θ - ψ)) + ε * (1 - cos (θ - ψ)) *
      (2 * sin (2 * ψ) * sin (θ - ψ) - cos (2 * ψ) * (2 * cos (θ - ψ) + 1)) := by
  rw [rimX_eq, rimY_eq]
  simp only [hW, hW1]
  have hθ : θ = ψ + (θ - ψ) := by ring
  set u := θ - ψ
  rw [hθ]
  push_cast
  rw [show (2 : ℝ) * (ψ + u) = 2 * ψ + 2 * u by ring, cos_add (2 * ψ), cos_add ψ u, sin_add ψ u,
    cos_two_mul u, sin_two_mul u]
  linear_combination (-((1 + ε * cos (2 * ψ)) * cos u - 2 * ε * sin (2 * ψ) * sin u)) *
    sin_sq_add_cos_sq ψ

lemma Y3 (ε ψ θ : ℝ) : hW ε 3 θ - rimX (hW ε 3) ψ * cos θ - rimY (hW ε 3) ψ * sin θ =
    (1 - cos (θ - ψ)) + 4 * ε * sin (θ - ψ) ^ 2 *
      (sin (3 * ψ) * sin (θ - ψ) - cos (3 * ψ) * cos (θ - ψ)) := by
  rw [rimX_eq, rimY_eq]
  simp only [hW, hW1]
  have hθ : θ = ψ + (θ - ψ) := by ring
  set u := θ - ψ
  rw [hθ]
  push_cast
  rw [show (3 : ℝ) * (ψ + u) = 3 * ψ + 3 * u by ring, cos_add (3 * ψ), cos_add ψ u, sin_add ψ u,
    cos_three_mul u, sin_three_mul u]
  linear_combination (-((1 + ε * cos (3 * ψ)) * cos u - 3 * ε * sin (3 * ψ) * sin u)) *
    sin_sq_add_cos_sq ψ + (4 * ε * cos (3 * ψ) * cos u) * sin_sq_add_cos_sq u

lemma pos2 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) (ψ θ : ℝ) :
    (1 - 3 * ε) * (1 - cos (θ - ψ)) ≤
      hW ε 2 θ - rimX (hW ε 2) ψ * cos θ - rimY (hW ε 2) ψ * sin θ := by
  rw [Y2]
  set c := cos (θ - ψ)
  set s := sin (θ - ψ)
  set A := cos (2 * ψ)
  set B := sin (2 * ψ)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hAB : B ^ 2 + A ^ 2 = 1 := sin_sq_add_cos_sq _
  have hc1 : c ≤ 1 := cos_le_one _
  have hX : (A * (2 * c + 1) - 2 * B * s) ^ 2 ≤ 9 := by
    nlinarith [sq_nonneg (2 * A * s + B * (2 * c + 1))]
  have hX3 : A * (2 * c + 1) - 2 * B * s ≤ 3 := by
    nlinarith [sq_nonneg (A * (2 * c + 1) - 2 * B * s + 3)]
  have : 0 ≤ ε * (1 - c) * (3 - A * (2 * c + 1) + 2 * B * s) := by
    apply mul_nonneg (mul_nonneg h0 (by linarith)); linarith
  nlinarith

lemma pos3 (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) (ψ θ : ℝ) :
    (1 - 8 * ε) * (1 - cos (θ - ψ)) ≤
      hW ε 3 θ - rimX (hW ε 3) ψ * cos θ - rimY (hW ε 3) ψ * sin θ := by
  rw [Y3]
  set c := cos (θ - ψ)
  set s := sin (θ - ψ)
  set A := cos (3 * ψ)
  set B := sin (3 * ψ)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hAB : B ^ 2 + A ^ 2 = 1 := sin_sq_add_cos_sq _
  have hX : (B * s - A * c) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (B * c + A * s)]
  have hX1 : -1 ≤ B * s - A * c := by
    nlinarith [sq_nonneg (B * s - A * c - 1)]
  have h2 : 0 ≤ ε * s ^ 2 * (B * s - A * c + 1) := by
    apply mul_nonneg (mul_nonneg h0 (sq_nonneg _)); linarith
  have h3 : 0 ≤ ε * (1 - c) ^ 2 := mul_nonneg h0 (sq_nonneg _)
  nlinarith

end OMA.X370727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370727.main) := by
  intro h
  have hpi := Real.pi_pos
  rcases h (2 * Real.pi) (by positivity) with H | H
  · have hε : (((2 : ℕ) : ℝ) ^ 2 - 1) * |(1 / 4 : ℝ)| < 1 := by
      rw [abs_of_pos (by norm_num)]; norm_num
    have hε0 : (((2 : ℕ) : ℝ) ^ 2 - 1) * |(0 : ℝ)| < 1 := by simp
    have hp : ∀ ψ θ, 0 ≤ OMA.X370727.hW (1 / 4) 2 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW (1 / 4) 2) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW (1 / 4) 2) ψ * Real.sin θ := by
      intro ψ θ
      have := OMA.X370727.pos2 (1 / 4) (by norm_num) (by norm_num) ψ θ
      have := Real.cos_le_one (θ - ψ)
      nlinarith
    have hp' : ∀ ψ θ, Real.cos (θ - ψ) < 1 → 0 < OMA.X370727.hW (1 / 4) 2 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW (1 / 4) 2) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW (1 / 4) 2) ψ * Real.sin θ := by
      intro ψ θ hc
      have := OMA.X370727.pos2 (1 / 4) (by norm_num) (by norm_num) ψ θ
      nlinarith
    have q0 : ∀ ψ θ, 0 ≤ OMA.X370727.hW 0 2 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW 0 2) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW 0 2) ψ * Real.sin θ := by
      intro ψ θ
      have := OMA.X370727.pos2 0 le_rfl (by norm_num) ψ θ
      have := Real.cos_le_one (θ - ψ)
      nlinarith
    have q0' : ∀ ψ θ, Real.cos (θ - ψ) < 1 → 0 < OMA.X370727.hW 0 2 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW 0 2) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW 0 2) ψ * Real.sin θ := by
      intro ψ θ hc
      have := OMA.X370727.pos2 0 le_rfl (by norm_num) ψ θ
      nlinarith
    obtain ⟨hper, havg⟩ := OMA.X370727.avg_eq (1 / 4) 2 le_rfl hε hp hp'
    obtain ⟨-, havg0⟩ := OMA.X370727.avg_eq 0 2 le_rfl hε0 q0 q0'
    have hcirc : (fun _ : ℝ => 2 * Real.pi / (2 * Real.pi)) = OMA.X370727.hW 0 2 := by
      funext θ
      simp only [OMA.X370727.hW, zero_mul, add_zero]
      field_simp
    have := H _ (OMA.X370727.isWheel_hW (1 / 4) 2 (by norm_num) hε) hper
    rw [hcirc, havg, havg0] at this
    push_cast at this
    nlinarith
  · have hε : (((3 : ℕ) : ℝ) ^ 2 - 1) * |(1 / 10 : ℝ)| < 1 := by
      rw [abs_of_pos (by norm_num)]; norm_num
    have hε0 : (((2 : ℕ) : ℝ) ^ 2 - 1) * |(0 : ℝ)| < 1 := by simp
    have hp : ∀ ψ θ, 0 ≤ OMA.X370727.hW (1 / 10) 3 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW (1 / 10) 3) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW (1 / 10) 3) ψ * Real.sin θ := by
      intro ψ θ
      have := OMA.X370727.pos3 (1 / 10) (by norm_num) (by norm_num) ψ θ
      have := Real.cos_le_one (θ - ψ)
      nlinarith
    have hp' : ∀ ψ θ, Real.cos (θ - ψ) < 1 → 0 < OMA.X370727.hW (1 / 10) 3 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW (1 / 10) 3) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW (1 / 10) 3) ψ * Real.sin θ := by
      intro ψ θ hc
      have := OMA.X370727.pos3 (1 / 10) (by norm_num) (by norm_num) ψ θ
      nlinarith
    have q0 : ∀ ψ θ, 0 ≤ OMA.X370727.hW 0 2 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW 0 2) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW 0 2) ψ * Real.sin θ := by
      intro ψ θ
      have := OMA.X370727.pos2 0 le_rfl (by norm_num) ψ θ
      have := Real.cos_le_one (θ - ψ)
      nlinarith
    have q0' : ∀ ψ θ, Real.cos (θ - ψ) < 1 → 0 < OMA.X370727.hW 0 2 θ
        - OMA.S_mo_370727.rimX (OMA.X370727.hW 0 2) ψ * Real.cos θ
        - OMA.S_mo_370727.rimY (OMA.X370727.hW 0 2) ψ * Real.sin θ := by
      intro ψ θ hc
      have := OMA.X370727.pos2 0 le_rfl (by norm_num) ψ θ
      nlinarith
    obtain ⟨hper, havg⟩ := OMA.X370727.avg_eq (1 / 10) 3 (by norm_num) hε hp hp'
    obtain ⟨-, havg0⟩ := OMA.X370727.avg_eq 0 2 le_rfl hε0 q0 q0'
    have hcirc : (fun _ : ℝ => 2 * Real.pi / (2 * Real.pi)) = OMA.X370727.hW 0 2 := by
      funext θ
      simp only [OMA.X370727.hW, zero_mul, add_zero]
      field_simp
    have := H _ (OMA.X370727.isWheel_hW (1 / 10) 3 (by norm_num) hε) hper
    rw [hcirc, havg, havg0] at this
    push_cast at this
    nlinarith
