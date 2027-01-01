import OMAStatements.S_arxiv_2309_13370_c2
import Mathlib

namespace W24c
open OMA.S_arxiv_2309_13370_c2 Set intervalIntegral

/-! ### The abstract quadratic fixed point -/

lemma growth_exists {T : Type} (e d : T → ℝ) (B : ℝ) (hB : ∀ t, e t ≤ B) (hd : ∀ t, 0 ≤ d t) (t0 : T) (h0 : 0 < e t0) :
    ∃ l, 0 < l ∧ IsLUB {v | ∃ t, v = e t - l * d t} (l ^ 2) := by
  let L : Set ℝ := {s | 0 < s ∧ ∃ t, s ^ 2 < e t - s * d t}
  have hB0 : 0 < B := h0.trans_le (hB t0)
  have hbdd : BddAbove L := by
    refine ⟨B + 1, ?_⟩
    rintro s ⟨hs, t, ht⟩
    have h1 := hB t
    have h2 := mul_nonneg hs.le (hd t)
    nlinarith
  have hne : L.Nonempty := by
    have h1 := hd t0
    have hden : 0 < 1 + e t0 + d t0 := by linarith
    refine ⟨e t0 / (2 * (1 + e t0 + d t0)), by positivity, t0, ?_⟩
    set s := e t0 / (2 * (1 + e t0 + d t0)) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s * (2 * (1 + e t0 + d t0)) = e t0 := by rw [hs]; field_simp
    have hs2 : s < 1 := by nlinarith
    nlinarith
  obtain ⟨s0, hs0⟩ := hne
  have hl : 0 < sSup L := hs0.1.trans_le (le_csSup hbdd hs0)
  refine ⟨sSup L, hl, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    by_contra! hlt
    have hc : Filter.Tendsto (fun s : ℝ => e t - s * d t - s ^ 2) (nhdsWithin (sSup L) (Ioi (sSup L)))
        (nhds (e t - sSup L * d t - (sSup L) ^ 2)) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have h1 := hc.eventually (lt_mem_nhds (show (0 : ℝ) < _ by linarith))
    obtain ⟨s, hs, hs'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact absurd (le_csSup hbdd (show s ∈ L from ⟨hl.trans hs', t, by linarith⟩)) (not_le.2 hs')
  · intro b hb
    by_contra! hlt
    have hc : Filter.Tendsto (fun s : ℝ => s ^ 2 - (sSup L - s) * (2 * B / sSup L)) (nhds (sSup L))
        (nhds ((sSup L) ^ 2 - (sSup L - sSup L) * (2 * B / sSup L))) := Continuous.tendsto (by fun_prop) _
    have h1 := hc.eventually (lt_mem_nhds (show b < _ by simpa using hlt))
    have h2 : ∀ᶠ s in nhds (sSup L), sSup L / 2 < s := lt_mem_nhds (by linarith)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup ⟨s0, hs0⟩ (show sSup L - ε < sSup L by linarith)
    have hle := le_csSup hbdd hs
    obtain ⟨h4, h5⟩ := h3 (show dist s (sSup L) < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨hs1, t, ht⟩ := hs
    have h6 : d t ≤ 2 * B / sSup L := by
      rw [le_div_iff₀ hl]
      have := hB t
      have := hd t
      nlinarith [sq_nonneg s]
    have h7 := hb ⟨t, rfl⟩
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ sSup L - s by linarith)
    nlinarith

lemma growth_unique {T : Type} (e d : T → ℝ) (hd : ∀ t, 0 ≤ d t) {l l' : ℝ} (h : 0 < l) (hll : l < l')
    (h1 : IsLUB {v | ∃ t, v = e t - l * d t} (l ^ 2)) (h2 : IsLUB {v | ∃ t, v = e t - l' * d t} (l' ^ 2)) : False := by
  have : l' ^ 2 ≤ l ^ 2 := by
    refine h2.2 ?_
    rintro _ ⟨t, rfl⟩
    have := h1.1 ⟨t, rfl⟩
    have := mul_le_mul_of_nonneg_right hll.le (hd t)
    linarith
  nlinarith

/-! ### One layer -/
section layer
variable {g a b : ℝ} {P ρ : ℝ → ℝ}

lemma cont_dP (h : HydroLayer g a b P ρ) : ContinuousOn (fun y => deriv P (ρ y)) (Icc a b) :=
  ((h.smooth.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp h.cont) (fun y hy => h.pos y hy)

lemma dP_pos (h : HydroLayer g a b P ρ) {y : ℝ} (hy : y ∈ Icc a b) : 0 < deriv P (ρ y) := h.mono _ (h.pos y hy)

lemma deriv_rho (h : HydroLayer g a b P ρ) {y : ℝ} (hy : y ∈ Ioo a b) :
    HasDerivAt ρ (-g * ρ y / deriv P (ρ y)) y := by
  have hy' := Ioo_subset_Icc_self hy
  have h1 : HasDerivAt ρ (deriv ρ y) y := (h.diff.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have h2 : HasDerivAt P (deriv P (ρ y)) (ρ y) :=
    ((h.smooth.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds (h.pos y hy'))).hasDerivAt
  have h3 := (h2.comp y h1).deriv
  have h4 := h.hydro y hy
  have h5 : deriv P (ρ y) * deriv ρ y = -g * ρ y := h3.symm.trans h4
  have h6 := dP_pos h hy'
  rw [← h5, mul_div_cancel_left₀ _ h6.ne']
  exact h1

/-- Formula (2.14) on one layer. -/
lemma layerE_eq (hab : a ≤ b) (h : HydroLayer g a b P ρ) (x₁ x₂ : ℝ) {φ θ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hθ : ContDiff ℝ 1 θ) (hψ : ContDiff ℝ 1 ψ) :
    layerE a b g x₁ x₂ P ρ φ θ ψ = g * ρ a * ψ a ^ 2 - g * ρ b * ψ b ^ 2
      - ∫ y in a..b, deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y)) ^ 2 := by
  have c1 := cont_dP h
  have c2 := h.cont
  have c3 : ContinuousOn φ (Icc a b) := hφ.continuous.continuousOn
  have c4 : ContinuousOn θ (Icc a b) := hθ.continuous.continuousOn
  have c5 : ContinuousOn ψ (Icc a b) := hψ.continuous.continuousOn
  have c6 : ContinuousOn (deriv ψ) (Icc a b) := (hψ.continuous_deriv le_rfl).continuousOn
  have hne : ∀ y ∈ Icc a b, deriv P (ρ y) ≠ 0 := fun y hy => (dP_pos h hy).ne'
  have cF : ContinuousOn (fun y => g ^ 2 * ρ y / deriv P (ρ y) * ψ y ^ 2 - 2 * g * ρ y * ψ y * deriv ψ y) (Icc a b) := by
    fun_prop (disch := assumption)
  have hF : ∫ y in a..b, (g ^ 2 * ρ y / deriv P (ρ y) * ψ y ^ 2 - 2 * g * ρ y * ψ y * deriv ψ y)
      = (-g * ρ b * ψ b ^ 2) - (-g * ρ a * ψ a ^ 2) := by
    refine integral_eq_sub_of_hasDerivAt_of_le (f := fun y => -g * ρ y * ψ y ^ 2) hab (by fun_prop) ?_
      (cF.intervalIntegrable_of_Icc hab)
    intro y hy
    have h1 := deriv_rho h hy
    have h2 : HasDerivAt ψ (deriv ψ y) y := (hψ.differentiable one_ne_zero y).hasDerivAt
    refine ((h1.const_mul (-g)).mul (h2.pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have cG : ContinuousOn (fun y => deriv P (ρ y) * ρ y *
      (g / deriv P (ρ y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y)) ^ 2) (Icc a b) := by
    fun_prop (disch := assumption)
  have key : layerE a b g x₁ x₂ P ρ φ θ ψ = ∫ y in a..b,
      ((g ^ 2 * ρ y / deriv P (ρ y) * ψ y ^ 2 - 2 * g * ρ y * ψ y * deriv ψ y) -
        deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y)) ^ 2) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    have := hne y hy
    field_simp
    ring
  rw [key, integral_sub (cF.intervalIntegrable_of_Icc hab) (cG.intervalIntegrable_of_Icc hab), hF]
  ring

lemma layer_sq_nonneg (hab : a ≤ b) (h : HydroLayer g a b P ρ) (F : ℝ → ℝ) :
    0 ≤ ∫ y in a..b, deriv P (ρ y) * ρ y * F y ^ 2 :=
  integral_nonneg hab fun y hy => mul_nonneg (mul_nonneg (dP_pos h hy).le (h.pos y hy).le) (sq_nonneg _)

lemma layerE_le (hab : a ≤ b) (hg : 0 ≤ g) (h : HydroLayer g a b P ρ) (x₁ x₂ : ℝ) {φ θ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hθ : ContDiff ℝ 1 θ) (hψ : ContDiff ℝ 1 ψ) :
    layerE a b g x₁ x₂ P ρ φ θ ψ ≤ g * (|x₁| + |x₂|) * layerJ a b ρ φ θ ψ := by
  have c1 := cont_dP h
  have c2 := h.cont
  have c3 : ContinuousOn φ (Icc a b) := hφ.continuous.continuousOn
  have c4 : ContinuousOn θ (Icc a b) := hθ.continuous.continuousOn
  have c5 : ContinuousOn ψ (Icc a b) := hψ.continuous.continuousOn
  have c6 : ContinuousOn (deriv ψ) (Icc a b) := (hψ.continuous_deriv le_rfl).continuousOn
  rw [layerE, layerJ, ← integral_const_mul]
  refine integral_mono_on hab (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop))
    (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop)) fun y hy => ?_
  have h1 := mul_nonneg (mul_nonneg (dP_pos h hy).le (h.pos y hy).le)
    (sq_nonneg (x₁ * φ y + x₂ * θ y + deriv ψ y))
  have h2 : 2 * (x₁ * φ y + x₂ * θ y) * ψ y ≤ (|x₁| + |x₂|) * (φ y ^ 2 + θ y ^ 2 + ψ y ^ 2) := by
    have e1 : 2 * x₁ * (φ y * ψ y) ≤ |x₁| * (φ y ^ 2 + ψ y ^ 2) := by
      have i1 : x₁ * (2 * (φ y * ψ y)) ≤ |x₁| * |2 * (φ y * ψ y)| := by rw [← abs_mul]; exact le_abs_self _
      have i2 : |2 * (φ y * ψ y)| ≤ φ y ^ 2 + ψ y ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (φ y + ψ y), sq_nonneg (φ y - ψ y)]
      have := mul_le_mul_of_nonneg_left i2 (abs_nonneg x₁)
      linarith
    have e2 : 2 * x₂ * (θ y * ψ y) ≤ |x₂| * (θ y ^ 2 + ψ y ^ 2) := by
      have i1 : x₂ * (2 * (θ y * ψ y)) ≤ |x₂| * |2 * (θ y * ψ y)| := by rw [← abs_mul]; exact le_abs_self _
      have i2 : |2 * (θ y * ψ y)| ≤ θ y ^ 2 + ψ y ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ y + ψ y), sq_nonneg (θ y - ψ y)]
      have := mul_le_mul_of_nonneg_left i2 (abs_nonneg x₂)
      linarith
    have e3 := mul_nonneg (abs_nonneg x₁) (sq_nonneg (θ y))
    have e4 := mul_nonneg (abs_nonneg x₂) (sq_nonneg (φ y))
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hg (h.pos y hy).le)
  nlinarith

lemma layerD_nonneg (hab : a ≤ b) {μ ς : ℝ} (hμ : 0 ≤ μ) (hς : 0 ≤ ς) (x₁ x₂ : ℝ) (φ θ ψ : ℝ → ℝ) :
    0 ≤ layerD a b μ ς x₁ x₂ φ θ ψ := integral_nonneg hab fun y _ => by positivity

lemma layerJ_nonneg (hab : a ≤ b) (h : HydroLayer g a b P ρ) (φ θ ψ : ℝ → ℝ) : 0 ≤ layerJ a b ρ φ θ ψ :=
  integral_nonneg hab fun y hy => mul_nonneg (h.pos y hy).le (by positivity)

lemma layer_bound (h : HydroLayer g a b P ρ) : ∃ C > 0, ∀ y ∈ Icc a b, ρ y / deriv P (ρ y) ≤ C := by
  have hc : ContinuousOn (fun y => ρ y / deriv P (ρ y)) (Icc a b) :=
    h.cont.div (cont_dP h) (fun y hy => (dP_pos h hy).ne')
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max C 1, by positivity, fun y hy => (le_abs_self _).trans ((hC y hy).trans (le_max_left _ _))⟩

/-- The loss term for a mode with `x₁ φ + x₂ θ + ψ' = 0` and `0 ≤ ψ ≤ 1` supported in an interval `[c, d]`. -/
lemma loss_le (h : HydroLayer g a b P ρ) {C c d : ℝ} (hC0 : 0 < C)
    (hC : ∀ y ∈ Icc a b, ρ y / deriv P (ρ y) ≤ C) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {ψ F : ℝ → ℝ}
    (hψ : Continuous ψ) (h01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) (hs1 : a = c ∨ ∀ y ∈ Icc a c, ψ y = 0)
    (hs2 : d = b ∨ ∀ y ∈ Icc d b, ψ y = 0)
    (hF : ∀ y, F y = 0) :
    ∫ y in a..b, deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - F y) ^ 2 ≤ g ^ 2 * C * (d - c) := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have c1 := cont_dP h
  have c2 := h.cont
  have c5 : ContinuousOn ψ (Icc a b) := hψ.continuousOn
  have hne : ∀ y ∈ Icc a b, deriv P (ρ y) ≠ 0 := fun y hy => (dP_pos h hy).ne'
  have cG : ContinuousOn (fun y => deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - F y) ^ 2) (Icc a b) := by
    simp only [hF, sub_zero]
    fun_prop (disch := assumption)
  have ii : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable
      (fun y => deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - F y) ^ 2) MeasureTheory.volume u v :=
    fun u v h1 h2 h3 => (cG.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
  rw [← integral_add_adjacent_intervals (ii a c le_rfl hac (hcd.trans hdb)) (ii c b hac (hcd.trans hdb) le_rfl),
    ← integral_add_adjacent_intervals (ii c d hac hcd hdb) (ii d b (hac.trans hcd) hdb le_rfl)]
  have z1 : ∫ y in a..c, deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - F y) ^ 2 = 0 := by
    rcases hs1 with rfl | hs1
    · exact integral_same
    rw [integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le hac] at hy
      simp [hF, hs1 y hy]
  have z2 : ∫ y in d..b, deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - F y) ^ 2 = 0 := by
    rcases hs2 with rfl | hs2
    · exact integral_same
    rw [integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy
      rw [uIcc_of_le hdb] at hy
      simp [hF, hs2 y hy]
  rw [z1, z2, zero_add, add_zero]
  calc _ ≤ ∫ _y in c..d, g ^ 2 * C := by
        refine integral_mono_on hcd (ii c d hac hcd hdb) intervalIntegrable_const fun y hy => ?_
        have hy' : y ∈ Icc a b := ⟨hac.trans hy.1, hy.2.trans hdb⟩
        have e : deriv P (ρ y) * ρ y * (g / deriv P (ρ y) * ψ y - F y) ^ 2
            = g ^ 2 * (ρ y / deriv P (ρ y) * ψ y ^ 2) := by
          rw [hF]
          have := hne y hy'
          field_simp
          ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg g)
        have h1 : ψ y ^ 2 ≤ 1 := pow_le_one₀ (h01 y).1 (h01 y).2
        have h2 : 0 ≤ ρ y / deriv P (ρ y) := div_nonneg (h.pos y hy').le (dP_pos h hy').le
        nlinarith [hC y hy']
    _ = _ := by simp; ring

end layer

/-! ### The two layers -/
section model
variable {M : Model}

lemma E_eq (hM : M.Equilibrium) (x₁ x₂ : ℝ) {φ θ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hθ : ContDiff ℝ 1 θ) (hψ : Adm M ψ) :
    E M x₁ x₂ φ θ ψ = (M.g * (M.ρp 0 - M.ρm 0) - M.ϑ * (x₁ ^ 2 + x₂ ^ 2)) * ψ 0 ^ 2
      - (∫ y in M.hm..0, deriv M.Pm (M.ρm y) * M.ρm y *
          (M.g / deriv M.Pm (M.ρm y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y)) ^ 2)
      - (∫ y in (0)..M.hp, deriv M.Pp (M.ρp y) * M.ρp y *
          (M.g / deriv M.Pp (M.ρp y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y)) ^ 2) := by
  rw [E, layerE_eq hM.hm_neg.le hM.lower x₁ x₂ hφ hθ hψ.1, layerE_eq hM.hp_pos.le hM.upper x₁ x₂ hφ hθ hψ.1,
    hψ.2.1, hψ.2.2]
  ring

lemma E_nonpos (hM : M.Equilibrium) (x₁ x₂ : ℝ) (hc : M.g * (M.ρp 0 - M.ρm 0) ≤ M.ϑ * (x₁ ^ 2 + x₂ ^ 2))
    {φ θ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hθ : ContDiff ℝ 1 θ) (hψ : Adm M ψ) : E M x₁ x₂ φ θ ψ ≤ 0 := by
  rw [E_eq hM x₁ x₂ hφ hθ hψ]
  have h1 := layer_sq_nonneg hM.hm_neg.le hM.lower
    (fun y => M.g / deriv M.Pm (M.ρm y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y))
  have h2 := layer_sq_nonneg hM.hp_pos.le hM.upper
    (fun y => M.g / deriv M.Pp (M.ρp y) * ψ y - (x₁ * φ y + x₂ * θ y + deriv ψ y))
  have h3 := mul_nonneg (sub_nonneg.2 hc) (sq_nonneg (ψ 0))
  linarith

lemma E_le (hM : M.Equilibrium) (x₁ x₂ : ℝ) {φ θ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hθ : ContDiff ℝ 1 θ)
    (hψ : ContDiff ℝ 1 ψ) : E M x₁ x₂ φ θ ψ ≤ M.g * (|x₁| + |x₂|) * J M φ θ ψ := by
  have h1 := layerE_le hM.hm_neg.le hM.g_pos.le hM.lower x₁ x₂ hφ hθ hψ
  have h2 := layerE_le hM.hp_pos.le hM.g_pos.le hM.upper x₁ x₂ hφ hθ hψ
  have h3 : 0 ≤ M.ϑ * (x₁ ^ 2 + x₂ ^ 2) * ψ 0 ^ 2 :=
    mul_nonneg (mul_nonneg hM.ϑ_nonneg (by positivity)) (sq_nonneg _)
  rw [E, J, mul_add]
  linarith

lemma D_nonneg (hM : M.Equilibrium) (x₁ x₂ : ℝ) (φ θ ψ : ℝ → ℝ) : 0 ≤ D M x₁ x₂ φ θ ψ :=
  add_nonneg (layerD_nonneg hM.hm_neg.le hM.μm_pos.le hM.ςm_nonneg _ _ _ _ _)
    (layerD_nonneg hM.hp_pos.le hM.μp_pos.le hM.ςp_nonneg _ _ _ _ _)

lemma exists_mode (hM : M.Equilibrium) (x₁ x₂ : ℝ) (hx : (x₁, x₂) ≠ (0, 0))
    (hc : M.ϑ * (x₁ ^ 2 + x₂ ^ 2) < M.g * (M.ρp 0 - M.ρm 0)) :
    ∃ φ θ ψ : ℝ → ℝ, Adm M φ ∧ Adm M θ ∧ Adm M ψ ∧ 0 < E M x₁ x₂ φ θ ψ := by
  have hN : 0 < x₁ ^ 2 + x₂ ^ 2 := by
    rcases eq_or_ne x₁ 0 with h | h
    · have : x₂ ≠ 0 := fun h' => hx (by rw [h, h'])
      positivity
    · positivity
  obtain ⟨C1, hC1, hb1⟩ := layer_bound hM.lower
  obtain ⟨C2, hC2, hb2⟩ := layer_bound hM.upper
  have hg := hM.g_pos
  have hm := hM.hm_neg
  have hp := hM.hp_pos
  set c := M.g * (M.ρp 0 - M.ρm 0) - M.ϑ * (x₁ ^ 2 + x₂ ^ 2) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hK : 0 < M.g ^ 2 * (C1 + C2) := by positivity
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε < -M.hm ∧ ε < M.hp ∧ M.g ^ 2 * (C1 + C2) * ε < c := by
    refine ⟨min (min (-M.hm / 2) (M.hp / 2)) (c / (2 * (M.g ^ 2 * (C1 + C2)))), ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min ?_ ?_) ?_
      · linarith
      · linarith
      · positivity
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_lt ?_
      have : M.g ^ 2 * (C1 + C2) * (c / (2 * (M.g ^ 2 * (C1 + C2)))) = c / 2 := by field_simp
      rw [this]; linarith
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hβs : ∀ y, ε ≤ |y| → β y = 0 := fun y hy => β.zero_of_le_dist (by simpa [Real.dist_eq] using hy)
  have hβ2 : ContDiff ℝ 2 (β : ℝ → ℝ) := β.contDiff
  have hβ1 : ContDiff ℝ 1 (β : ℝ → ℝ) := β.contDiff
  have hdβ : ContDiff ℝ 1 (deriv (β : ℝ → ℝ)) := by
    have h2 : ContDiff ℝ (1 + 1) (β : ℝ → ℝ) := by rw [one_add_one_eq_two]; exact hβ2
    exact (contDiff_succ_iff_deriv.1 h2).2.2
  have hdz : ∀ y, ε < |y| → deriv (β : ℝ → ℝ) y = 0 := by
    intro y hy
    have : (β : ℝ → ℝ) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      exact hβs z (le_of_lt hz)
    rw [this.deriv_eq, deriv_const]
  have am : |M.hm| = -M.hm := abs_of_neg hm
  have ap : |M.hp| = M.hp := abs_of_pos hp
  let N := x₁ ^ 2 + x₂ ^ 2
  have hA : ∀ k : ℝ, Adm M (fun y => k * deriv (β : ℝ → ℝ) y) := fun k =>
    ⟨contDiff_const.mul hdβ, by simp only; rw [hdz _ (by rw [am]; exact hε1), mul_zero],
      by simp only; rw [hdz _ (by rw [ap]; exact hε2), mul_zero]⟩
  have hAβ : Adm M β := ⟨hβ1, hβs _ (by rw [am]; exact hε1.le), hβs _ (by rw [ap]; exact hε2.le)⟩
  refine ⟨_, _, β, hA (-x₁ / N), hA (-x₂ / N), hAβ, ?_⟩
  rw [E_eq hM x₁ x₂ (hA (-x₁ / N)).1 (hA (-x₂ / N)).1 hAβ]
  have hF : ∀ y, x₁ * (-x₁ / N * deriv (β : ℝ → ℝ) y) + x₂ * (-x₂ / N * deriv (β : ℝ → ℝ) y)
      + deriv (β : ℝ → ℝ) y = 0 := by
    intro y
    have : N ≠ 0 := hN.ne'
    field_simp
    simp only [N]; ring
  have h01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1 := fun y => ⟨β.nonneg, β.le_one⟩
  have l1 := loss_le hM.lower hC1 hb1 (c := -ε) (d := 0) (by linarith) (by linarith) le_rfl hβ1.continuous h01
    (Or.inr fun y hy => hβs y (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])) (Or.inl rfl) hF
  have l2 := loss_le hM.upper hC2 hb2 (c := 0) (d := ε) le_rfl hε.le hε2.le hβ1.continuous h01
    (Or.inl rfl) (Or.inr fun y hy => hβs y (by rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.1)) hF
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (by simp [β]; positivity)
  rw [hβ0]
  nlinarith

lemma adm_smul {f : ℝ → ℝ} (k : ℝ) (h : Adm M f) : Adm M (fun y => k * f y) :=
  ⟨contDiff_const.mul h.1, by simp only [h.2.1, mul_zero], by simp only [h.2.2, mul_zero]⟩

lemma J_smul (k : ℝ) (φ θ ψ : ℝ → ℝ) :
    J M (fun y => k * φ y) (fun y => k * θ y) (fun y => k * ψ y) = k ^ 2 * J M φ θ ψ := by
  simp only [J, layerJ, mul_add, ← integral_const_mul]
  congr 1 <;> exact integral_congr fun y _ => by ring

lemma E_smul (x₁ x₂ k : ℝ) (φ θ ψ : ℝ → ℝ) :
    E M x₁ x₂ (fun y => k * φ y) (fun y => k * θ y) (fun y => k * ψ y) = k ^ 2 * E M x₁ x₂ φ θ ψ := by
  have h : ∀ a b (P ρ : ℝ → ℝ), layerE a b M.g x₁ x₂ P ρ (fun y => k * φ y) (fun y => k * θ y) (fun y => k * ψ y)
      = k ^ 2 * layerE a b M.g x₁ x₂ P ρ φ θ ψ := by
    intro a b P ρ
    simp only [layerE, ← integral_const_mul]
    refine integral_congr fun y _ => ?_
    simp only [deriv_const_mul_field']
    ring
  rw [E, E, h, h]; ring

/-- The normalised modes. -/
def T (M : Model) : Type :=
  {t : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) // Adm M t.1 ∧ Adm M t.2.1 ∧ Adm M t.2.2 ∧ J M t.1 t.2.1 t.2.2 = 1}

lemma set_eq (x₁ x₂ l : ℝ) : {v | ∃ φ θ ψ : ℝ → ℝ, Adm M φ ∧ Adm M θ ∧ Adm M ψ ∧ J M φ θ ψ = 1 ∧
    v = E M x₁ x₂ φ θ ψ - l * D M x₁ x₂ φ θ ψ} =
    {v | ∃ t : T M, v = E M x₁ x₂ t.1.1 t.1.2.1 t.1.2.2 - l * D M x₁ x₂ t.1.1 t.1.2.1 t.1.2.2} := by
  ext v
  constructor
  · rintro ⟨φ, θ, ψ, h1, h2, h3, h4, h5⟩
    exact ⟨⟨(φ, θ, ψ), h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨⟨φ, θ, ψ⟩, h1, h2, h3, h4⟩, h5⟩
    exact ⟨φ, θ, ψ, h1, h2, h3, h4, h5⟩

lemma threshold (hM : M.Equilibrium) (x₁ x₂ : ℝ) (hx : (x₁, x₂) ≠ (0, 0)) :
    (∃ l, IsGrowthRate M x₁ x₂ l) ↔ M.ϑ * (x₁ ^ 2 + x₂ ^ 2) < M.g * (M.ρp 0 - M.ρm 0) := by
  constructor
  · rintro ⟨l, hl, hlub⟩
    by_contra! hc
    have : l ^ 2 ≤ 0 := by
      refine hlub.2 ?_
      rintro _ ⟨φ, θ, ψ, h1, h2, h3, -, rfl⟩
      have e1 := E_nonpos hM x₁ x₂ hc h1.1 h2.1 h3
      have e2 := mul_nonneg hl.le (D_nonneg hM x₁ x₂ φ θ ψ)
      linarith
    nlinarith
  · intro hc
    obtain ⟨φ, θ, ψ, h1, h2, h3, h4⟩ := exists_mode hM x₁ x₂ hx hc
    have hJ : 0 < J M φ θ ψ := by
      have e1 := E_le hM x₁ x₂ h1.1 h2.1 h3.1
      have e2 : 0 ≤ M.g * (|x₁| + |x₂|) := mul_nonneg hM.g_pos.le (by positivity)
      by_contra! hJ
      nlinarith
    have hk : ((Real.sqrt (J M φ θ ψ))⁻¹) ^ 2 * J M φ θ ψ = 1 := by
      rw [inv_pow, Real.sq_sqrt hJ.le, inv_mul_cancel₀ hJ.ne']
    have hk0 : 0 < ((Real.sqrt (J M φ θ ψ))⁻¹) ^ 2 := by positivity
    let t0 : T M := ⟨(_, _, _), adm_smul (Real.sqrt (J M φ θ ψ))⁻¹ h1, adm_smul _ h2, adm_smul _ h3,
      (J_smul _ _ _ _).trans hk⟩
    obtain ⟨l, hl, hlub⟩ := growth_exists (T := T M) (fun t => E M x₁ x₂ t.1.1 t.1.2.1 t.1.2.2)
      (fun t => D M x₁ x₂ t.1.1 t.1.2.1 t.1.2.2) (M.g * (|x₁| + |x₂|))
      (fun t => by
        have := E_le hM x₁ x₂ t.2.1.1 t.2.2.1.1 t.2.2.2.1.1
        rwa [t.2.2.2.2, mul_one] at this)
      (fun t => D_nonneg hM _ _ _ _ _) t0 (by
        rw [E_smul]; exact mul_pos hk0 h4)
    exact ⟨l, hl, by rw [set_eq]; exact hlub⟩

lemma unique_rate (hM : M.Equilibrium) (x₁ x₂ l l' : ℝ) (h : IsGrowthRate M x₁ x₂ l) (h' : IsGrowthRate M x₁ x₂ l') :
    l = l' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  rw [set_eq] at h2 h2'
  rcases lt_trichotomy l l' with hl | hl | hl
  · exact (growth_unique _ _ (fun t : T M => D_nonneg hM _ _ _ _ _) h1 hl h2 h2').elim
  · exact hl
  · exact (growth_unique _ _ (fun t : T M => D_nonneg hM _ _ _ _ _) h1' hl h2' h2).elim

lemma exists_small (hM : M.Equilibrium) (h : M.ρm 0 < M.ρp 0) :
    ∃ x₁ x₂ : ℝ, (x₁, x₂) ≠ (0, 0) ∧ M.ϑ * (x₁ ^ 2 + x₂ ^ 2) < M.g * (M.ρp 0 - M.ρm 0) := by
  have hc : 0 < M.g * (M.ρp 0 - M.ρm 0) := mul_pos hM.g_pos (sub_pos.2 h)
  have h1 : 0 < M.g * (M.ρp 0 - M.ρm 0) / (M.ϑ + 1) := div_pos hc (by linarith [hM.ϑ_nonneg])
  refine ⟨Real.sqrt (M.g * (M.ρp 0 - M.ρm 0) / (M.ϑ + 1)), 0, ?_, ?_⟩
  · intro h2
    exact (Real.sqrt_pos.2 h1).ne' (congrArg Prod.fst h2)
  · rw [Real.sq_sqrt h1.le, zero_pow two_ne_zero, add_zero, mul_div_assoc', div_lt_iff₀ (by linarith [hM.ϑ_nonneg])]
    nlinarith

end model

/-! ### The equilibria exist: isothermal layers with the heavier fluid on top -/

lemma isothermal_layer (a b c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    HydroLayer 1 a b (fun τ => k * τ) (fun y => c * Real.exp (-(y / k))) where
  smooth := by fun_prop
  mono := fun τ _ => by rw [deriv_const_mul_field']; simpa using hk
  cont := by fun_prop
  diff := by fun_prop
  pos := fun y _ => by positivity
  hydro := fun y _ => by
    have h : HasDerivAt (fun z : ℝ => k * (c * Real.exp (-(z / k)))) (k * (c * (Real.exp (-(y / k)) * (-(1 / k))))) y :=
      ((((hasDerivAt_id y).div_const k).neg.exp).const_mul c).const_mul k
    rw [h.deriv]; field_simp

lemma equilibrium_exists : ∃ M : Model, M.Equilibrium ∧ M.ρm 0 < M.ρp 0 :=
  ⟨⟨-1, 1, 1, 1, 1, 1, 1, 1, fun τ => 2 * τ, fun τ => 1 * τ, fun y => 1 * Real.exp (-(y / 2)),
    fun y => 2 * Real.exp (-(y / 1))⟩,
    { hm_neg := by norm_num, hp_pos := one_pos, g_pos := one_pos, ϑ_nonneg := zero_le_one, μm_pos := one_pos
      μp_pos := one_pos, ςm_nonneg := zero_le_one, ςp_nonneg := zero_le_one
      lower := isothermal_layer _ _ _ _ one_pos two_pos
      upper := isothermal_layer _ _ _ _ two_pos one_pos
      pressure := by norm_num }, by norm_num⟩

end W24c

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13370_c2.main := by
  intro M hM
  refine ⟨fun x₁ x₂ hx => ⟨W24c.threshold hM x₁ x₂ hx, W24c.unique_rate hM x₁ x₂⟩, ?_, ?_⟩
  · rintro ⟨x₁, x₂, hx, hl⟩
    have h1 := (W24c.threshold hM x₁ x₂ hx).1 hl
    have h2 : 0 ≤ M.ϑ * (x₁ ^ 2 + x₂ ^ 2) := mul_nonneg hM.ϑ_nonneg (by positivity)
    have h3 := pos_of_mul_pos_right (h2.trans_lt h1) hM.g_pos.le
    linarith
  · intro h
    obtain ⟨x₁, x₂, hx, hc⟩ := W24c.exists_small hM h
    exact ⟨x₁, x₂, hx, (W24c.threshold hM x₁ x₂ hx).2 hc⟩
