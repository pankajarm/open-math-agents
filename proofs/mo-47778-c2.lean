import OMAStatements.S_mo_47778_c2

namespace MO47778C2

open Set Filter

def IsLocalMaxVal (Ψ : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ t₀ a b : ℝ, a < t₀ ∧ t₀ < b ∧ Ψ t₀ = v ∧ ∀ t ∈ Ioo a b, Ψ t ≤ v

def IsLocalMinVal (Ψ : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ t₀ a b : ℝ, a < t₀ ∧ t₀ < b ∧ Ψ t₀ = v ∧ ∀ t ∈ Ioo a b, v ≤ Ψ t

lemma countable_localMaxVal (Ψ : ℝ → ℝ) : {v : ℝ | IsLocalMaxVal Ψ v}.Countable := by
  have hrat : ∀ v : {v : ℝ | IsLocalMaxVal Ψ v},
      ∃ pq : ℚ × ℚ, ∃ t₀ : ℝ,
        (pq.1 : ℝ) < t₀ ∧ t₀ < (pq.2 : ℝ) ∧ Ψ t₀ = v.1 ∧
        ∀ t ∈ Ioo (pq.1 : ℝ) (pq.2 : ℝ), Ψ t ≤ v.1 := by
    rintro ⟨v, t₀, a, b, hat, htb, hvt, hmax⟩
    obtain ⟨p, hap, hpt⟩ := exists_rat_btwn hat
    obtain ⟨q, htq, hqb⟩ := exists_rat_btwn htb
    refine ⟨(p, q), t₀, hpt, htq, hvt, fun t ht => hmax t ⟨lt_trans hap ht.1, lt_trans ht.2 hqb⟩⟩
  choose f hf using hrat
  have hinj : Function.Injective f := by
    intro v₁ v₂ hEq
    obtain ⟨t₁, hp₁, hq₁, hval₁, hmax₁⟩ := hf v₁
    obtain ⟨t₂, hp₂, hq₂, hval₂, hmax₂⟩ := hf v₂
    rw [hEq] at hp₁ hq₁ hmax₁
    have h₁₂ : v₁.1 ≤ v₂.1 := hval₁ ▸ hmax₂ t₁ ⟨hp₁, hq₁⟩
    have h₂₁ : v₂.1 ≤ v₁.1 := hval₂ ▸ hmax₁ t₂ ⟨hp₂, hq₂⟩
    exact Subtype.ext (le_antisymm h₁₂ h₂₁)
  exact Set.countable_coe_iff.mp hinj.countable

lemma countable_localMinVal (Ψ : ℝ → ℝ) : {v : ℝ | IsLocalMinVal Ψ v}.Countable := by
  have hsub : {v : ℝ | IsLocalMinVal Ψ v} ⊆
      Neg.neg ⁻¹' {v : ℝ | IsLocalMaxVal (fun t => -Ψ t) v} := by
    rintro v ⟨t₀, a, b, hat, htb, hvt, hmin⟩
    exact ⟨t₀, a, b, hat, htb, by simp [hvt], fun t ht => neg_le_neg (hmin t ht)⟩
  exact ((countable_localMaxVal (fun t => -Ψ t)).preimage neg_injective).mono hsub

lemma countable_localExtremumVal (Ψ : ℝ → ℝ) :
    {v : ℝ | IsLocalMaxVal Ψ v ∨ IsLocalMinVal Ψ v}.Countable :=
  (countable_localMaxVal Ψ).union (countable_localMinVal Ψ)

lemma localMaxVal_of_reparam {Ψ T : ℝ → ℝ} {y₁ y₀ y₂ : ℝ}
    (hy₁ : y₁ < y₀) (hy₂ : y₀ < y₂) (hTcont : Continuous T)
    (hTmono : Monotone T ∨ Antitone T)
    (hle : ∀ y ∈ Icc y₁ y₂, Ψ (T y) ≤ Ψ (T y₀))
    (hlt₁ : Ψ (T y₁) < Ψ (T y₀)) (hlt₂ : Ψ (T y₂) < Ψ (T y₀)) :
    IsLocalMaxVal Ψ (Ψ (T y₀)) := by
  have hne₁ : T y₁ ≠ T y₀ := fun h => by rw [h] at hlt₁; exact lt_irrefl _ hlt₁
  have hne₂ : T y₂ ≠ T y₀ := fun h => by rw [h] at hlt₂; exact lt_irrefl _ hlt₂
  have hy₁₂ : y₁ ≤ y₂ := le_of_lt (lt_trans hy₁ hy₂)
  rcases hTmono with hmono | hanti
  · refine ⟨T y₀, T y₁, T y₂, lt_of_le_of_ne (hmono (le_of_lt hy₁)) hne₁,
      lt_of_le_of_ne (hmono (le_of_lt hy₂)) hne₂.symm, rfl, fun t ht => ?_⟩
    obtain ⟨y, hy, rfl⟩ :=
      intermediate_value_Icc hy₁₂ hTcont.continuousOn ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact hle y hy
  · refine ⟨T y₀, T y₂, T y₁, lt_of_le_of_ne (hanti (le_of_lt hy₂)) hne₂,
      lt_of_le_of_ne (hanti (le_of_lt hy₁)) hne₁.symm, rfl, fun t ht => ?_⟩
    obtain ⟨y, hy, rfl⟩ :=
      intermediate_value_Icc' hy₁₂ hTcont.continuousOn ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    exact hle y hy

lemma localMinVal_of_reparam {Ψ T : ℝ → ℝ} {y₁ y₀ y₂ : ℝ}
    (hy₁ : y₁ < y₀) (hy₂ : y₀ < y₂) (hTcont : Continuous T)
    (hTmono : Monotone T ∨ Antitone T)
    (hle : ∀ y ∈ Icc y₁ y₂, Ψ (T y₀) ≤ Ψ (T y))
    (hlt₁ : Ψ (T y₀) < Ψ (T y₁)) (hlt₂ : Ψ (T y₀) < Ψ (T y₂)) :
    IsLocalMinVal Ψ (Ψ (T y₀)) := by
  have h := localMaxVal_of_reparam (Ψ := fun t => -Ψ t) hy₁ hy₂ hTcont hTmono
    (fun y hy => neg_le_neg (hle y hy)) (neg_lt_neg hlt₁) (neg_lt_neg hlt₂)
  rcases h with ⟨t₀, a, b, hat, htb, hvt, hmax⟩
  exact ⟨t₀, a, b, hat, htb, neg_inj.mp hvt, fun t ht => neg_le_neg_iff.mp (hmax t ht)⟩

lemma not_countable_Icc_of_lt {c d : ℝ} (hcd : c < d) : ¬ (Icc c d).Countable := by
  intro hc
  have hle : Cardinal.mk (Icc c d) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Icc_real hcd] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

lemma false_of_continuousOn_countable {F : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hFcont : ContinuousOn F (Icc a b)) (hFab : F a ≠ F b)
    (hS : S.Countable) (himg : ∀ x ∈ Icc a b, F x ∈ S) : False := by
  have himg' : F '' Icc a b ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact himg x hx
  rcases lt_or_gt_of_ne hFab with hlt | hgt
  · exact not_countable_Icc_of_lt hlt
      (hS.mono ((intermediate_value_Icc hab hFcont).trans himg'))
  · exact not_countable_Icc_of_lt hgt
      (hS.mono ((intermediate_value_Icc' hab hFcont).trans himg'))

lemma monotone_slice {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwderiv : ∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x, z)) y) (x : ℝ) :
    Continuous (fun z : ℝ => w (x, z)) ∧ Monotone (fun z : ℝ => w (x, z)) := by
  have hcd : ContDiff ℝ 1 (fun z : ℝ => w (x, z)) :=
    hw.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨hcd.continuous, monotone_of_deriv_nonneg (hcd.differentiable one_ne_zero) (hwderiv x)⟩

lemma reparam_props {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwderiv : ∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x, z)) y) (x c : ℝ) :
    Continuous (fun z : ℝ => w (x, z) / c) ∧
      (Monotone (fun z : ℝ => w (x, z) / c) ∨ Antitone (fun z : ℝ => w (x, z) / c)) := by
  obtain ⟨hcont, hmono⟩ := monotone_slice hw hwderiv x
  refine ⟨hcont.div_const c, ?_⟩
  rcases le_total 0 c with hc | hc
  · left
    exact fun z₁ z₂ h => div_le_div_of_nonneg_right (hmono h) hc
  · right
    intro z₁ z₂ h
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (hmono h) (inv_nonpos.mpr hc)

/-! ### Part 2: Explicit counterexample `sin (x + y) * sin (x - y)` -/

lemma sin_add_mul_sin_sub (x y : ℝ) :
    Real.sin (x + y) * Real.sin (x - y) = Real.sin x ^ 2 - Real.sin y ^ 2 := by
  rw [Real.sin_add, Real.sin_sub]
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  nlinarith

lemma part2 :
    ¬ ∃ (Ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (u : ℝ → ℝ),
      ContDiff ℝ 1 w ∧
      ContDiff ℝ 1 u ∧
      StrictMono u ∧
      (∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x, z)) y) ∧
      (∀ x y : ℝ, u x ≠ 0 →
        u (Real.sin (x + y) * Real.sin (x - y)) = u x * Ψ (w (x, y) / u x)) := by
  rintro ⟨Ψ, w, u, hw, hu, huMono, hwderiv, heq⟩
  have huCont : Continuous u := hu.continuous
  have hΨeq : ∀ x y : ℝ, u x ≠ 0 →
      Ψ (w (x, y) / u x) = u (Real.sin x ^ 2 - Real.sin y ^ 2) / u x := by
    intro x y hux
    have h := heq x y hux
    rw [sin_add_mul_sin_sub] at h
    rw [h, mul_div_cancel_left₀ _ hux]
  by_cases hu0 : u 0 = 0
  · have hupos : ∀ x : ℝ, 0 < x → 0 < u x := fun x hx => hu0 ▸ huMono hx
    let G : ℝ → ℝ := fun x => u (-(Real.cos x ^ 2)) / u x
    have hab : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hGcont : ContinuousOn G (Icc (Real.pi / 4) (Real.pi / 2)) := by
      refine ContinuousOn.div ?_ huCont.continuousOn ?_
      · exact (huCont.comp ((Real.continuous_cos.pow 2).neg)).continuousOn
      · intro x hx
        exact ne_of_gt (hupos x (lt_of_lt_of_le (by positivity) hx.1))
    have hGne : G (Real.pi / 4) ≠ G (Real.pi / 2) := by
      have hpos4 : 0 < u (Real.pi / 4) := hupos _ (by positivity)
      have hG2 : G (Real.pi / 2) = 0 := by
        simp [G, Real.cos_pi_div_two, hu0]
      have hneg4 : -(Real.cos (Real.pi / 4) ^ 2) < 0 := by
        rw [Real.cos_pi_div_four]
        norm_num
      have hG4 : G (Real.pi / 4) < 0 :=
        div_neg_of_neg_of_pos (hu0 ▸ huMono hneg4) hpos4
      linarith
    have hGmem : ∀ x ∈ Icc (Real.pi / 4) (Real.pi / 2),
        G x ∈ {v : ℝ | IsLocalMinVal Ψ v} := by
      intro x hx
      have huxpos : 0 < u x := hupos x (lt_of_lt_of_le (by positivity) hx.1)
      have hux : u x ≠ 0 := ne_of_gt huxpos
      obtain ⟨hTcont, hTmono⟩ := reparam_props hw hwderiv x (u x)
      have hval : Ψ (w (x, Real.pi / 2) / u x) = G x := by
        rw [hΨeq x (Real.pi / 2) hux, Real.sin_pi_div_two]
        have hsc : Real.sin x ^ 2 - 1 ^ 2 = -(Real.cos x ^ 2) := by
          linarith [Real.sin_sq_add_cos_sq x]
        rw [hsc]
      rw [← hval]
      refine localMinVal_of_reparam (y₁ := 0) (y₀ := Real.pi / 2) (y₂ := Real.pi)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hTcont hTmono ?_ ?_ ?_
      · intro y _
        rw [hΨeq x (Real.pi / 2) hux, hΨeq x y hux]
        refine div_le_div_of_nonneg_right (huMono.monotone ?_) (le_of_lt huxpos)
        rw [Real.sin_pi_div_two]
        have hsy : Real.sin y ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq y]
        linarith
      · rw [hΨeq x (Real.pi / 2) hux, hΨeq x 0 hux, Real.sin_pi_div_two, Real.sin_zero]
        exact div_lt_div_of_pos_right (huMono (by linarith)) huxpos
      · rw [hΨeq x (Real.pi / 2) hux, hΨeq x Real.pi hux, Real.sin_pi_div_two, Real.sin_pi]
        exact div_lt_div_of_pos_right (huMono (by linarith)) huxpos
    exact false_of_continuousOn_countable hab hGcont hGne (countable_localMinVal Ψ) hGmem
  · have hev : ∀ᶠ x in nhds (0 : ℝ), u x ≠ 0 := huCont.continuousAt.eventually_ne hu0
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    let b : ℝ := min (ε / 2) (1 / 2)
    have hbpos : 0 < b := lt_min (half_pos hεpos) (by norm_num)
    have hble1 : b ≤ 1 / 2 := min_le_right _ _
    have hbltε : b < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
    have hne : ∀ x ∈ Icc (0 : ℝ) b, u x ≠ 0 := by
      intro x hx
      apply hε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt hx.2 hbltε
    let F : ℝ → ℝ := fun x => u (Real.sin x ^ 2) / u x
    have hFcont : ContinuousOn F (Icc 0 b) :=
      (huCont.comp (Real.continuous_sin.pow 2)).continuousOn.div huCont.continuousOn hne
    have hFne : F 0 ≠ F b := by
      have hF0 : F 0 = 1 := by simp [F, Real.sin_zero, div_self hu0]
      have hsinb : Real.sin b ^ 2 < b := by
        have habs : |Real.sin b| ≤ b := by
          simpa [abs_of_pos hbpos] using (Real.abs_sin_le_abs (x := b))
        have hsq : Real.sin b ^ 2 ≤ b ^ 2 := by
          rw [← sq_abs (Real.sin b)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        nlinarith
      have hlt : u (Real.sin b ^ 2) < u b := huMono hsinb
      have hub : u b ≠ 0 := hne b ⟨le_of_lt hbpos, le_rfl⟩
      intro heqF
      rw [hF0] at heqF
      have : u (Real.sin b ^ 2) = u b := by
        have h1 := congrArg (fun z => z * u b) heqF
        simp [F, div_mul_cancel₀ _ hub] at h1
        exact h1.symm
      linarith
    have hFmem : ∀ x ∈ Icc (0 : ℝ) b,
        F x ∈ {v : ℝ | IsLocalMaxVal Ψ v ∨ IsLocalMinVal Ψ v} := by
      intro x hx
      have hux : u x ≠ 0 := hne x hx
      obtain ⟨hTcont, hTmono⟩ := reparam_props hw hwderiv x (u x)
      have hval : Ψ (w (x, 0) / u x) = F x := by
        rw [hΨeq x 0 hux, Real.sin_zero]
        simp [F]
      rw [← hval]
      rcases lt_or_gt_of_ne hux with hneg | hpos
      · right
        refine localMinVal_of_reparam (y₁ := -(Real.pi / 2)) (y₀ := 0) (y₂ := Real.pi / 2)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hTcont hTmono ?_ ?_ ?_
        · intro y _
          rw [hΨeq x 0 hux, hΨeq x y hux, Real.sin_zero]
          simp only [div_eq_mul_inv]
          refine mul_le_mul_of_nonpos_right (huMono.monotone ?_) (inv_nonpos.mpr (le_of_lt hneg))
          nlinarith [sq_nonneg (Real.sin y)]
        · rw [hΨeq x 0 hux, hΨeq x (-(Real.pi / 2)) hux, Real.sin_zero, Real.sin_neg,
            Real.sin_pi_div_two]
          simp only [div_eq_mul_inv]
          exact mul_lt_mul_of_neg_right (huMono (by norm_num)) (inv_neg''.mpr hneg)
        · rw [hΨeq x 0 hux, hΨeq x (Real.pi / 2) hux, Real.sin_zero, Real.sin_pi_div_two]
          simp only [div_eq_mul_inv]
          exact mul_lt_mul_of_neg_right (huMono (by norm_num)) (inv_neg''.mpr hneg)
      · left
        refine localMaxVal_of_reparam (y₁ := -(Real.pi / 2)) (y₀ := 0) (y₂ := Real.pi / 2)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hTcont hTmono ?_ ?_ ?_
        · intro y _
          rw [hΨeq x 0 hux, hΨeq x y hux, Real.sin_zero]
          refine div_le_div_of_nonneg_right (huMono.monotone ?_) (le_of_lt hpos)
          nlinarith [sq_nonneg (Real.sin y)]
        · rw [hΨeq x 0 hux, hΨeq x (-(Real.pi / 2)) hux, Real.sin_zero, Real.sin_neg,
            Real.sin_pi_div_two]
          exact div_lt_div_of_pos_right (huMono (by norm_num)) hpos
        · rw [hΨeq x 0 hux, hΨeq x (Real.pi / 2) hux, Real.sin_zero, Real.sin_pi_div_two]
          exact div_lt_div_of_pos_right (huMono (by norm_num)) hpos
    exact false_of_continuousOn_countable (le_of_lt hbpos) hFcont hFne
      (countable_localExtremumVal Ψ) hFmem

/-! ### Part 1: Universal real-analytic counterexample `f(x, y) = y * sin y` -/

lemma part1 :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f ∧
      ¬ ∃ (Ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (u : ℝ → ℝ),
        ContDiff ℝ 1 w ∧
        ContDiff ℝ 1 u ∧
        (∃ x₁ x₂ : ℝ, u x₁ ≠ u x₂) ∧
        (∀ x : ℝ, 0 ≤ deriv u x) ∧
        (∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x, z)) y) ∧
        (∀ x y : ℝ, u x ≠ 0 → u (f (x, y)) = u x * Ψ (w (x, y) / u x)) := by
  let g : ℝ → ℝ := fun y => y * Real.sin y
  refine ⟨fun p => g p.2, contDiff_snd.mul (Real.contDiff_sin.comp contDiff_snd), ?_⟩
  rintro ⟨Ψ, w, u, hw, hu, ⟨x₁, x₂, hxne⟩, huderiv, hwderiv, heq⟩
  have huCont : Continuous u := hu.continuous
  have hgCont : Continuous g := continuous_id.mul Real.continuous_sin
  have huMono : Monotone u := monotone_of_deriv_nonneg (hu.differentiable one_ne_zero) huderiv
  have hab : ∃ a b : ℝ, a < b ∧ u a < u b := by
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exact ⟨x₁, x₂, hlt, lt_of_le_of_ne (huMono (le_of_lt hlt)) hxne⟩
    · exact absurd rfl hxne
    · exact ⟨x₂, x₁, hgt, lt_of_le_of_ne (huMono (le_of_lt hgt)) hxne.symm⟩
  obtain ⟨a, b, hablt, huab⟩ := hab
  have hΨeq : ∀ x y : ℝ, u x ≠ 0 → Ψ (w (x, y) / u x) = u (g y) / u x := by
    intro x y hux
    rw [heq x y hux, mul_div_cancel_left₀ _ hux]
  let N : ℕ := ⌈|a| + |b| + 2⌉₊ + 1
  have hN : |a| + |b| + 2 < (N : ℝ) := by
    have h1 : |a| + |b| + 2 ≤ (⌈|a| + |b| + 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (⌈|a| + |b| + 2⌉₊ : ℝ) + 1 := by simp [N]
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hNpos : 2 < (N : ℝ) := by linarith [abs_nonneg a, abs_nonneg b]
  let ym1 : ℝ := -(Real.pi / 2) + (N : ℝ) * (2 * Real.pi)
  let yp1 : ℝ := Real.pi / 2 + (N : ℝ) * (2 * Real.pi)
  let ym2 : ℝ := -(Real.pi / 2) + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let yp2 : ℝ := Real.pi / 2 + ((N + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hord1 : ym1 < yp1 := by dsimp only [ym1, yp1]; linarith
  have hord2 : yp1 < ym2 := by dsimp only [yp1, ym2]; push_cast; linarith
  have hord3 : ym2 < yp2 := by dsimp only [ym2, yp2]; linarith
  have hgym1 : g ym1 < a := by
    have hsin : Real.sin ym1 = -1 := by
      dsimp only [ym1]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hval : g ym1 = -ym1 := by simp [g, hsin]
    have ha : -|a| ≤ a := neg_abs_le a
    have hb : 0 ≤ |b| := abs_nonneg b
    dsimp only [ym1] at hval
    nlinarith
  have hgyp1 : b < g yp1 := by
    have hsin : Real.sin yp1 = 1 := by
      dsimp only [yp1]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hval : g yp1 = yp1 := by simp [g, hsin]
    have ha : 0 ≤ |a| := abs_nonneg a
    have hb : b ≤ |b| := le_abs_self b
    dsimp only [yp1] at hval
    nlinarith
  have hgym2 : g ym2 < a := by
    have hsin : Real.sin ym2 = -1 := by
      dsimp only [ym2]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hval : g ym2 = -ym2 := by simp [g, hsin]
    have ha : -|a| ≤ a := neg_abs_le a
    have hb : 0 ≤ |b| := abs_nonneg b
    rw [hval]
    dsimp only [ym2]
    push_cast
    nlinarith
  have hgyp2 : b < g yp2 := by
    have hsin : Real.sin yp2 = 1 := by
      dsimp only [yp2]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hval : g yp2 = yp2 := by simp [g, hsin]
    have ha : 0 ≤ |a| := abs_nonneg a
    have hb : b ≤ |b| := le_abs_self b
    rw [hval]
    dsimp only [yp2]
    push_cast
    nlinarith
  by_cases hub : 0 < u b
  · have hmaxlt : max (u a) 0 < u b := max_lt huab hub
    have hvmem : (max (u a) 0 + u b) / 2 ∈ Icc (u a) (u b) := by
      constructor
      · linarith [le_max_left (u a) 0]
      · linarith
    obtain ⟨c, hcIcc, huc⟩ := intermediate_value_Icc (le_of_lt hablt) huCont.continuousOn hvmem
    have hucpos : 0 < u c := by linarith [le_max_right (u a) 0, huc]
    have hucb : u c < u b := by linarith [huc]
    obtain ⟨y₀, hy₀Icc, hy₀max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (le_of_lt (lt_trans hord1 hord2))) hgCont.continuousOn
    have hgy₀_ge : g yp1 ≤ g y₀ := hy₀max ⟨le_of_lt hord1, le_of_lt hord2⟩
    have hby₀ : b < g y₀ := lt_of_lt_of_le hgyp1 hgy₀_ge
    have hy₀_gt : ym1 < y₀ := lt_of_le_of_ne hy₀Icc.1 (fun h => by rw [← h] at hby₀; linarith)
    have hy₀_lt : y₀ < ym2 := lt_of_le_of_ne hy₀Icc.2 (fun h => by rw [h] at hby₀; linarith)
    have hugy₀pos : 0 < u (g y₀) := lt_of_lt_of_le hub (huMono (le_of_lt hby₀))
    have hult₁ : u (g ym1) < u (g y₀) :=
      lt_of_le_of_lt (huMono (le_of_lt hgym1)) (lt_of_lt_of_le huab (huMono (le_of_lt hby₀)))
    have hult₂ : u (g ym2) < u (g y₀) :=
      lt_of_le_of_lt (huMono (le_of_lt hgym2)) (lt_of_lt_of_le huab (huMono (le_of_lt hby₀)))
    let F : ℝ → ℝ := fun x => u (g y₀) / u x
    have hne : ∀ x ∈ Icc c b, u x ≠ 0 := fun x hx =>
      ne_of_gt (lt_of_lt_of_le hucpos (huMono hx.1))
    have hFcont : ContinuousOn F (Icc c b) :=
      continuousOn_const.div huCont.continuousOn hne
    have hFne : F c ≠ F b := by
      intro hEq
      have h1 : u (g y₀) * u b = u (g y₀) * u c := by
        have := (div_eq_div_iff (ne_of_gt hucpos) (ne_of_gt hub)).mp hEq
        linarith
      have hcb : u b = u c := mul_left_cancel₀ (ne_of_gt hugy₀pos) h1
      linarith
    have hFmem : ∀ x ∈ Icc c b, F x ∈ {v : ℝ | IsLocalMaxVal Ψ v} := by
      intro x hx
      have huxpos : 0 < u x := lt_of_lt_of_le hucpos (huMono hx.1)
      have hux : u x ≠ 0 := ne_of_gt huxpos
      obtain ⟨hTcont, hTmono⟩ := reparam_props hw hwderiv x (u x)
      dsimp only [F]
      rw [← hΨeq x y₀ hux]
      refine localMaxVal_of_reparam (T := fun z => w (x, z) / u x) hy₀_gt hy₀_lt hTcont hTmono ?_ ?_ ?_
      · intro y hy
        rw [hΨeq x y hux, hΨeq x y₀ hux]
        exact div_le_div_of_nonneg_right (huMono (hy₀max hy)) (le_of_lt huxpos)
      · rw [hΨeq x ym1 hux, hΨeq x y₀ hux]
        exact div_lt_div_of_pos_right hult₁ huxpos
      · rw [hΨeq x ym2 hux, hΨeq x y₀ hux]
        exact div_lt_div_of_pos_right hult₂ huxpos
    exact false_of_continuousOn_countable hcIcc.2 hFcont hFne (countable_localMaxVal Ψ) hFmem
  · have hub' : u b ≤ 0 := le_of_not_gt hub
    have huaneg : u a < 0 := lt_of_lt_of_le huab hub'
    have hvmem : (u a + u b) / 2 ∈ Icc (u a) (u b) := ⟨by linarith, by linarith⟩
    obtain ⟨d, hdIcc, hud⟩ := intermediate_value_Icc (le_of_lt hablt) huCont.continuousOn hvmem
    have hudneg : u d < 0 := by linarith [hud]
    have huad : u a < u d := by linarith [hud]
    obtain ⟨y₀, hy₀Icc, hy₀min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (le_of_lt (lt_trans hord2 hord3))) hgCont.continuousOn
    have hgy₀_le : g y₀ ≤ g ym2 := hy₀min ⟨le_of_lt hord2, le_of_lt hord3⟩
    have hy₀a : g y₀ < a := lt_of_le_of_lt hgy₀_le hgym2
    have hy₀_gt : yp1 < y₀ := lt_of_le_of_ne hy₀Icc.1 (fun h => by rw [← h] at hy₀a; linarith)
    have hy₀_lt : y₀ < yp2 := lt_of_le_of_ne hy₀Icc.2 (fun h => by rw [h] at hy₀a; linarith)
    have hugy₀neg : u (g y₀) < 0 := lt_of_le_of_lt (huMono (le_of_lt hy₀a)) huaneg
    have hult₁ : u (g y₀) < u (g yp1) :=
      lt_of_le_of_lt (huMono (le_of_lt hy₀a)) (lt_of_lt_of_le huab (huMono (le_of_lt hgyp1)))
    have hult₂ : u (g y₀) < u (g yp2) :=
      lt_of_le_of_lt (huMono (le_of_lt hy₀a)) (lt_of_lt_of_le huab (huMono (le_of_lt hgyp2)))
    let F : ℝ → ℝ := fun x => u (g y₀) / u x
    have hne : ∀ x ∈ Icc a d, u x ≠ 0 := fun x hx =>
      ne_of_lt (lt_of_le_of_lt (huMono hx.2) hudneg)
    have hFcont : ContinuousOn F (Icc a d) :=
      continuousOn_const.div huCont.continuousOn hne
    have hFne : F a ≠ F d := by
      intro hEq
      have h1 : u (g y₀) * u d = u (g y₀) * u a := by
        have := (div_eq_div_iff (ne_of_lt huaneg) (ne_of_lt hudneg)).mp hEq
        linarith
      have hda : u d = u a := mul_left_cancel₀ (ne_of_lt hugy₀neg) h1
      linarith
    have hFmem : ∀ x ∈ Icc a d, F x ∈ {v : ℝ | IsLocalMaxVal Ψ v} := by
      intro x hx
      have huxneg : u x < 0 := lt_of_le_of_lt (huMono hx.2) hudneg
      have hux : u x ≠ 0 := ne_of_lt huxneg
      obtain ⟨hTcont, hTmono⟩ := reparam_props hw hwderiv x (u x)
      dsimp only [F]
      rw [← hΨeq x y₀ hux]
      refine localMaxVal_of_reparam (T := fun z => w (x, z) / u x) hy₀_gt hy₀_lt hTcont hTmono ?_ ?_ ?_
      · intro y hy
        rw [hΨeq x y hux, hΨeq x y₀ hux]
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right (huMono (hy₀min hy)) (inv_nonpos.mpr (le_of_lt huxneg))
      · rw [hΨeq x yp1 hux, hΨeq x y₀ hux]
        simp only [div_eq_mul_inv]
        exact mul_lt_mul_of_neg_right hult₁ (inv_neg''.mpr huxneg)
      · rw [hΨeq x yp2 hux, hΨeq x y₀ hux]
        simp only [div_eq_mul_inv]
        exact mul_lt_mul_of_neg_right hult₂ (inv_neg''.mpr huxneg)
    exact false_of_continuousOn_countable hdIcc.1 hFcont hFne (countable_localMaxVal Ψ) hFmem

end MO47778C2

theorem OMA.solution : type_of% @OMA.S_mo_47778_c2.main :=
  ⟨MO47778C2.part1, MO47778C2.part2⟩
