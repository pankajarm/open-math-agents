import OMAStatements.S_mo_157538
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.x212w7_gauss1 (y : ℝ) (t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ, Real.exp (-(1 / (4 * t)) * (x - y) ^ 2) = Real.sqrt (4 * Real.pi * t) := by
  rw [integral_sub_right_eq_self (fun x => Real.exp (-(1 / (4 * t)) * x ^ 2)) y,
    integral_gaussian]
  congr 1; field_simp

theorem OMA.x212w7_rpow_cancel (a : ℝ) (ha : 0 < a) (n : ℕ) :
    a ^ (-(n : ℝ) / 2) * Real.sqrt a ^ n = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
  have : -(n : ℝ) / 2 + 1 / 2 * n = 0 := by ring
  rw [this, Real.rpow_zero]

theorem OMA.x212w7_part1 (n : ℕ) (y₀ : Fin n → ℝ) (d t₀ : ℝ) (ht : 0 < t₀) :
    OMA.S_mo_157538.planeGaussianFunctional n y₀ d t₀ = Real.exp (-d ^ 2 / (4 * t₀)) := by
  unfold OMA.S_mo_157538.planeGaussianFunctional
  have hfun : ∀ x : Fin n → ℝ, Real.exp (-((∑ i : Fin n, (x i - y₀ i) ^ 2) + d ^ 2) / (4 * t₀)) =
      Real.exp (-d ^ 2 / (4 * t₀)) *
        ∏ i, (fun (i : Fin n) (v : ℝ) => Real.exp (-(1 / (4 * t₀)) * (v - y₀ i) ^ 2)) i (x i) := by
    intro x
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [← Finset.mul_sum]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin n) (v : ℝ) => Real.exp (-(1 / (4 * t₀)) * (v - y₀ i) ^ 2))]
  simp_rw [OMA.x212w7_gauss1 _ _ ht]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_left_comm, OMA.x212w7_rpow_cancel _ (by positivity), mul_one]

theorem OMA.x212w7_part2 (n : ℕ) : OMA.S_mo_157538.planeEntropy n = 1 := by
  unfold OMA.S_mo_157538.planeEntropy
  have hval : ∀ p : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀},
      OMA.S_mo_157538.planeGaussianFunctional n p.1 p.2.1 p.2.2.1 =
        Real.exp (-p.2.1 ^ 2 / (4 * p.2.2.1)) := fun p => OMA.x212w7_part1 _ _ _ _ p.2.2.2
  simp_rw [hval]
  have hle : ∀ p : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀},
      Real.exp (-p.2.1 ^ 2 / (4 * p.2.2.1)) ≤ 1 := by
    intro p
    rw [Real.exp_le_one_iff]
    have := p.2.2.2
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg p.2.1]
    · linarith
  have p0 : (Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀} := (0, 0, ⟨1, one_pos⟩)
  have : Nonempty ((Fin n → ℝ) × ℝ × {t₀ : ℝ // 0 < t₀}) := ⟨p0⟩
  refine le_antisymm (ciSup_le hle) ?_
  refine le_ciSup_of_le ⟨1, ?_⟩ ((0 : Fin n → ℝ), (0 : ℝ), (⟨1, one_pos⟩ : {t₀ : ℝ // 0 < t₀})) ?_
  · rintro _ ⟨p, rfl⟩; exact hle p
  · simp

theorem OMA.x212w7_part3 (n : ℕ) (μ : Measure (Fin (n + 1) → ℝ))
    (s : ℝ) (x₀ : Fin (n + 1) → ℝ) (t₀ : ℝ) (hs : 0 < s) (ht : 0 < t₀) :
    OMA.S_mo_157538.gaussianFunctional n (OMA.S_mo_157538.dilateMeasure n s μ)
        (fun i => s * x₀ i) (s ^ 2 * t₀) =
      OMA.S_mo_157538.gaussianFunctional n μ x₀ t₀ := by
  unfold OMA.S_mo_157538.gaussianFunctional OMA.S_mo_157538.dilateMeasure
  have hmeas : Measurable (fun (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) => s * x i) :=
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)).measurable
  rw [integral_smul_measure, integral_map hmeas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hint : ∀ x : Fin (n + 1) → ℝ,
      Real.exp (-(∑ i : Fin (n + 1), (s * x i - s * x₀ i) ^ 2) / (4 * (s ^ 2 * t₀))) =
        Real.exp (-(∑ i : Fin (n + 1), (x i - x₀ i) ^ 2) / (4 * t₀)) := by
    intro x
    congr 1
    have : ∑ i : Fin (n + 1), (s * x i - s * x₀ i) ^ 2 = s ^ 2 * ∑ i : Fin (n + 1), (x i - x₀ i) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext i; ring
    rw [this]
    field_simp
  simp_rw [hint]
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc]
  congr 1
  have h1 : 4 * Real.pi * (s ^ 2 * t₀) = s ^ 2 * (4 * Real.pi * t₀) := by ring
  rw [h1, Real.mul_rpow (by positivity) (by positivity), mul_comm, ← mul_assoc]
  have h2 : s ^ n * (s ^ 2) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (s) 2, ← Real.rpow_mul hs.le,
      ← Real.rpow_add hs]
    have : (n : ℝ) + ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  rw [h2, one_mul]

theorem OMA.x212w7_part4 (n : ℕ) (A : (Fin (n + 1) → ℝ) → ℝ) (hA : ∀ x, 0 ≤ A x)
    (h : ∃ (R δ C : ℝ), 0 < R ∧ 0 < δ ∧ 0 ≤ C ∧
        ∀ (t : ℝ), -δ < t → t < 0 →
          ∀ x : Fin (n + 1) → ℝ,
            (∑ i : Fin (n + 1), (Real.sqrt (-t) * x i) ^ 2) < R ^ 2 →
            (Real.sqrt (-t))⁻¹ * A x ≤ C) (x : Fin (n + 1) → ℝ) : A x = 0 := by
  obtain ⟨R, δ, C, hR, hδ, hC, hb⟩ := h
  by_contra hne
  have ha : 0 < A x := lt_of_le_of_ne (hA x) (Ne.symm hne)
  set S := ∑ i : Fin (n + 1), x i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  set ε := min δ (min (R ^ 2 / (S + 1)) ((A x / (C + 1)) ^ 2)) / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]; apply half_pos
    refine lt_min hδ (lt_min (by positivity) (by positivity))
  have hεm : ε < min δ (min (R ^ 2 / (S + 1)) ((A x / (C + 1)) ^ 2)) := by
    rw [hε]; linarith
  have hε1 : ε < δ := lt_of_lt_of_le hεm (min_le_left _ _)
  have hε2 : ε < R ^ 2 / (S + 1) :=
    lt_of_lt_of_le hεm ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < (A x / (C + 1)) ^ 2 :=
    lt_of_lt_of_le hεm ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : Real.sqrt ε < A x / (C + 1) := by
    rw [Real.sqrt_lt' (by positivity)]; exact hε3
  have hsq0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have key := hb (-ε) (by linarith) (by linarith) x (by
    rw [neg_neg]
    have : ∑ i : Fin (n + 1), (Real.sqrt ε * x i) ^ 2 = ε * S := by
      rw [hS, Finset.mul_sum]; congr 1; funext i; rw [mul_pow, Real.sq_sqrt hε0.le]
    rw [this]
    rw [lt_div_iff₀ (by positivity)] at hε2
    nlinarith)
  rw [neg_neg, inv_mul_le_iff₀ hsq0] at key
  rw [lt_div_iff₀ (by positivity)] at hsq
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_157538.main :=
  ⟨fun n y₀ d t₀ ht => OMA.x212w7_part1 n y₀ d t₀ ht, OMA.x212w7_part2,
    fun n μ s x₀ t₀ hs ht => OMA.x212w7_part3 n μ s x₀ t₀ hs ht,
    fun n A hA h x => OMA.x212w7_part4 n A hA h x⟩
