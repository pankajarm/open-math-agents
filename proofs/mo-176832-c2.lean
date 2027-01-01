import OMAStatements.S_mo_176832_c2
import Mathlib

namespace W4a176832

open MeasureTheory OMA.S_mo_176832_c2 Topology

instance : ContinuousInv SU2 where
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    change Continuous fun g : SU2 => star g.1
    exact continuous_star.comp continuous_subtype_val

instance : IsTopologicalGroup SU2 where

theorem entry_le (g : SU2) (i j : Fin 2) : ‖g.1 i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1 i j

instance : CompactSpace SU2 := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin 2) (Fin 2) ℂ))) hc ?_ ?_
  · have : ((Matrix.specialUnitaryGroup (Fin 2) ℂ : Submonoid _) : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp only [SetLike.mem_coe, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      rfl
    rw [this]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  · intro A hA i _ j _
    simpa using entry_le ⟨A, hA⟩ i j

/-- The one-parameter subgroups, `w = 1` and `w = i`. -/
noncomputable def U (w : ℂ) (hw : w * star w = 1) (θ : ℝ) : SU2 :=
  ⟨!![(Real.cos θ : ℂ), w * Real.sin θ; -(star w) * Real.sin θ, (Real.cos θ : ℂ)], by
    have hcs : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, this, Complex.ofReal_one]
    have hw' : w * (starRingEnd ℂ) w = 1 := hw
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
      · linear_combination hcs + (Real.sin θ : ℂ) * Real.sin θ * hw'
      · ring
      · ring
      · linear_combination hcs + (Real.sin θ : ℂ) * Real.sin θ * hw'
    · rw [Matrix.det_fin_two_of]
      change _ - _ * (-(starRingEnd ℂ) w * _) = _
      linear_combination hcs + (Real.sin θ : ℂ) * Real.sin θ * hw'⟩

/-- The translated test function in the four matrix entries. -/
noncomputable def G (k : ℕ) (w : ℂ) (θ : ℝ) (a b c d : ℂ) : ℂ :=
  (Real.cos θ * a + w * Real.sin θ * c) ^ (k + 1) * (Real.cos θ * d - star w * Real.sin θ * b) ^ k *
    (Real.cos θ * b + w * Real.sin θ * d)

/-- Its derivative in `θ`. -/
noncomputable def G' (k : ℕ) (w : ℂ) (θ : ℝ) (a b c d : ℂ) : ℂ :=
  (((k + 1 : ℕ) : ℂ) * (Real.cos θ * a + w * Real.sin θ * c) ^ k * (-Real.sin θ * a + w * Real.cos θ * c) *
    (Real.cos θ * d - star w * Real.sin θ * b) ^ k +
    (Real.cos θ * a + w * Real.sin θ * c) ^ (k + 1) *
      ((k : ℂ) * (Real.cos θ * d - star w * Real.sin θ * b) ^ (k - 1) *
        (-Real.sin θ * d - star w * Real.cos θ * b))) *
    (Real.cos θ * b + w * Real.sin θ * d) +
  (Real.cos θ * a + w * Real.sin θ * c) ^ (k + 1) * (Real.cos θ * d - star w * Real.sin θ * b) ^ k *
    (-Real.sin θ * b + w * Real.cos θ * d)

noncomputable def F (k : ℕ) (w : ℂ) (θ : ℝ) (g : SU2) : ℂ :=
  G k w θ (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1)

noncomputable def F' (k : ℕ) (w : ℂ) (θ : ℝ) (g : SU2) : ℂ :=
  G' k w θ (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1)

theorem hasDeriv_G (k : ℕ) (w a b c d : ℂ) (θ : ℝ) :
    HasDerivAt (fun t => G k w t a b c d) (G' k w θ a b c d) θ := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-Real.sin θ : ℂ) θ := by
    simpa using (Real.hasDerivAt_cos θ).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have h1 := (hc.mul_const a).fun_add ((hs.const_mul w).mul_const c)
  have h2 := (hc.mul_const d).fun_sub ((hs.const_mul (star w)).mul_const b)
  have h3 := (hc.mul_const b).fun_add ((hs.const_mul w).mul_const d)
  have := ((h1.fun_pow (k + 1)).fun_mul (h2.fun_pow k)).fun_mul h3
  rw [Nat.add_sub_cancel] at this
  exact this

theorem hasDeriv_F (k : ℕ) (w : ℂ) (g : SU2) (θ : ℝ) : HasDerivAt (fun t => F k w t g) (F' k w θ g) θ :=
  hasDeriv_G k w _ _ _ _ θ

theorem cont_entry (i j : Fin 2) : Continuous fun g : SU2 => g.1 i j :=
  (continuous_apply_apply i j).comp continuous_subtype_val

theorem cont_G (k : ℕ) (w : ℂ) (θ : ℝ) :
    Continuous fun z : ℂ × ℂ × ℂ × ℂ => G k w θ z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold G; fun_prop

theorem cont_G' (k : ℕ) (w : ℂ) :
    Continuous fun z : ℝ × ℂ × ℂ × ℂ × ℂ => G' k w z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  unfold G'; fun_prop

theorem cont_F (k : ℕ) (w : ℂ) (θ : ℝ) : Continuous (F k w θ) := by
  have := (cont_G k w θ).comp
    ((cont_entry 0 0).prodMk ((cont_entry 0 1).prodMk ((cont_entry 1 0).prodMk (cont_entry 1 1))))
  exact this.congr fun _ => rfl

theorem cont_F' (k : ℕ) (w : ℂ) : Continuous fun p : ℝ × SU2 => F' k w p.1 p.2 := by
  have h (i j : Fin 2) : Continuous fun p : ℝ × SU2 => p.2.1 i j := (cont_entry i j).comp continuous_snd
  have := (cont_G' k w).comp
    (continuous_fst.prodMk ((h 0 0).prodMk ((h 0 1).prodMk ((h 1 0).prodMk (h 1 1)))))
  exact this.congr fun _ => rfl

variable [MeasurableSpace SU2] [BorelSpace SU2]

theorem integrable_cont (μ : Measure SU2) [IsProbabilityMeasure μ] {f : SU2 → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem F_eq (k : ℕ) (w : ℂ) (hw : w * star w = 1) (θ : ℝ) (g : SU2) :
    F k w θ g = F k w 0 (U w hw θ * g) := by
  have e (i j : Fin 2) : (U w hw θ * g).1 i j = (U w hw θ).1 i 0 * g.1 0 j + (U w hw θ).1 i 1 * g.1 1 j := by
    change ((U w hw θ).1 * g.1) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have u00 : (U w hw θ).1 0 0 = Real.cos θ := rfl
  have u01 : (U w hw θ).1 0 1 = w * Real.sin θ := rfl
  have u10 : (U w hw θ).1 1 0 = -(star w) * Real.sin θ := rfl
  have u11 : (U w hw θ).1 1 1 = Real.cos θ := rfl
  unfold F
  rw [e 0 0, e 0 1, e 1 0, e 1 1, u00, u01, u10, u11]
  unfold G
  simp only [Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
    one_mul, add_zero, sub_zero]
  ring

theorem integral_F' (μ : Measure SU2) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (k : ℕ) (w : ℂ)
    (hw : w * star w = 1) : ∫ g, F' k w 0 g ∂μ = 0 := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_univ (X := SU2))).exists_bound_of_continuousOn
    (cont_F' k w).continuousOn
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F k w) (F' := F' k w)
    (x₀ := (0 : ℝ)) (s := Set.Icc (-1) 1) (bound := fun _ => B) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun θ => (integrable_cont μ (cont_F k w θ)).aestronglyMeasurable)
    (integrable_cont μ (cont_F k w 0))
    (integrable_cont μ ((cont_F' k w).comp (Continuous.prodMk_right (0 : ℝ)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g θ hθ => hB (θ, g) ⟨hθ, Set.mem_univ _⟩)
    (integrable_const B)
    (Filter.Eventually.of_forall fun g θ _ => hasDeriv_F k w g θ)).2
  have hconst : (fun θ => ∫ g, F k w θ g ∂μ) = fun _ => ∫ g, F k w 0 g ∂μ := by
    funext θ
    simp_rw [F_eq k w hw θ]
    exact integral_mul_left_eq_self (F k w 0) (U w hw θ)
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem recursion (μ : Measure SU2) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (k : ℕ) :
    ((k : ℂ) + 2) * ∫ g : SU2, (g.1 0 0 * g.1 1 1) ^ (k + 1) ∂μ =
      ((k : ℂ) + 1) * ∫ g : SU2, (g.1 0 0 * g.1 1 1) ^ k ∂μ := by
  have c00 := cont_entry 0 0
  have c01 := cont_entry 0 1
  have c11 := cont_entry 1 1
  let Y : SU2 → ℂ := fun g => (k : ℂ) * g.1 0 0 ^ (k + 1) * g.1 1 1 ^ (k - 1) * g.1 0 1 ^ 2
  let X : SU2 → ℂ := fun g => ((k : ℂ) + 2) * (g.1 0 0 * g.1 1 1) ^ (k + 1) - ((k : ℂ) + 1) * (g.1 0 0 * g.1 1 1) ^ k
  have cY : Continuous Y :=
    ((continuous_const.mul (c00.pow (k + 1))).mul (c11.pow (k - 1))).mul (c01.pow 2)
  have cp : ∀ (c : ℂ) (m : ℕ), Continuous fun g : SU2 => c * (g.1 0 0 * g.1 1 1) ^ m :=
    fun c m => continuous_const.mul ((c00.mul c11).pow m)
  have cX : Continuous X := (cp _ _).sub (cp _ _)
  have hF : ∀ w g, F' k w 0 g = w * X g - star w * Y g := by
    intro w g
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
    simp only [F', G', X, Y, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
      one_mul, add_zero, sub_zero, neg_zero, zero_add, zero_sub, mul_one]
    push_cast
    rw [mul_pow, mul_pow]
    linear_combination (-((k : ℂ) + 1) * w * g.1 0 0 ^ k * g.1 1 1 ^ k) * hdet
  have hI : ∀ w : ℂ, w * star w = 1 → w * ∫ g, X g ∂μ - star w * ∫ g, Y g ∂μ = 0 := by
    intro w hw
    have hs := integral_sub (μ := μ) (f := fun g => w * X g) (g := fun g => star w * Y g)
      (integrable_cont μ (continuous_const.mul cX)) (integrable_cont μ (continuous_const.mul cY))
    rw [← integral_const_mul, ← integral_const_mul, ← hs, ← integral_F' μ k w hw]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => (hF w g).symm)
  have h1 := hI 1 (by simp)
  have h2 := hI Complex.I (by simp)
  have hst : star Complex.I = -Complex.I := Complex.conj_I
  rw [hst] at h2
  rw [star_one] at h1
  have h3 : ∫ g, X g ∂μ = 0 := by
    have : 2 * Complex.I * ∫ g, X g ∂μ = 0 := by linear_combination Complex.I * h1 + h2
    simpa using this
  have h4 : ∫ g, X g ∂μ = ((k : ℂ) + 2) * ∫ g : SU2, (g.1 0 0 * g.1 1 1) ^ (k + 1) ∂μ -
      ((k : ℂ) + 1) * ∫ g : SU2, (g.1 0 0 * g.1 1 1) ^ k ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_sub (integrable_cont μ (cp _ _)) (integrable_cont μ (cp _ _))
  rw [h3] at h4
  exact (sub_eq_zero.mp h4.symm)

end W4a176832

open W4a176832 MeasureTheory OMA.S_mo_176832_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_176832_c2.main := by
  intro _ _
  constructor
  · refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, inferInstance⟩
    exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SU2))
  · intro μ hμ hinv k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := recursion μ k
      rw [ih] at h
      have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have h3 : ((k : ℂ) + 1 + 1) ≠ 0 := by rw [add_assoc]; norm_num; exact h2
      rw [mul_one_div_cancel h1] at h
      push_cast
      rw [eq_div_iff h3]
      linear_combination h
