import OMAStatements.S_mo_413955
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace X213f

theorem piece {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hf : Measurable f)
    (hg : IntegrableOn g s) (h0 : ∀ t ∈ s, 0 ≤ f t) (h1 : ∀ t ∈ s, f t ≤ g t) :
    IntegrableOn f s ∧ ∫ t in s, f t ≤ ∫ t in s, g t := by
  have hi : IntegrableOn f s := by
    refine Integrable.mono' hg hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 t ht)]
    exact h1 t ht
  exact ⟨hi, setIntegral_mono_on hi hg hs h1⟩

theorem sol (K : ℝ → ℝ) (θ ε q M A : ℝ)
      (hε : 0 < ε) (hεθ : ε < θ) (hθ : θ < 1) (hq : 1 ≤ q) (hM : 0 ≤ M) (hA : 0 ≤ A)
      (hK : Measurable K) (hK0 : ∀ t : ℝ, 0 < t → 0 ≤ K t)
      (hKM : ∀ t : ℝ, 0 < t → K t ≤ M * t ^ θ) (hKA : ∀ t : ℝ, 0 < t → K t ≤ A) :
      IntegrableOn (fun t : ℝ => (t ^ (-(θ - ε)) * K t) ^ q / t) (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (t ^ (-(θ - ε)) * K t) ^ q / t ≤
        M ^ q / (ε * q) + A ^ q / ((θ - ε) * q) := by
  set f : ℝ → ℝ := fun t => (t ^ (-(θ - ε)) * K t) ^ q / t with hfdef
  have hq0 : 0 < q := by linarith
  have hfm : Measurable f := by
    simp only [hfdef]
    fun_prop
  have hf0 : ∀ t, 0 < t → 0 ≤ f t := by
    intro t ht
    simp only [hfdef]
    apply div_nonneg _ ht.le
    apply Real.rpow_nonneg
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (hK0 t ht)
  -- piece 1
  have b1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t ≤ M ^ q * t ^ (ε * q - 1) := by
    rintro t ⟨ht, -⟩
    simp only [hfdef]
    have hle : t ^ (-(θ - ε)) * K t ≤ M * t ^ ε := by
      calc t ^ (-(θ - ε)) * K t ≤ t ^ (-(θ - ε)) * (M * t ^ θ) :=
            mul_le_mul_of_nonneg_left (hKM t ht) (Real.rpow_nonneg ht.le _)
        _ = M * (t ^ (-(θ - ε)) * t ^ θ) := by ring
        _ = M * t ^ ε := by rw [← Real.rpow_add ht]; ring_nf
    have hnn : 0 ≤ t ^ (-(θ - ε)) * K t :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (hK0 t ht)
    calc (t ^ (-(θ - ε)) * K t) ^ q / t ≤ (M * t ^ ε) ^ q / t :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hnn hle hq0.le) ht.le
      _ = M ^ q * t ^ (ε * q - 1) := by
          rw [Real.mul_rpow hM (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
            Real.rpow_sub_one ht.ne']
          ring
  have b2 : ∀ t ∈ Set.Ioi (1 : ℝ), f t ≤ A ^ q * t ^ (-(θ - ε) * q - 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    simp only [hfdef]
    have hle : t ^ (-(θ - ε)) * K t ≤ t ^ (-(θ - ε)) * A :=
      mul_le_mul_of_nonneg_left (hKA t ht0) (Real.rpow_nonneg ht0.le _)
    have hnn : 0 ≤ t ^ (-(θ - ε)) * K t :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (hK0 t ht0)
    calc (t ^ (-(θ - ε)) * K t) ^ q / t ≤ (t ^ (-(θ - ε)) * A) ^ q / t :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hnn hle hq0.le) ht0.le
      _ = A ^ q * t ^ (-(θ - ε) * q - 1) := by
          rw [Real.mul_rpow (Real.rpow_nonneg ht0.le _) hA, ← Real.rpow_mul ht0.le,
            Real.rpow_sub_one ht0.ne']
          ring
  have hg1 : IntegrableOn (fun t : ℝ => M ^ q * t ^ (ε * q - 1)) (Set.Ioc (0 : ℝ) 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := ε * q - 1) (by nlinarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    exact this.const_mul _
  have hg2 : IntegrableOn (fun t : ℝ => A ^ q * t ^ (-(θ - ε) * q - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by nlinarith) one_pos).const_mul _
  obtain ⟨i1, l1⟩ := piece measurableSet_Ioc hfm hg1 (fun t ht => hf0 t ht.1) b1
  obtain ⟨i2, l2⟩ := piece measurableSet_Ioi hfm hg2
    (fun t ht => hf0 t (lt_trans one_pos ht)) b2
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) := by rw [hU]; exact i1.union i2
  refine ⟨hint, ?_⟩
  change ∫ t in Set.Ioi (0 : ℝ), f t ≤ _
  rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  have e1 : ∫ t in Set.Ioc (0 : ℝ) 1, M ^ q * t ^ (ε * q - 1) = M ^ q / (ε * q) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by nlinarith))]
    have : ε * q - 1 + 1 = ε * q := by ring
    rw [this, Real.one_rpow, Real.zero_rpow (by positivity)]
    ring
  have e2 : ∫ t in Set.Ioi (1 : ℝ), A ^ q * t ^ (-(θ - ε) * q - 1) =
      A ^ q / ((θ - ε) * q) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by nlinarith) one_pos, Real.one_rpow]
    have : -(θ - ε) * q - 1 + 1 = -((θ - ε) * q) := by ring
    rw [this, div_neg]
    ring
  linarith

end X213f

theorem OMA.solution : type_of% @OMA.S_mo_413955.main := by
  intro K θ ε q M A h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact X213f.sol K θ ε q M A h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
