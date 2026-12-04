import OMAStatements.S_mo_448418
import Mathlib

theorem OMA.W285.var_le (f : ℝ → ℝ) (hf : Continuous f) (x δ y : ℝ) (hy : y ∈ Set.Icc x (x + δ)) :
    |f x - f y| ≤ OMA.S_mo_448418.variation f x δ := by
  unfold OMA.S_mo_448418.variation
  apply le_csSup
  · exact (isCompact_Icc.image (continuous_const.sub hf).abs).bddAbove
  · exact Set.mem_image_of_mem _ hy

theorem OMA.W285.tele (f : ℝ → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∀ i : ℕ, ∀ x ∈ Set.Icc ((i : ℝ) * δ) ((i : ℝ) * δ + δ),
      |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1), OMA.S_mo_448418.variation f ((j : ℝ) * δ) δ := by
  intro i
  induction i with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul, zero_add] at hx
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul]
    rw [abs_sub_comm]
    exact OMA.W285.var_le f hf 0 δ x (by simpa using hx)
  | succ i ih =>
    intro x hx
    have hp : ((i + 1 : ℕ) : ℝ) * δ ∈ Set.Icc ((i : ℝ) * δ) ((i : ℝ) * δ + δ) := by
      push_cast; constructor <;> nlinarith
    have h1 := ih _ hp
    have h2 := OMA.W285.var_le f hf (((i + 1 : ℕ) : ℝ) * δ) δ x hx
    rw [Finset.sum_range_succ]
    calc |f x - f 0| ≤ |f (((i + 1 : ℕ) : ℝ) * δ) - f x| + |f (((i + 1 : ℕ) : ℝ) * δ) - f 0| := by
          rw [abs_sub_comm (f _) (f x)]
          exact abs_sub_le _ _ _
      _ ≤ _ := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n hδ hkc hca hkn hcn M u
  have huk : u k = (k : ℝ) * δ := min_eq_right hkc
  have hun : u n = c := min_eq_left hcn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
  have hsum : ∫ x in (k : ℝ) * δ..c, f x - f 0 =
      ∑ i ∈ Finset.Ico k n, ∫ x in u i..u (i + 1), f x - f 0 := by
    have hii : ∀ i ∈ Set.Ico k n,
        IntervalIntegrable (fun x => f x - f 0) MeasureTheory.volume (u i) (u (i + 1)) :=
      fun _ _ => (hf.sub continuous_const).intervalIntegrable _ _
    have := intervalIntegral.sum_integral_adjacent_intervals_Ico hkn hii
    rw [this, huk, hun]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hmono : u i ≤ u (i + 1) := by
    apply min_le_min le_rfl
    push_cast
    nlinarith
  have hbdd : BddAbove ((fun x => |f x|) '' Set.Icc 0 a) :=
    (isCompact_Icc.image hf.abs).bddAbove
  have bound : ∀ x ∈ Set.uIoc (u i) (u (i + 1)), ‖f x - f 0‖ ≤
      min (M + |f 0|) (∑ j ∈ Finset.range (i + 1),
        OMA.S_mo_448418.variation f ((j : ℝ) * δ) δ) := by
    intro x hx
    rw [Set.uIoc_of_le hmono] at hx
    have hxc : x ≤ c := hx.2.trans (min_le_left _ _)
    have hxi : x ≤ ((i + 1 : ℕ) : ℝ) * δ := hx.2.trans (min_le_right _ _)
    have hix : (i : ℝ) * δ < x := lt_of_not_ge fun h => lt_irrefl _ (hx.1.trans_le (le_min hxc h))
    have hi0 : (0 : ℝ) ≤ (i : ℝ) * δ := by positivity
    rw [Real.norm_eq_abs]
    apply le_min
    · have hfx : |f x| ≤ M := le_csSup hbdd (Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩)
      calc |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
        _ ≤ M + |f 0| := by linarith
    · apply OMA.W285.tele f hf δ hδ i x
      constructor
      · exact hix.le
      · push_cast at hxi; linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const bound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmono)] at this
  linarith

