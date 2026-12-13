import OMAStatements.S_mo_224470
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem x212c_glue {F A B : ℝ → ℝ} {d x : ℝ} (hFA : ∀ y, 0 ≤ y → F y = A y)
    (hFB : ∀ y, y ≤ 0 → F y = B y) (hA : 0 ≤ x → HasDerivAt A d x)
    (hB : x ≤ 0 → HasDerivAt B d x) : HasDerivAt F d x := by
  rcases lt_trichotomy x 0 with h | h | h
  · refine (hB h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact hFB y (le_of_lt hy)
  · subst h
    have h1 : HasDerivWithinAt F d (Set.Ici 0) 0 :=
      (hA le_rfl).hasDerivWithinAt.congr (fun y hy => hFA y hy) (hFA 0 le_rfl)
    have h2 : HasDerivWithinAt F d (Set.Iic 0) 0 :=
      (hB le_rfl).hasDerivWithinAt.congr (fun y hy => hFB y hy) (hFB 0 le_rfl)
    have h3 := h2.union h1
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    exact h3
  · refine (hA h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact hFA y (le_of_lt hy)

theorem OMA.solution : type_of% @OMA.S_mo_224470.main := by
  intro L f u u' u'' hL hc hu hu' h0 hLz hf
  have hIcc : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL.le
  have cu : ContinuousOn u (Set.Icc 0 L) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cu' : ContinuousOn u' (Set.Icc 0 L) :=
    fun x hx => (hu' x hx).continuousAt.continuousWithinAt
  have ii : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 L) → IntervalIntegrable g volume 0 L := by
    intro g hg; rw [← hIcc] at hg; exact hg.intervalIntegrable
  refine ⟨?_, ?_⟩
  · have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := u) (v := u') (u' := u') (v' := u'') (fun x hx => hu x (hIcc ▸ hx))
      (fun x hx => hu' x (hIcc ▸ hx)) (ii _ cu') (ii _ hc)
    rw [h0, hLz] at ibp
    have e : ∫ x in (0 : ℝ)..L, f x ^ 2 =
        ∫ x in (0 : ℝ)..L, (u'' x ^ 2 - 2 * (u x * u'' x) + u x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [← hf x (hIcc ▸ hx)]; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, ibp]
    · have : ∫ x in (0 : ℝ)..L, u' x * u' x = ∫ x in (0 : ℝ)..L, u' x ^ 2 := by
        congr 1; funext x; ring
      rw [this]; ring
    · exact ii _ (hc.pow 2)
    · exact (ii _ (cu.mul hc)).const_mul 2
    · exact (ii _ (hc.pow 2)).sub ((ii _ (cu.mul hc)).const_mul 2)
    · exact ii _ (cu.pow 2)
  · intro u_even u'_odd x hx
    have hax : |x| ∈ Set.Icc 0 L := ⟨abs_nonneg x, (abs_lt.mpr hx).le⟩
    have memp : 0 ≤ x → x ∈ Set.Icc 0 L := fun h => ⟨h, hx.2.le⟩
    have memn : x ≤ 0 → -x ∈ Set.Icc 0 L := fun h => ⟨by linarith, by linarith [hx.1]⟩
    refine ⟨?_, ?_, ?_⟩
    · refine x212c_glue (A := u) (B := fun y => u (-y))
        (fun y hy => by simp only [u_even, abs_of_nonneg hy])
        (fun y hy => by simp only [u_even, abs_of_nonpos hy]) ?_ ?_
      · intro h
        have : u'_odd x = u' x := if_pos h
        rw [this]; exact hu x (memp h)
      · intro h
        have hd := (hu (-x) (memn h)).comp x (hasDerivAt_neg x)
        refine hd.congr_deriv ?_
        rcases h.lt_or_eq with h' | h'
        · simp only [u'_odd, if_neg (not_le.mpr h')]; ring
        · subst h'; simp [u'_odd, h0]
    · refine x212c_glue (A := u') (B := fun y => -u' (-y))
        (fun y hy => by simp only [u'_odd, if_pos hy])
        (fun y hy => by
          rcases hy.lt_or_eq with h' | h'
          · simp only [u'_odd, if_neg (not_le.mpr h')]
          · subst h'; simp [u'_odd, h0]) ?_ ?_
      · intro h
        rw [abs_of_nonneg h]; exact hu' x (memp h)
      · intro h
        have hd := ((hu' (-x) (memn h)).comp x (hasDerivAt_neg x)).neg
        refine hd.congr_deriv ?_
        rw [abs_of_nonpos h]; ring
    · exact hf _ hax
