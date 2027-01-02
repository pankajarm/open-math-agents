import OMAStatements.S_mo_85591_c2
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

open MeasureTheory OMA.S_mo_85591_c2

private theorem domOne {X : Type} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) : Domain μ (oneOn s) := by
  refine ⟨(measurable_const.indicator hs).aemeasurable, 1, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [oneOn, hx]

private theorem domAff {X : Type} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) (a b : ℝ) :
    Domain μ (fun y => a + b * oneOn s y) := by
  refine ⟨aemeasurable_const.add (aemeasurable_const.mul (domOne μ hs).1),
    max |a| |a + b|, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [oneOn, hx]

theorem OMA.solution : type_of% @OMA.S_mo_85591_c2.main := by
  classical
  intro X m _ μ ν _ ρ h
  have sufficesMeas : (∀ s : Set X, MeasurableSet s → AEMeasurable (ρ (oneOn s)) ν) →
      ∀ f, Domain μ f → Integrable (ρ f) ν := by
    intro hm f hf
    obtain ⟨C, hC⟩ := hf.2
    have const (a : ℝ) (x : X) : ρ (fun _ => a) x = a := by
      simpa using h.affine f hf a 0 x
    have hdom (a : ℝ) : Domain μ (fun _ => a) :=
      ⟨aemeasurable_const, |a|, fun _ => le_rfl⟩
    have bound (x : X) : ‖ρ f x‖ ≤ C := by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [← const (-C) x]
        exact h.mono _ _ (hdom _) hf (Filter.Eventually.of_forall fun y =>
          (abs_le.mp (hC y)).1) x
      · rw [← const C x]
        exact h.mono _ _ hf (hdom _) (Filter.Eventually.of_forall fun y =>
          (abs_le.mp (hC y)).2) x
    apply (integrable_const C).mono' _ (Filter.Eventually.of_forall bound)
    apply AEMeasurable.aestronglyMeasurable
    let s (q : ℚ) := {y | (q : ℝ) < hf.1.mk f y}
    have hs (q : ℚ) : MeasurableSet (s q) :=
      measurableSet_lt measurable_const hf.1.measurable_mk
    let g (q : ℚ) (x : X) := -C + ((q : ℝ) + C) * ρ (oneOn (s q)) x
    have hg (q : ℚ) : AEMeasurable (g q) ν :=
      aemeasurable_const.add (aemeasurable_const.mul (hm _ (hs q)))
    apply AEMeasurable.isLUB hg
    apply Filter.Eventually.of_forall
    intro x
    constructor
    · rintro _ ⟨q, rfl⟩
      unfold g
      rw [← h.affine _ (domOne μ (hs q))]
      refine h.mono _ _ (domAff μ (hs q) _ _) hf ?_ x
      filter_upwards [hf.1.ae_eq_mk] with y hy
      by_cases hy' : y ∈ s q
      · simp only [oneOn, Set.indicator_of_mem hy']
        change (q : ℝ) < hf.1.mk f y at hy'
        linarith
      · simpa [oneOn, hy'] using (abs_le.mp (hC y)).1
    · intro b hb
      by_contra! hlt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
      have hu : ρ f x ≤ (q : ℝ) + (C - (q : ℝ)) * ρ (oneOn (s q)) x := by
        rw [← h.affine _ (domOne μ (hs q))]
        refine h.mono _ _ hf (domAff μ (hs q) _ _) ?_ x
        filter_upwards [hf.1.ae_eq_mk] with y hy
        by_cases hy' : y ∈ s q
        · simp only [oneOn, Set.indicator_of_mem hy']
          linarith [(abs_le.mp (hC y)).2]
        · have hyq : hf.1.mk f y ≤ (q : ℝ) := le_of_not_gt hy'
          simpa [oneOn, hy', hy] using hyq
      rcases h.binary _ (hs q) x with he | he
      · rw [he, mul_zero, add_zero] at hu
        exact hq'.not_ge hu
      · have hlo : g q x ≤ b := hb ⟨q, rfl⟩
        unfold g at hlo
        rw [he, mul_one] at hlo
        linarith
  refine ⟨⟨fun H s hs => (H _ (domOne μ hs)).aemeasurable, sufficesMeas⟩, ?_⟩
  intro s hs hac
  apply sufficesMeas
  intro t ht
  let g (x : X) := if x ∈ s then ρ (oneOn t) x else oneOn t x
  have mg : Measurable g := by
    apply (show Measurable (oneOn t) from measurable_const.indicator ht).measurable_of_countable_ne
    refine hs.mono ?_
    intro x hx
    by_contra hn
    exact hx (by simp [g, hn])
  apply mg.aemeasurable.congr
  have he : ρ (oneOn t) =ᵐ[ν.restrict sᶜ] oneOn t :=
    (h.rep _ (domOne μ ht)).filter_mono hac.ae_le
  filter_upwards [(ae_restrict_iff' hs.measurableSet.compl).mp he] with x hx
  by_cases hx' : x ∈ s
  · simp [g, hx']
  · simpa [g, hx'] using (hx hx').symm
