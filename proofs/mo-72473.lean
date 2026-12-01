import OMAStatements.S_mo_72473
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  classical
  intro X _ μ _ f c hfm hf hc
  set m := min 1 c with hm
  set M := max 1 c with hM
  have hm0 : 0 < m := lt_min one_pos hc
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmc : m ≤ c := min_le_right _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : c ≤ M := le_max_right _ _
  set h : ℝ → X → ℝ := fun a x => max (f x - a) 0 - c * max (a - f x) 0 with hh
  have hI : ∀ a, Integrable (h a) μ := by
    intro a
    have h1 : Integrable (fun x => f x - a) μ := hf.sub (integrable_const a)
    have h2 : Integrable (fun x => a - f x) μ := (integrable_const a).sub hf
    exact h1.pos_part.sub (h2.pos_part.const_mul c)
  have hbal : ∀ a, OMA.S_mo_72473.balance μ f c a = ∫ x, h a x ∂μ := fun a => rfl
  have h_le : ∀ a x, f x ≤ a → h a x = c * (f x - a) := by
    intro a x hle
    simp only [hh]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  have h_ge : ∀ a x, a ≤ f x → h a x = f x - a := by
    intro a x hge
    simp only [hh]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hpt : ∀ a b, a ≤ b → ∀ x, m * (b - a) ≤ h a x - h b x ∧ h a x - h b x ≤ M * (b - a) := by
    intro a b hab x
    rcases le_total (f x) a with h1 | h1
    · rw [h_le a x h1, h_le b x (le_trans h1 hab)]
      constructor <;> nlinarith
    · rcases le_total (f x) b with h2 | h2
      · rw [h_ge a x h1, h_le b x h2]
        constructor <;> nlinarith
      · rw [h_ge a x h1, h_ge b x h2]
        constructor <;> nlinarith
  have hdiff : ∀ a b, a ≤ b →
      m * (b - a) ≤ OMA.S_mo_72473.balance μ f c a - OMA.S_mo_72473.balance μ f c b ∧
      OMA.S_mo_72473.balance μ f c a - OMA.S_mo_72473.balance μ f c b ≤ M * (b - a) := by
    intro a b hab
    rw [hbal, hbal, ← integral_sub (hI a) (hI b)]
    constructor
    · have := integral_mono (integrable_const (m * (b - a))) ((hI a).sub (hI b))
        (fun x => (hpt a b hab x).1)
      simpa using this
    · have := integral_mono ((hI a).sub (hI b)) (integrable_const (M * (b - a)))
        (fun x => (hpt a b hab x).2)
      simpa using this
  set g := fun a => OMA.S_mo_72473.balance μ f c a with hg
  have hcont : Continuous g := by
    rw [Metric.continuous_iff]
    intro b ε hε
    refine ⟨ε / M, div_pos hε (by linarith), fun a ha => ?_⟩
    rw [Real.dist_eq] at ha ⊢
    have hlt : M * |a - b| < ε := by
      rw [lt_div_iff₀ (by linarith)] at ha; linarith
    rcases le_total a b with hab | hab
    · obtain ⟨h1, h2⟩ := hdiff a b hab
      rw [abs_of_nonneg (by nlinarith : (0:ℝ) ≤ g a - g b)]
      rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hlt
      simp only [hg]; linarith
    · obtain ⟨h1, h2⟩ := hdiff b a hab
      rw [abs_of_nonpos (by nlinarith : g a - g b ≤ 0)]
      rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at hlt
      simp only [hg]; linarith
  set F := ∫ x, |f x| ∂μ with hF
  have hF0 : 0 ≤ F := integral_nonneg fun x => abs_nonneg _
  have hup : ∀ a, 0 ≤ a → g a ≤ M * F - m * a := by
    intro a ha
    have hp : ∀ x, h a x ≤ M * |f x| - m * a := by
      intro x
      have h0 := abs_nonneg (f x)
      have hle1 := le_abs_self (f x)
      rcases le_total (f x) a with h1 | h1
      · rw [h_le a x h1]
        nlinarith
      · rw [h_ge a x h1]
        nlinarith
    have := integral_mono (hI a)
      (show Integrable (fun x => M * |f x| - m * a) μ from
        (hf.abs.const_mul M).sub (integrable_const (m * a))) hp
    simp only [hg, hbal]
    rw [integral_sub (hf.abs.const_mul M) (integrable_const _), integral_const_mul] at this
    simpa using this
  have hlo : ∀ a, a ≤ 0 → -(M * F) - m * a ≤ g a := by
    intro a ha
    have hp : ∀ x, -(M * |f x|) - m * a ≤ h a x := by
      intro x
      have h0 := abs_nonneg (f x)
      have hle2 := neg_abs_le (f x)
      rcases le_total (f x) a with h1 | h1
      · rw [h_le a x h1]
        nlinarith
      · rw [h_ge a x h1]
        nlinarith
    have hneg : Integrable (fun x => -(M * |f x|)) μ := (hf.abs.const_mul M).neg
    have := integral_mono
      (show Integrable (fun x => -(M * |f x|) - m * a) μ from hneg.sub (integrable_const (m * a)))
      (hI a) hp
    simp only [hg, hbal]
    rw [show (∫ x, (-(M * |f x|) - m * a) ∂μ) =
        (∫ x, -(M * |f x|) ∂μ) - ∫ x, (m * a) ∂μ from
      integral_sub hneg (integrable_const _)] at this
    rw [integral_neg, integral_const_mul] at this
    simpa using this
  set a1 := M * F / m with ha1
  set a0 := -(M * F / m) with ha0
  have ha10 : 0 ≤ a1 := div_nonneg (mul_nonneg (by linarith) hF0) hm0.le
  have hg1 : g a1 ≤ 0 := by
    have := hup a1 ha10
    have : m * a1 = M * F := by rw [ha1]; field_simp
    linarith
  have hg0 : 0 ≤ g a0 := by
    have := hlo a0 (by linarith)
    have : m * a0 = -(M * F) := by rw [ha0]; field_simp
    linarith
  have hstrict : ∀ a b, a < b → g b < g a := by
    intro a b hab
    have := (hdiff a b hab.le).1
    have : 0 < m * (b - a) := mul_pos hm0 (by linarith)
    simp only [hg] at *; linarith
  have hw : ∀ s : Set X, MeasurableSet s → ∀ x,
      OMA.S_mo_72473.weight c s x = if x ∈ s then c else 1 := by
    intro s _ x; unfold OMA.S_mo_72473.weight; congr
  have hwm : ∀ s : Set X, MeasurableSet s → Measurable (OMA.S_mo_72473.weight c s) := by
    intro s hs
    unfold OMA.S_mo_72473.weight
    exact Measurable.ite hs measurable_const measurable_const
  have hwb : ∀ s : Set X, ∀ x, m ≤ OMA.S_mo_72473.weight c s x ∧
      OMA.S_mo_72473.weight c s x ≤ M := by
    intro s x
    unfold OMA.S_mo_72473.weight
    split_ifs <;> constructor <;> linarith
  have hwI : ∀ s : Set X, MeasurableSet s → Integrable (OMA.S_mo_72473.weight c s) μ := by
    intro s hs
    refine Integrable.of_bound (hwm s hs).aestronglyMeasurable M (Filter.Eventually.of_forall
      fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hwb s x).1])]
    exact (hwb s x).2
  have hwfI : ∀ s : Set X, MeasurableSet s →
      Integrable (fun x => OMA.S_mo_72473.weight c s x * f x) μ := by
    intro s hs
    refine hf.bdd_mul (c := M) (hwm s hs).aestronglyMeasurable (Filter.Eventually.of_forall
      fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hwb s x).1])]
    exact (hwb s x).2
  have hwpos : ∀ s : Set X, MeasurableSet s → 0 < ∫ x, OMA.S_mo_72473.weight c s x ∂μ := by
    intro s hs
    have := integral_mono (integrable_const m) (hwI s hs) (fun x => (hwb s x).1)
    simp at this
    linarith
  have hwm_sub : ∀ s : Set X, MeasurableSet s → ∀ a,
      OMA.S_mo_72473.weightedMean μ f c s - a =
        (∫ x, OMA.S_mo_72473.weight c s x * (f x - a) ∂μ) /
          ∫ x, OMA.S_mo_72473.weight c s x ∂μ := by
    intro s hs a
    unfold OMA.S_mo_72473.weightedMean
    have hne := (hwpos s hs).ne'
    have : (fun x => OMA.S_mo_72473.weight c s x * (f x - a)) =
        fun x => OMA.S_mo_72473.weight c s x * f x - a * OMA.S_mo_72473.weight c s x := by
      funext x; ring
    rw [this, integral_sub (hwfI s hs) ((hwI s hs).const_mul a), integral_const_mul]
    field_simp
  have hwI2 : ∀ s : Set X, MeasurableSet s → ∀ a,
      Integrable (fun x => OMA.S_mo_72473.weight c s x * (f x - a)) μ := by
    intro s hs a
    have : (fun x => OMA.S_mo_72473.weight c s x * (f x - a)) =
        fun x => OMA.S_mo_72473.weight c s x * f x - a * OMA.S_mo_72473.weight c s x := by
      funext x; ring
    rw [this]; exact (hwfI s hs).sub ((hwI s hs).const_mul a)
  refine ⟨?_, ?_⟩
  · obtain ⟨a, _, ha⟩ := intermediate_value_Icc' (show a0 ≤ a1 by linarith)
      hcont.continuousOn ⟨hg1, hg0⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases lt_trichotomy b a with hba | hba | hba
    · have := hstrict b a hba; simp only [hg] at this ha; linarith
    · exact hba
    · have := hstrict a b hba; simp only [hg] at this ha; linarith
  · intro a ha
    set s0 : Set X := {x | f x < a} with hs0
    have hs0m : MeasurableSet s0 := measurableSet_lt hfm measurable_const
    have hatt : OMA.S_mo_72473.weightedMean μ f c s0 = a := by
      have e := hwm_sub s0 hs0m a
      have : (fun x => OMA.S_mo_72473.weight c s0 x * (f x - a)) = h a := by
        funext x
        rw [hw s0 hs0m]
        simp only [hs0, Set.mem_setOf_eq]
        split_ifs with h1
        · rw [h_le a x h1.le]
        · rw [h_ge a x (not_lt.mp h1)]; ring
      rw [this, ← hbal, ha, zero_div] at e
      linarith
    refine ⟨fun hc1 => ⟨⟨s0, hs0m, hatt⟩, ?_⟩, fun hc1 => ⟨⟨s0, hs0m, hatt⟩, ?_⟩⟩
    · rintro _ ⟨s, hs, rfl⟩
      have e := hwm_sub s hs a
      have hnum : 0 ≤ ∫ x, OMA.S_mo_72473.weight c s x * (f x - a) ∂μ := by
        rw [← ha, hbal]
        apply integral_mono (hI a) (hwI2 s hs a)
        intro x
        have hlo_w : 1 ≤ OMA.S_mo_72473.weight c s x := by
          rw [hw s hs]; split_ifs <;> linarith
        have hhi_w : OMA.S_mo_72473.weight c s x ≤ c := by
          rw [hw s hs]; split_ifs <;> linarith
        rcases le_total (f x) a with h1 | h1
        · rw [h_le a x h1]; nlinarith
        · rw [h_ge a x h1]; nlinarith
      have := div_nonneg hnum (hwpos s hs).le
      linarith
    · rintro _ ⟨s, hs, rfl⟩
      have e := hwm_sub s hs a
      have hnum : ∫ x, OMA.S_mo_72473.weight c s x * (f x - a) ∂μ ≤ 0 := by
        rw [← ha, hbal]
        apply integral_mono (hwI2 s hs a) (hI a)
        intro x
        have hlo_w : c ≤ OMA.S_mo_72473.weight c s x := by
          rw [hw s hs]; split_ifs <;> linarith
        have hhi_w : OMA.S_mo_72473.weight c s x ≤ 1 := by
          rw [hw s hs]; split_ifs <;> linarith
        rcases le_total (f x) a with h1 | h1
        · rw [h_le a x h1]; nlinarith
        · rw [h_ge a x h1]; nlinarith
      have := div_nonpos_of_nonpos_of_nonneg hnum (hwpos s hs).le
      linarith
