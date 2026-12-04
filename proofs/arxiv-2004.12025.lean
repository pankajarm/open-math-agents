import OMAStatements.S_arxiv_2004_12025
import Mathlib

theorem OMA.W221.regbounds (χ : ℝ → ℝ)
    (h1 : ∀ s, χ s ∈ Set.Icc (-1) 1) (h2 : ∀ s ≤ -1, χ s = -1) (h3 : ∀ s ≥ 1, χ s = 1)
    (h5 : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (h6 : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) :
    a ≤ OMA.S_arxiv_2004_12025.regularize χ a b ∧
    OMA.S_arxiv_2004_12025.regularize χ a b ≤ b ∧
    OMA.S_arxiv_2004_12025.regularize χ a b - a ≤ 2 * max b 0 ∧
    b - OMA.S_arxiv_2004_12025.regularize χ a b ≤ 2 * max (-a) 0 := by
  have mb := le_max_left b 0
  have mb' := le_max_right b 0
  have ma := le_max_left (-a) 0
  have ma' := le_max_right (-a) 0
  rcases hab.eq_or_lt with h | h
  · subst h
    have : OMA.S_arxiv_2004_12025.regularize χ a a = a := by
      simp [OMA.S_arxiv_2004_12025.regularize]
    rw [this]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> linarith
  · have hd : 0 < b - a := by linarith
    set t := (b + a) / (b - a) with ht
    have hR : OMA.S_arxiv_2004_12025.regularize χ a b = (b + a) / 2 + ((b - a) * χ t) / 2 := by
      simp only [OMA.S_arxiv_2004_12025.regularize, ← ht]; ring
    rw [hR]
    have hc := h1 t
    obtain ⟨hc1, hc2⟩ := hc
    have P1 : -(b - a) ≤ (b - a) * χ t := by nlinarith
    have P2 : (b - a) * χ t ≤ b - a := by nlinarith
    have hP : (b - a) * t = b + a := by rw [ht]; field_simp
    -- bound for R - a
    have B : (b + a) / 2 + ((b - a) * χ t) / 2 - a ≤ 2 * max b 0 := by
      by_cases hb : b ≤ 0
      · have : t ≤ -1 := by rw [ht, div_le_iff₀ hd]; linarith
        rw [h2 t this]; linarith
      · have hb : 0 < b := not_le.mp hb
        by_cases hba : b + a ≤ 0
        · have tle : t ≤ 0 := by rw [ht, div_le_iff₀ hd]; linarith
          have tge : -1 ≤ t := by rw [ht, le_div_iff₀ hd]; linarith
          have := h5 t ⟨tge, tle⟩
          have : (b - a) * χ t ≤ (b - a) * t := mul_le_mul_of_nonneg_left this hd.le
          linarith
        · linarith
    have C : b - ((b + a) / 2 + ((b - a) * χ t) / 2) ≤ 2 * max (-a) 0 := by
      by_cases ha : 0 ≤ a
      · have : 1 ≤ t := by rw [ht, le_div_iff₀ hd]; linarith
        rw [h3 t this]; linarith
      · have ha : a < 0 := not_le.mp ha
        by_cases hba : 0 ≤ b + a
        · have tge : 0 ≤ t := by rw [ht]; positivity
          have tle : t ≤ 1 := by rw [ht, div_le_iff₀ hd]; linarith
          have := h6 t ⟨tge, tle⟩
          have : (b - a) * t ≤ (b - a) * χ t := mul_le_mul_of_nonneg_left this hd.le
          linarith
        · linarith
    refine ⟨?_, ?_, B, C⟩ <;> linarith

open scoped ContDiff in
theorem OMA.W221.aux2004 : ∀ (χ : ℝ → ℝ),
    ContDiff ℝ ∞ χ → Function.Odd χ →
    (∀ s, χ s ∈ Set.Icc (-1) 1) →
    (∀ s ≤ -1, χ s = -1) →
    (∀ s ≥ 1, χ s = 1) →
    (∀ s, deriv χ s ∈ Set.Icc 0 2) →
    (∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) →
    (∀ s ∈ Set.Icc 0 1, s ≤ χ s) →
    ∀ (z : ℝ) (xs : List ℝ),
      |OMA.S_arxiv_2004_12025.multiplier χ (z :: xs) - OMA.S_arxiv_2004_12025.multiplier χ xs|
        ≤ 2 * |z| := by
  intro χ _ _ h1 h2 h3 _ h5 h6 z xs
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have hz3 := abs_nonneg z
  rcases hmin : xs.min? with _ | a
  · rw [List.min?_eq_none_iff] at hmin
    subst hmin
    have : OMA.S_arxiv_2004_12025.multiplier χ [z] = z := by
      simp [OMA.S_arxiv_2004_12025.multiplier, OMA.S_arxiv_2004_12025.regularize]
    rw [this]
    simp [OMA.S_arxiv_2004_12025.multiplier]
    linarith
  · have hne : xs ≠ [] := by rintro rfl; simp at hmin
    obtain ⟨b, hmax⟩ : ∃ b, xs.max? = some b := Option.isSome_iff_exists.mp
      (List.isSome_max?_of_ne_nil hne)
    have ha : a ∈ xs := List.min?_mem hmin
    have hab : a ≤ b := ((List.max?_eq_some_iff.mp hmax).2 a ha)
    have e1 : OMA.S_arxiv_2004_12025.multiplier χ xs = OMA.S_arxiv_2004_12025.regularize χ a b := by
      simp [OMA.S_arxiv_2004_12025.multiplier, hmin, hmax]
    have e2 : OMA.S_arxiv_2004_12025.multiplier χ (z :: xs) =
        OMA.S_arxiv_2004_12025.regularize χ (min z a) (max z b) := by
      simp [OMA.S_arxiv_2004_12025.multiplier, hmin, hmax]
    rw [e1, e2]
    have Rab := OMA.W221.regbounds χ h1 h2 h3 h5 h6 a b hab
    rcases lt_or_ge z a with hza | hza
    · rw [min_eq_left hza.le, max_eq_right (by linarith)]
      have Rzb := OMA.W221.regbounds χ h1 h2 h3 h5 h6 z b (by linarith)
      have : max (-a) 0 ≤ max (-z) 0 := max_le_max (by linarith) le_rfl
      have : max (-z) 0 ≤ |z| := max_le (neg_le_abs z) hz3
      rw [abs_le]; constructor <;> linarith
    · rw [min_eq_right hza]
      rcases le_or_gt z b with hzb | hzb
      · rw [max_eq_right hzb]; simp
      · rw [max_eq_left hzb.le]
        have Raz := OMA.W221.regbounds χ h1 h2 h3 h5 h6 a z (by linarith)
        have : max b 0 ≤ max z 0 := max_le_max hzb.le le_rfl
        have : max z 0 ≤ |z| := max_le hz1 hz3
        rw [abs_le]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := OMA.W221.aux2004
