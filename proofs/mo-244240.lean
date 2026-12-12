import OMAStatements.S_mo_244240
import Mathlib
-- Credit: @pankajarm
namespace X97w7_244240
open OMA.S_mo_244240

noncomputable def fH (c : ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / max (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) c

theorem fH_cont (c : ℝ) (hc : 0 < c) : Continuous (fH c) := by
  unfold fH
  apply Continuous.sub
  · fun_prop
  · apply Continuous.div continuous_const
    · fun_prop
    · intro z; exact (lt_of_lt_of_le hc (le_max_right _ _)).ne'

theorem neg_case (E l : ℝ) (hl : l ≠ 0) (hE : E < 0) : IsCompact (levelSet E l) := by
  set c := l ^ 2 / 2 with hcdef
  have hc : 0 < c := by positivity
  have hmem : ∀ z ∈ levelSet E l, c ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) ∧
      z.1 ^ 2 + z.2.1 ^ 2 ≤ (1 / E) ^ 2 ∧ z.2.2.1 ^ 2 + z.2.2.2 ^ 2 ≤ 4 / l ^ 2 := by
    rintro ⟨q1, q2, p1, p2⟩ ⟨hq, hH, hL⟩
    simp only at hq hH hL ⊢
    have hs : 0 < q1 ^ 2 + q2 ^ 2 := by
      rcases hq with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg q2]
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg q1]
    set s := q1 ^ 2 + q2 ^ 2 with hsdef
    set r := Real.sqrt s with hrdef
    have hr : 0 < r := Real.sqrt_pos.mpr hs
    have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
    set P := p1 ^ 2 + p2 ^ 2 with hPdef
    have hP : P = 2 * E + 2 / r := by
      have : 2 / r = 2 * (1 / r) := by ring
      linarith
    have hPn : 0 ≤ P := by positivity
    have hCS : l ^ 2 ≤ s * P := by
      rw [← hL]; nlinarith [sq_nonneg (q1 * p1 + q2 * p2)]
    have h1 : s * P = 2 * E * r ^ 2 + 2 * r := by
      rw [hP, ← hr2]; field_simp
    have hlr : l ^ 2 ≤ 2 * r := by nlinarith [sq_nonneg r]
    have hru : 1 / r ≥ -E := by
      have : 0 ≤ 2 * E + 2 / r := by linarith
      have : 2 / r = 2 * (1 / r) := by ring
      linarith
    have hrE : r ≤ -1 / E := by
      rw [ge_iff_le, le_div_iff₀ hr] at hru
      rw [le_div_iff_of_neg hE]; nlinarith
    refine ⟨by rw [hcdef]; linarith, ?_, ?_⟩
    · rw [← hr2]
      have : (1 / E) ^ 2 = (-1 / E) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ hr.le hrE 2
    · have hl2 : 0 < l ^ 2 := by positivity
      have : P ≤ 2 / r := by
        have : 2 / r = 2 * (1 / r) := by ring
        nlinarith
      have h4 : 2 / r ≤ 4 / l ^ 2 := by
        rw [div_le_div_iff₀ hr hl2]; linarith
      linarith
  have heq : levelSet E l = {z | c ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)} ∩
      (fH c ⁻¹' {E} ∩ (fun z : ℝ × ℝ × ℝ × ℝ => z.1 * z.2.2.2 - z.2.1 * z.2.2.1) ⁻¹' {l}) := by
    ext z
    constructor
    · intro hz
      have h1 := (hmem z hz).1
      obtain ⟨_, hH, hL⟩ := hz
      refine ⟨h1, ?_, hL⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, fH]
      rw [max_eq_left h1]; exact hH
    · rintro ⟨h1, hH, hL⟩
      simp only [Set.mem_setOf_eq] at h1
      simp only [Set.mem_preimage, Set.mem_singleton_iff, fH] at hH hL
      rw [max_eq_left h1] at hH
      refine ⟨?_, hH, hL⟩
      by_contra hcon
      push Not at hcon
      rw [hcon.1, hcon.2] at h1
      simp at h1
      linarith
  have hclosed : IsClosed (levelSet E l) := by
    rw [heq]
    apply IsClosed.inter
    · exact isClosed_le continuous_const (by fun_prop)
    · apply IsClosed.inter
      · exact (isClosed_singleton).preimage (fH_cont c hc)
      · exact (isClosed_singleton).preimage (by fun_prop)
  set a := -1 / E
  set b := Real.sqrt (4 / l ^ 2)
  have hK : IsCompact (Set.Icc (-a) a ×ˢ Set.Icc (-a) a ×ˢ Set.Icc (-b) b ×ˢ Set.Icc (-b) b) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hK.of_isClosed_subset hclosed
  rintro ⟨q1, q2, p1, p2⟩ hz
  obtain ⟨_, hq, hp⟩ := hmem _ hz
  simp only at hq hp
  have ha : Real.sqrt ((1 / E) ^ 2) = a := by
    rw [Real.sqrt_sq_eq_abs]; simp only [a]; rw [abs_of_neg (by rw [one_div]; exact inv_lt_zero.mpr hE)]; ring
  have bq : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ (1 / E) ^ 2 → x ∈ Set.Icc (-a) a := by
    intro x y h
    have : |x| ≤ a := by
      rw [← ha, ← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg y]
    exact abs_le.mp this
  have bp : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 4 / l ^ 2 → x ∈ Set.Icc (-b) b := by
    intro x y h
    have : |x| ≤ b := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg y]
    exact abs_le.mp this
  exact ⟨bq q1 q2 hq, bq q2 q1 (by linarith), bp p1 p2 hp, bp p2 p1 (by linarith)⟩

theorem pos_case (E l : ℝ) (hl : l ≠ 0) (hE : 0 ≤ E) : ¬ IsCompact (levelSet E l) := by
  intro hK
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
  set R := max (l ^ 2 / 2) |C| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hRl : l ^ 2 ≤ 2 * R := by have := le_max_left (l ^ 2 / 2) |C|; linarith
  have hRC : C < R := by have := le_max_right (l ^ 2 / 2) |C|; have := le_abs_self C; linarith
  have hnn : 0 ≤ 2 * E + 2 / R - l ^ 2 / R ^ 2 := by
    have : 2 / R - l ^ 2 / R ^ 2 = (2 * R - l ^ 2) / R ^ 2 := by field_simp
    have : 0 ≤ (2 * R - l ^ 2) / R ^ 2 := by apply div_nonneg <;> nlinarith
    linarith
  set p := Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2)
  have hz : ((R, 0, p, l / R) : ℝ × ℝ × ℝ × ℝ) ∈ levelSet E l := by
    refine ⟨Or.inl hR0.ne', ?_, ?_⟩
    · simp only
      rw [Real.sq_sqrt hnn]
      have : Real.sqrt (R ^ 2 + 0 ^ 2) = R := by
        rw [show R ^ 2 + (0:ℝ) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hR0.le]
      rw [this]; field_simp; ring
    · simp only; field_simp; ring
  have := hC hz
  rw [Metric.mem_closedBall, dist_zero_right] at this
  have h2 : ‖((R, 0, p, l / R) : ℝ × ℝ × ℝ × ℝ).1‖ ≤ ‖((R, 0, p, l / R) : ℝ × ℝ × ℝ × ℝ)‖ := norm_fst_le _
  simp only [Real.norm_eq_abs, abs_of_pos hR0] at h2
  linarith

end X97w7_244240

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  constructor
  · intro hK
    by_contra h
    exact X97w7_244240.pos_case E l hl (not_lt.mp h) hK
  · intro hE
    exact X97w7_244240.neg_case E l hl hE
