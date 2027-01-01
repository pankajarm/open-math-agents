import OMAStatements.S_mo_191445_c2
import Mathlib

namespace P191445
open MeasureTheory NNReal OMA.S_mo_191445_c2

variable {d : ℕ} {Ω : Type} {W : ℝ≥0 → Ω → E d} {r : ℝ}

private lemma contact_mem (hW : ∀ w, Continuous fun t => W t w) {c : E d} {w : Ω}
    (h : w ∈ Hit W r c) : contact W r c w ∈ Metric.closedBall c r := by
  have hcl : IsClosed {t | W t w ∈ Metric.closedBall c r} :=
    Metric.isClosed_closedBall.preimage (hW w)
  exact hcl.csInf_mem h (OrderBot.bddBelow _)

private lemma time_le {c : E d} {w : Ω} {t : ℝ≥0} (h : W t w ∈ Metric.closedBall c r) :
    time W r c w ≤ t := csInf_le (OrderBot.bddBelow _) h

private lemma far {c c' z : E d} (h : 2 * r < ‖c - c'‖) (h1 : z ∈ Metric.closedBall c r)
    (h2 : z ∈ Metric.closedBall c' r) : False := by
  rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
  have : ‖c - c'‖ ≤ ‖z - c‖ + ‖z - c'‖ := by
    have e : c - c' = (z - c') - (z - c) := by abel
    rw [e, add_comm]; exact norm_sub_le _ _
  linarith

private lemma first_or (hW : ∀ w, Continuous fun t => W t w) {c c' : E d} (h : 2 * r < ‖c - c'‖)
    {w : Ω} (hw : w ∈ Hit W r c) : w ∈ First W r c c' ∪ First W r c' c := by
  by_cases h1 : ∀ t ≤ time W r c w, W t w ∉ Metric.closedBall c' r
  · exact Or.inl ⟨hw, h1⟩
  · push Not at h1
    obtain ⟨t, ht, ht'⟩ := h1
    refine Or.inr ⟨⟨t, ht'⟩, fun s hs hs' => ?_⟩
    have a1 := time_le hs'
    have a2 := time_le ht'
    have e1 : time W r c w = s := le_antisymm a1 (hs.trans (a2.trans ht))
    have e2 : time W r c' w = s := le_antisymm (a2.trans (ht.trans e1.le)) hs
    have b := contact_mem hW (c := c') ⟨t, ht'⟩
    unfold contact at b
    rw [e2] at b
    exact far h hs' b

private lemma first_disj (hW : ∀ w, Continuous fun t => W t w) {c c' : E d} :
    Disjoint (First W r c c') (First W r c' c) := by
  rw [Set.disjoint_left]
  rintro w ⟨hc, h1⟩ ⟨hc', h2⟩
  rcases le_total (time W r c w) (time W r c' w) with h | h
  · exact h2 _ h (contact_mem hW hc)
  · exact h1 _ h (contact_mem hW hc')

private lemma one_order [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x c c' : E d}
    (hr : 0 < r) (hW : ∀ w, Continuous fun t => W t w) (h : 2 * r < ‖c - c'‖)
    (H : BrownianFacts W r P x c c') :
    (r / (‖c - c'‖ + r)) ^ (d - 2) * P.real (First W r c c') ≤
      P.real (First W r c c' ∩ Hit W r c') ∧
    P.real (First W r c c' ∩ Hit W r c') ≤
      (r / (‖c - c'‖ - r)) ^ (d - 2) * P.real (First W r c c') := by
  rw [H.strong_markov]
  have hb : ∀ w ∈ First W r c c',
      (r / (‖c - c'‖ + r)) ^ (d - 2) ≤ (r / ‖contact W r c w - c'‖) ^ (d - 2) ∧
      (r / ‖contact W r c w - c'‖) ^ (d - 2) ≤ (r / (‖c - c'‖ - r)) ^ (d - 2) := by
    intro w hw
    have h1 := contact_mem hW hw.1
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    have h2 : ‖contact W r c w - c'‖ ≤ ‖c - c'‖ + r := by
      have e : contact W r c w - c' = (c - c') + (contact W r c w - c) := by abel
      rw [e]; exact (norm_add_le _ _).trans (by linarith)
    have h3 : ‖c - c'‖ - r ≤ ‖contact W r c w - c'‖ := by
      have e : c - c' = (contact W r c w - c') - (contact W r c w - c) := by abel
      have := norm_sub_le (contact W r c w - c') (contact W r c w - c)
      rw [← e] at this; linarith
    have h4 : 0 < ‖c - c'‖ - r := by linarith
    constructor
    · exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hr.le (by linarith) h2) _
    · exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hr.le h4 h3) _
  have hm : Measurable fun w => (r / ‖contact W r c w - c'‖) ^ (d - 2) :=
    (measurable_const.div (H.measurable_contact.sub_const c').norm).pow_const _
  have hi : IntegrableOn (fun w => (r / ‖contact W r c w - c'‖) ^ (d - 2)) (First W r c c') P := by
    refine Integrable.mono' (integrable_const ((r / (‖c - c'‖ - r)) ^ (d - 2)))
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' H.measurable_first).2 (Filter.Eventually.of_forall fun w hw => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hb w hw).2
  have hcst : ∀ q : ℝ, ∫ _ in First W r c c', q ∂P = q * P.real (First W r c c') := by
    intro q; rw [setIntegral_const, smul_eq_mul, mul_comm]
  constructor
  · rw [← hcst]
    exact setIntegral_mono_on (integrable_const _) hi H.measurable_first fun w hw => (hb w hw).1
  · rw [← hcst]
    exact setIntegral_mono_on hi (integrable_const _) H.measurable_first fun w hw => (hb w hw).2

end P191445

theorem OMA.solution : type_of% @OMA.S_mo_191445_c2.main := by
  open OMA.S_mo_191445_c2 P191445 MeasureTheory in
  intro d Ω _ P _ W r x y _ hr hy hW H1 H2
  have e0 : ‖(0 : E d) - y‖ = ‖y‖ := by rw [zero_sub, norm_neg]
  have e1 : ‖y - (0 : E d)‖ = ‖y‖ := by rw [sub_zero]
  have hy1 : 2 * r < ‖(0 : E d) - y‖ := by rw [e0]; exact hy
  have hy2 : 2 * r < ‖y - (0 : E d)‖ := by rw [e1]; exact hy
  obtain ⟨a1, a2⟩ := one_order hr hW hy1 H1
  obtain ⟨b1, b2⟩ := one_order hr hW hy2 H2
  rw [e0] at a1 a2
  rw [e1] at b1 b2
  have hU : Hit W r 0 ∪ Hit W r y = First W r 0 y ∪ First W r y 0 := by
    ext w
    constructor
    · rintro (h | h)
      · exact first_or hW hy1 h
      · exact (first_or hW hy2 h).symm
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h.1
  have hB : Hit W r 0 ∩ Hit W r y
      = (First W r 0 y ∩ Hit W r y) ∪ (First W r y 0 ∩ Hit W r 0) := by
    ext w
    constructor
    · rintro ⟨h, h'⟩
      rcases first_or hW hy1 h with h1 | h1
      · exact Or.inl ⟨h1, h'⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h.1, h'⟩
      · exact ⟨h', h.1⟩
  have pU : P.real (Hit W r 0 ∪ Hit W r y) = P.real (First W r 0 y) + P.real (First W r y 0) := by
    rw [hU, measureReal_union (first_disj hW) H2.measurable_first]
  have pB : P.real (Hit W r 0 ∩ Hit W r y) = P.real (First W r 0 y ∩ Hit W r y)
      + P.real (First W r y 0 ∩ Hit W r 0) := by
    rw [hB, measureReal_union ((first_disj hW).mono Set.inter_subset_left Set.inter_subset_left)
      (H2.measurable_first.inter H1.measurable_hit)]
  have pS := measureReal_union_add_inter (μ := P) (s := Hit W r 0) (t := Hit W r y)
    H2.measurable_hit
  have h1 := H1.hit_prob
  have h2 := H2.hit_prob
  rw [sub_zero] at h1
  rw [← h1, ← h2, ← pS]
  have hr1 : 0 < ‖y‖ - r := by linarith
  have q0 : 0 ≤ (r / (‖y‖ + r)) ^ (d - 2) := by positivity
  have Q0 : 0 ≤ (r / (‖y‖ - r)) ^ (d - 2) := by positivity

  generalize (r / (‖y‖ + r)) ^ (d - 2) = q at *
  generalize (r / (‖y‖ - r)) ^ (d - 2) = Q at *
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), pU]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), pU]
    linarith
