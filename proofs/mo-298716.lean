import OMAStatements.S_mo_298716
import Mathlib

namespace OMA_H_S
open MeasureTheory Filter Real Set Topology

lemma same (s : ℝ → ℝ) (hs : Continuous s) (u v : ℝ) (huv : u ≤ v) (h : ∀ x ∈ Icc u v, s x ≠ 0) :
    (SignType.sign (s u) : ℝ) = SignType.sign (s v) := by
  have key : 0 < s u * s v := by
    by_contra hc
    have h0 : (0:ℝ) ∈ uIcc (s u) (s v) := by
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 (not_lt.1 hc) with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inr ⟨d, c⟩
      · exact Or.inl ⟨c, d⟩
    obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hs.continuousOn h0
    rw [uIcc_of_le huv] at hx
    exact h x hx e
  rcases mul_pos_iff.1 key with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

lemma count (s s' : ℝ → ℝ) (hd : ∀ x, HasDerivAt s (s' x) x) (F : Finset ℝ) :
    ∀ a b : ℝ, a < b → s a ≠ 0 → s b ≠ 0 → (∀ x ∈ Ioo a b, s x = 0 ↔ x ∈ F) →
      (∀ x ∈ F, a < x ∧ x < b) → (∀ x ∈ F, s' x ≠ 0) →
      ∑ x ∈ F, (SignType.sign (s' x) : ℝ)
        = ((SignType.sign (s b) : ℝ) - SignType.sign (s a)) / 2 := by
  have hs : Continuous s := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  induction F using Finset.induction_on_max with
  | empty =>
    intro a b hab ha hb hz _ _
    rw [same s hs a b hab.le]
    · simp
    · intro x hx e
      rcases eq_or_lt_of_le hx.1 with c | c
      · exact ha (c ▸ e)
      rcases eq_or_lt_of_le hx.2 with d | d
      · exact hb (d ▸ e)
      exact absurd ((hz x ⟨c, d⟩).1 e) (Finset.notMem_empty x)
  | insert m F hm ih =>
    intro a b hab ha hb hz hF hF'
    have hmF : m ∉ F := fun h => lt_irrefl m (hm m h)
    have hmab := hF m (Finset.mem_insert_self _ _)
    have s0 : s m = 0 := (hz m hmab).2 (Finset.mem_insert_self _ _)
    have d0 := hF' m (Finset.mem_insert_self _ _)
    have ev : ∀ᶠ y in 𝓝[≠] m, 0 < slope s m y * s' m := by
      have := (hasDerivAt_iff_tendsto_slope.1 (hd m)).mul_const (s' m)
      exact this.eventually_const_lt (mul_self_pos.2 d0)
    have hlow : ∀ᶠ y in 𝓝[<] m, a < y ∧ (∀ x ∈ F, x < y) := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds hmab.1)) ?_
      exact (Finset.eventually_all F).2 fun x hx => nhdsWithin_le_nhds (lt_mem_nhds (hm x hx))
    obtain ⟨l, ⟨hl1, hl2⟩, hl3, hl4⟩ :=
      (hlow.and ((ev.filter_mono (nhdsLT_le_nhdsNE m)).and self_mem_nhdsWithin)).exists
    obtain ⟨r, hr1, hr3, hr4⟩ :=
      (Filter.Eventually.and (f := 𝓝[>] m) (nhdsWithin_le_nhds (gt_mem_nhds hmab.2))
        ((ev.filter_mono (nhdsGT_le_nhdsNE m)).and self_mem_nhdsWithin)).exists
    have key : (SignType.sign (s l) : ℝ) = -SignType.sign (s' m) ∧
        (SignType.sign (s r) : ℝ) = SignType.sign (s' m) := by
      rw [slope_def_field, s0, sub_zero] at hl3 hr3
      rcases lt_or_gt_of_ne d0 with c | c
      · have h1 : 0 < s l := by
          have := neg_of_mul_pos_left hl3 c.le
          rcases div_neg_iff.1 this with ⟨p, _⟩ | ⟨_, q⟩
          · exact p
          · linarith
        have h2 : s r < 0 := by
          have := neg_of_mul_pos_left hr3 c.le
          rcases div_neg_iff.1 this with ⟨_, q⟩ | ⟨p, _⟩
          · linarith
          · exact p
        simp [h1, h2, c]
      · have h1 : s l < 0 := by
          have := pos_of_mul_pos_left hl3 c.le
          rcases div_pos_iff.1 this with ⟨_, q⟩ | ⟨p, _⟩
          · linarith
          · exact p
        have h2 : 0 < s r := by
          have := pos_of_mul_pos_left hr3 c.le
          rcases div_pos_iff.1 this with ⟨p, _⟩ | ⟨_, q⟩
          · exact p
          · linarith
        simp [h1, h2, c]
    have sl : s l ≠ 0 := by
      intro e
      rw [slope_def_field, s0, e] at hl3
      simp at hl3
    have sr : s r ≠ 0 := by
      intro e
      rw [slope_def_field, s0, e] at hr3
      simp at hr3
    have hrb : (SignType.sign (s r) : ℝ) = SignType.sign (s b) := by
      refine same s hs r b hr1.le fun x hx e => ?_
      rcases eq_or_lt_of_le hx.2 with d | d
      · exact hb (d ▸ e)
      have hmx : m < x := lt_of_lt_of_le hr4 hx.1
      rcases Finset.mem_insert.1 ((hz x ⟨hmab.1.trans hmx, d⟩).1 e) with c | c
      · exact hmx.ne' c
      · exact lt_asymm hmx (hm x c)
    have := ih a l hl1 ha sl (fun x hx => by
        rw [hz x ⟨hx.1, hx.2.trans (hl4.trans hmab.2)⟩, Finset.mem_insert]
        constructor
        · rintro (c | c)
          · exact absurd (c ▸ hx.2) (lt_asymm hl4)
          · exact c
        · exact Or.inr)
      (fun x hx => ⟨(hF x (Finset.mem_insert_of_mem hx)).1, hl2 x hx⟩)
      (fun x hx => hF' x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert hmF, this, ← hrb, key.1, key.2]
    ring

end OMA_H_S

open MeasureTheory Filter Real Set Topology OMA.S_mo_298716 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_298716.main := by
  intro s s' hd hc t ht hint
  set g : ℝ → ℝ := fun u => exp (-u ^ 2 / (2 * t)) / sqrt (2 * π * t) with hg
  have gc : Continuous g := by fun_prop
  have g0 : g = fun u => exp (-(1/(2*t)) * u^2) / sqrt (2 * π * t) := by
    funext u; simp only [hg]; congr 2; ring
  have gi : Integrable g := by
    rw [g0]; exact (integrable_exp_neg_mul_sq (by positivity)).div_const _
  have gint : ∫ u, g u = 1 := by
    rw [g0, integral_div, integral_gaussian]
    have : π / (1/(2*t)) = 2 * π * t := by field_simp
    rw [this, div_self]
    positivity
  set G : ℝ → ℝ := fun u => ∫ v in Iic u, g v with hG
  have Gd : ∀ u, HasDerivAt G (g u) u := by
    intro u
    have e : G = fun u => G 0 + ∫ v in (0:ℝ)..u, g v := by
      funext w
      have := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := w) gi.integrableOn gi.integrableOn
      simp only [hG]; linarith
    rw [e]
    exact (gc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add _
  have Gtop : Tendsto G atTop (𝓝 1) := by
    have := (aecover_Iic (μ := volume) (l := atTop) (b := id) tendsto_id).integral_tendsto_of_countably_generated gi
    rwa [gint] at this
  have Gbot : Tendsto G atBot (𝓝 0) := by
    have h1 := (aecover_Ioi (μ := volume) (l := atBot) (a := id) tendsto_id).integral_tendsto_of_countably_generated gi
    rw [gint] at h1
    have e : G = fun u => 1 - ∫ v in Ioi u, g v := by
      funext w
      have := intervalIntegral.integral_Iic_add_Ioi (b := w) gi.integrableOn gi.integrableOn
      simp only [hG]; rw [← gint]; linarith
    rw [e]
    simpa using h1.const_sub 1
  have Zint : Integrable (fun x => s' x * g (s x)) := by
    have := hint.div_const (sqrt (2 * π * t))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [hg]; ring
  have Zval : ∀ m n : ℝ, Tendsto (fun x => G (s x)) atBot (𝓝 m) →
      Tendsto (fun x => G (s x)) atTop (𝓝 n) → Z s s' t = n - m := by
    intro m n h1 h2
    have : Z s s' t = ∫ x, s' x * g (s x) := by
      unfold Z; congr 1; funext x; simp only [hg]; ring
    rw [this]
    refine integral_of_hasDerivAt_of_tendsto (fun x => ?_) Zint h1 h2
    rw [mul_comm]; exact (Gd (s x)).comp x (hd x)
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, ?_⟩
  · rw [Zval 0 1 (Gbot.comp h1) (Gtop.comp h2)]; ring
  · rw [Zval 1 0 (Gtop.comp h1) (Gbot.comp h2)]; ring
  · rw [Zval 1 1 (Gtop.comp h1) (Gtop.comp h2)]; ring
  · rw [Zval 0 0 (Gbot.comp h1) (Gbot.comp h2)]; ring
  · intro F hF hF' εm εp hm hp h1 h2
    have lim : ∀ (l : Filter ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) → Tendsto (fun x => ε * s x) l atTop →
        Tendsto (fun x => G (s x)) l (𝓝 ((1+ε)/2)) ∧
        ∀ᶠ x in l, s x ≠ 0 ∧ (SignType.sign (s x) : ℝ) = ε := by
      intro l ε he h
      rcases he with rfl | rfl
      · simp only [one_mul] at h
        refine ⟨by norm_num; exact Gtop.comp h, ?_⟩
        filter_upwards [h.eventually_gt_atTop 0] with x hx
        exact ⟨hx.ne', by simp [hx]⟩
      · simp only [neg_one_mul, tendsto_neg_atTop_iff] at h
        refine ⟨by norm_num; exact Gbot.comp h, ?_⟩
        filter_upwards [h.eventually_lt_atBot 0] with x hx
        exact ⟨hx.ne, by simp [hx]⟩
    obtain ⟨l1, e1⟩ := lim atBot εm hm h1
    obtain ⟨l2, e2⟩ := lim atTop εp hp h2
    obtain ⟨a, ⟨a1, a2⟩, a3⟩ := (e1.and ((Finset.eventually_all F).2
      fun x _ => eventually_lt_atBot x)).exists
    obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := ((e2.and ((Finset.eventually_all F).2
      fun x _ => eventually_gt_atTop x)).and (eventually_gt_atTop a)).exists
    rw [Zval _ _ l1 l2, count s s' hd F a b b4 a1 b1 (fun x _ => hF x)
      (fun x hx => ⟨a3 x hx, b3 x hx⟩) hF', a2, b2]
    ring
