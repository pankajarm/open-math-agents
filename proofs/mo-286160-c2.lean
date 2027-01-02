import OMAStatements.S_mo_286160_c2
import Mathlib

/-!
Proof of the corrected edition of mo-286160 (see the statement file for the question and the credits).
First the chain rule and the facts about general normed spaces, then the scalar functions, then the
estimate in `Lᵖ` for `p < 2`, and last the failure in `L²` by a Baire category argument.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal
open OMA.S_mo_286160_c2

universe u v w

namespace OMA.Aux286160c2

section abstract_part

variable {X : Type u} {Y : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma newton_iff {F : X → Y} {G : X → X →L[ℝ] Y} {x : X} :
    IsNewtonDerivAt F G x ↔ ∀ ε > 0, ∃ δ > 0, ∀ y : X, ‖y‖ < δ →
      ‖F (x + y) - F x - G (x + y) y‖ ≤ ε * ‖y‖ := by
  unfold IsNewtonDerivAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    by_cases h0 : y = 0
    · simp [h0]
    · have h1 := H (x := y) h0 (by simpa using hy)
      have h2 : 0 < ‖y‖ := norm_pos_iff.2 h0
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ h2] at h1
      exact h1.le
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y h0 hy => ?_⟩
    have h2 : 0 < ‖y‖ := norm_pos_iff.2 h0
    have h1 := H y (by simpa using hy)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ h2]
    nlinarith

lemma bounded_iff {G : X → X →L[ℝ] Y} {x : X} (h : BoundedNear G x) :
    ∃ C > 0, ∃ δ > 0, ∀ y : X, ‖y‖ < δ → ‖G (x + y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 hC
  refine ⟨max C 1, by positivity, δ, hδ, fun y hy => (H ?_).trans (le_max_left _ _)⟩
  simpa using hy

lemma lip_of_newton {f : X → Y} {Gf : X → X →L[ℝ] Y} {x : X}
    (hf : IsNewtonDerivAt f Gf x) (hb : BoundedNear Gf x) :
    ∃ L > 0, ∃ δ > 0, ∀ y : X, ‖y‖ < δ → ‖f (x + y) - f x‖ ≤ L * ‖y‖ := by
  obtain ⟨C, hC, δ₁, hδ₁, H₁⟩ := bounded_iff hb
  obtain ⟨δ₂, hδ₂, H₂⟩ := newton_iff.1 hf 1 one_pos
  refine ⟨C + 1, by positivity, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
  have h1 := H₁ y (hy.trans_le (min_le_left _ _))
  have h2 := H₂ y (hy.trans_le (min_le_right _ _))
  have h3 := (Gf (x + y)).le_of_opNorm_le h1 y
  calc ‖f (x + y) - f x‖ = ‖(f (x + y) - f x - Gf (x + y) y) + Gf (x + y) y‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ (C + 1) * ‖y‖ := by linarith

theorem chain (f : X → Y) (g : Y → W) (Gf : X → X →L[ℝ] Y) (Gg : Y → Y →L[ℝ] W) (x : X)
    (hf : IsNewtonDerivAt f Gf x) (hbf : BoundedNear Gf x)
    (hg : IsNewtonDerivAt g Gg (f x)) (hbg : BoundedNear Gg (f x)) :
    IsNewtonDerivAt (fun z => g (f z)) (fun z => (Gg (f z)).comp (Gf z)) x ∧
      BoundedNear (fun z => (Gg (f z)).comp (Gf z)) x := by
  obtain ⟨L, hL, δ₀, hδ₀, HL⟩ := lip_of_newton hf hbf
  obtain ⟨C, hC, δ₁, hδ₁, HC⟩ := bounded_iff hbg
  constructor
  · rw [newton_iff]
    intro ε hε
    obtain ⟨δ₂, hδ₂, H₂⟩ := newton_iff.1 hg (ε / (2 * L)) (by positivity)
    obtain ⟨δ₃, hδ₃, H₃⟩ := newton_iff.1 hf (ε / (2 * C)) (by positivity)
    refine ⟨min (min δ₀ δ₃) (min (δ₁ / L) (δ₂ / L)), by positivity, fun y hy => ?_⟩
    simp only [lt_min_iff, lt_div_iff₀ hL] at hy
    obtain ⟨⟨h0, h3⟩, h1, h2⟩ := hy
    have k0 := HL y h0
    have e : f x + (f (x + y) - f x) = f (x + y) := by abel
    have k1 := HC (f (x + y) - f x) (by linarith)
    have k2 := H₂ (f (x + y) - f x) (by linarith)
    rw [e] at k1 k2
    have k3 := (Gg (f (x + y))).le_of_opNorm_le k1 (f (x + y) - f x - Gf (x + y) y)
    have k4 := H₃ y h3
    calc ‖g (f (x + y)) - g (f x) - ((Gg (f (x + y))).comp (Gf (x + y))) y‖
        = ‖(g (f (x + y)) - g (f x) - Gg (f (x + y)) (f (x + y) - f x)) +
            Gg (f (x + y)) (f (x + y) - f x - Gf (x + y) y)‖ := by
          rw [map_sub (Gg (f (x + y))) (f (x + y) - f x)]
          simp
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε / (2 * L) * (L * ‖y‖) + C * (ε / (2 * C) * ‖y‖) := by
          refine add_le_add (k2.trans ?_) (k3.trans ?_)
          · exact mul_le_mul_of_nonneg_left k0 (by positivity)
          · exact mul_le_mul_of_nonneg_left k4 hC.le
      _ = ε * ‖y‖ := by field_simp; ring
  · obtain ⟨C', hC', δ₄, hδ₄, H₄⟩ := bounded_iff hbf
    refine ⟨C * C', ?_⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨min (min δ₀ δ₄) (δ₁ / L), by positivity, fun z hz => ?_⟩
    rw [dist_eq_norm] at hz
    simp only [lt_min_iff, lt_div_iff₀ hL] at hz
    obtain ⟨⟨h0, h4⟩, h1⟩ := hz
    have e1 : x + (z - x) = z := by abel
    have e2 : f x + (f z - f x) = f z := by abel
    have k0 := HL _ h0
    have k4 := H₄ _ h4
    rw [e1] at k0 k4
    have k1 := HC (f z - f x) (by linarith)
    rw [e2] at k1
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul k1 k4 (norm_nonneg _) hC.le)

theorem single_point (F : X → Y) (x : X) : ∃ G : X → X →L[ℝ] Y,
    IsNewtonDerivAt F G x ∧ ∀ z, ‖G z‖ ≤ ‖F z - F x‖ / ‖z - x‖ := by
  choose φ h1 h2 using fun z : X => exists_dual_vector'' ℝ (z - x)
  refine ⟨fun z => (φ z).smulRight ((1 / ‖z - x‖) • (F z - F x)), ?_, fun z => ?_⟩
  · rw [newton_iff]
    intro ε hε
    refine ⟨1, one_pos, fun y _ => ?_⟩
    have h := h2 (x + y)
    rw [add_sub_cancel_left] at h
    by_cases hy : y = 0
    · simp [hy]
    · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      simp only [ContinuousLinearMap.smulRight_apply, add_sub_cancel_left, h, smul_smul]
      have : ((‖y‖ : ℝ) : ℝ) * (1 / ‖y‖) = 1 := by field_simp
      simp only [RCLike.ofReal_real_eq_id, id, this, one_smul, sub_self, norm_zero]
      positivity
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_div, norm_one, norm_norm]
    calc ‖φ z‖ * (1 / ‖z - x‖ * ‖F z - F x‖) ≤ 1 * (1 / ‖z - x‖ * ‖F z - F x‖) :=
          mul_le_mul_of_nonneg_right (h1 z) (by positivity)
      _ = _ := by ring

theorem unbounded_example :
    ∃ (f : ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (Gf : ℝ → ℝ →L[ℝ] ℝ × ℝ) (Gg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ),
      IsNewtonDerivAt f Gf 0 ∧ BoundedNear Gf 0 ∧ IsNewtonDerivAt g Gg (f 0) ∧
      ¬ IsNewtonDerivAt (fun z => g (f z)) (fun z => (Gg (f z)).comp (Gf z)) 0 := by
  refine ⟨fun t => (t, 0), fun _ => 0,
    fun t => (ContinuousLinearMap.id ℝ ℝ).prod (t • ContinuousLinearMap.id ℝ ℝ),
    fun q => if q.2 = 0 then (1 / q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ else 0, ?_, ?_, ?_, ?_⟩
  · rw [newton_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    simp only [zero_add, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, smul_eq_mul, Prod.mk_sub_mk, sub_zero, sub_self, zero_sub,
      Prod.norm_mk, norm_zero, norm_neg, norm_mul]
    rw [max_eq_right (by positivity)]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
  · refine ⟨1, ?_⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨1, one_pos, fun z hz => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_⟩
    rw [dist_zero_right] at hz
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, smul_eq_mul, Prod.norm_mk, norm_mul, one_mul]
    exact max_le le_rfl (mul_le_of_le_one_left (norm_nonneg _) hz.le)
  · rw [newton_iff]
    intro ε hε
    refine ⟨1, one_pos, fun y _ => ?_⟩
    have : ((if ((0, 0) + y : ℝ × ℝ).2 = 0 then
        (1 / ((0, 0) + y : ℝ × ℝ).1) • ContinuousLinearMap.snd ℝ ℝ ℝ else 0) y) = 0 := by
      split_ifs with h
      · have : y.2 = 0 := by simpa using h
        simp [this]
      · simp
    simp only [this, sub_self, norm_zero]
    positivity
  · rw [newton_iff]
    intro h
    obtain ⟨δ, hδ, H⟩ := h (1 / 2) (by norm_num)
    have h1 := H (δ / 2) (by rw [Real.norm_of_nonneg (by positivity)]; linarith)
    have h2 : δ / 2 ≠ 0 := by positivity
    simp only [zero_add, if_true, sub_self, zero_sub, norm_neg, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd'] at h1
    rw [show 1 / (δ / 2) * (δ / 2 * (δ / 2)) = δ / 2 by field_simp,
      Real.norm_of_nonneg (by positivity)] at h1
    linarith

end abstract_part

/-! ### The scalar functions -/

def clip (t : ℝ) : ℝ := max (-1) (min 1 t)

noncomputable def rem (s t : ℝ) : ℝ :=
  clip (s + t) - clip s - if s + t ∈ Icc (-1 : ℝ) 1 then t else 0

lemma clip_cases (t : ℝ) : (t ≤ -1 ∧ clip t = -1) ∨ (-1 ≤ t ∧ t ≤ 1 ∧ clip t = t) ∨
    (1 ≤ t ∧ clip t = 1) := by
  unfold clip
  rcases le_total t (-1) with h | h
  · left
    exact ⟨h, by rw [min_eq_right (by linarith), max_eq_left h]⟩
  · rcases le_total t 1 with h' | h'
    · right; left
      exact ⟨h, h', by rw [min_eq_right h', max_eq_right h]⟩
    · right; right
      exact ⟨h', by rw [min_eq_left h', max_eq_right (by norm_num)]⟩

lemma clip_meas : Measurable clip := by unfold clip; fun_prop

lemma clip_abs_le (t : ℝ) : |clip t| ≤ |t| := by
  have h1 := le_abs_self t
  have h2 := neg_abs_le t
  rcases clip_cases t with ⟨a, h⟩ | ⟨a, a', h⟩ | ⟨a, h⟩ <;> rw [h, abs_le] <;> constructor <;>
    linarith

lemma clip_lip (s t : ℝ) : |clip s - clip t| ≤ |s - t| := by
  rcases clip_cases s with ⟨a, h⟩ | ⟨a, a', h⟩ | ⟨a, h⟩ <;>
  rcases clip_cases t with ⟨b, k⟩ | ⟨b, b', k⟩ | ⟨b, k⟩ <;> rw [h, k] <;>
  rw [abs_le] <;> constructor <;>
  linarith [le_abs_self (s - t), neg_abs_le (s - t), abs_nonneg (s - t)]

lemma rem_abs_le (s t : ℝ) : |rem s t| ≤ |t| := by
  unfold rem
  have h1 := le_abs_self t
  have h2 := neg_abs_le t
  rcases clip_cases s with ⟨a, h⟩ | ⟨a, a', h⟩ | ⟨a, h⟩ <;>
  rcases clip_cases (s + t) with ⟨b, k⟩ | ⟨b, b', k⟩ | ⟨b, k⟩ <;> rw [h, k] <;>
  split_ifs with c <;> rw [abs_le] <;> constructor <;>
  linarith

lemma rem_ne_zero {s t δ : ℝ} (ht : |t| ≤ δ) (h : rem s t ≠ 0) :
    (0 < |s - 1| ∧ |s - 1| ≤ δ) ∨ (0 < |s + 1| ∧ |s + 1| ≤ δ) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  by_contra hc
  rw [not_or] at hc
  obtain ⟨c1, c2⟩ := hc
  have d1 : s = 1 ∨ δ < |s - 1| := by
    by_cases e : s = 1
    · exact Or.inl e
    · right
      by_contra f
      exact c1 ⟨abs_pos.2 (sub_ne_zero.2 e), not_lt.1 f⟩
  have d2 : s = -1 ∨ δ < |s + 1| := by
    by_cases e : s = -1
    · exact Or.inl e
    · right
      by_contra f
      exact c2 ⟨abs_pos.2 (by intro g; apply e; linarith), not_lt.1 f⟩
  have hδ : 0 ≤ δ := (abs_nonneg t).trans ht
  rw [lt_abs] at d1 d2
  apply h
  unfold rem
  rcases clip_cases s with ⟨a, h⟩ | ⟨a, a', h⟩ | ⟨a, h⟩ <;>
  rcases clip_cases (s + t) with ⟨b, k⟩ | ⟨b, b', k⟩ | ⟨b, k⟩ <;> rw [h, k] <;>
  split_ifs with c <;>
  rcases d1 with d1 | d1 | d1 <;> rcases d2 with d2 | d2 | d2 <;>
  first
    | linarith
    | (exfalso; exact c ⟨by linarith, by linarith⟩)
    | linarith [c.1, c.2]

/-- The perturbed value used to show that the indicator multiplication fails everywhere. -/
noncomputable def bad (s : ℝ) : ℝ := if 2 < |s| then 0 else if s ≤ 1 / 2 then 2 else -2

lemma bad_meas : Measurable bad := by
  unfold bad
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma bad_le (s : ℝ) : |bad s - s| ≤ |s| + 2 := by
  have : |bad s| ≤ 2 := by
    unfold bad; split_ifs <;> norm_num
  calc |bad s - s| ≤ |bad s| + |s| := abs_sub _ _
    _ ≤ _ := by linarith

lemma bad_pos (s : ℝ) : bad s - s ≠ 0 := by
  unfold bad
  split_ifs with h h' <;> intro e
  · have : s = 0 := by linarith
    rw [this] at h; norm_num at h
  · linarith
  · linarith

lemma bad_rem (s : ℝ) : |bad s - s| ≤ 8 * |rem s (bad s - s)| := by
  have out : ∀ c : ℝ, c ∉ Icc (-1 : ℝ) 1 → rem s (c - s) = clip c - clip s := by
    intro c hc
    unfold rem
    rw [add_sub_cancel, if_neg hc, sub_zero]
  by_cases h : 2 < |s|
  · have hb : bad s = 0 := by simp [bad, h]
    have hr : rem s (0 - s) = s - clip s := by
      unfold rem
      rw [add_sub_cancel, if_pos ⟨by norm_num, by norm_num⟩]
      have e : clip 0 = 0 := by norm_num [clip]
      rw [e]; ring
    rw [hb, hr]
    rcases lt_abs.1 h with h | h
    · have e' : clip s = 1 := by
        rcases clip_cases s with k | k | k
        · linarith [k.1]
        · linarith [k.2.1]
        · exact k.2
      rw [e', abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
    · have e' : clip s = -1 := by
        rcases clip_cases s with k | k | k
        · exact k.2
        · linarith [k.1]
        · linarith [k.1]
      rw [e', abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 h)
    by_cases h' : s ≤ 1 / 2
    · have hb : bad s = 2 := by simp only [bad, if_neg h, if_pos h']
      have e : clip 2 = 1 := by norm_num [clip]
      have e' : clip s ≤ 1 / 2 := by
        rcases clip_cases s with k | k | k <;> linarith [k.1, k.2]
      rw [hb, out 2 (fun c => by linarith [c.2]), e, abs_of_pos (by linarith),
        abs_of_pos (by linarith)]
      linarith
    · have hb : bad s = -2 := by simp only [bad, if_neg h, if_neg h']
      have e : clip (-2) = -1 := by norm_num [clip]
      have e' : 1 / 2 ≤ clip s := by
        rcases clip_cases s with k | k | k <;> linarith [k.1, k.2]
      rw [hb, out (-2) (fun c => by linarith [c.1]), e, abs_of_neg (by linarith),
        abs_of_neg (by linarith)]
      linarith

/-! ### The maps on `L²` -/

section maps

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

lemma exists_clip (H : ∀ u : Lp ℝ 2 μ, MemLp (fun a => clip (u a)) p μ) :
    ∃ P : Lp ℝ 2 μ → Lp ℝ p μ, IsClipMap μ p P :=
  ⟨fun u => (H u).toLp _, fun u => (H u).coeFn_toLp⟩

lemma exists_mult [Fact (1 ≤ p)] (C : ℝ≥0∞) (hC : C ≠ ∞)
    (H : ∀ f : α → ℝ, AEStronglyMeasurable f μ → eLpNorm f p μ ≤ eLpNorm f 2 μ * C) :
    ∃ G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ, IsIndicatorMult μ p G ∧
      ∀ u, ‖G u‖ ≤ C.toReal := by
  have key : ∀ S : Set α, MeasurableSet S → ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ,
      (∀ h : Lp ℝ 2 μ, (T h : α → ℝ) =ᵐ[μ] S.indicator h) ∧ ‖T‖ ≤ C.toReal := by
    intro S hS
    have hm : ∀ h : Lp ℝ 2 μ, MemLp (S.indicator h) 2 μ := fun h => (Lp.memLp h).indicator hS
    have hm' : ∀ h : Lp ℝ 2 μ, MemLp (S.indicator h) p μ := fun h =>
      ⟨(hm h).1, (H _ (hm h).1).trans_lt (ENNReal.mul_lt_top (hm h).2 hC.lt_top)⟩
    let T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ p μ :=
      { toFun := fun h => (hm' h).toLp _
        map_add' := fun h k => by
          rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
          filter_upwards [Lp.coeFn_add h k] with a ha
          by_cases has : a ∈ S
          · simp only [Pi.add_apply, indicator_of_mem has, ha]
          · simp only [Pi.add_apply, indicator_of_notMem has, add_zero]
        map_smul' := fun c h => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
          filter_upwards [Lp.coeFn_smul c h] with a ha
          by_cases has : a ∈ S <;> simp [has, ha] }
    have hb : ∀ h, ‖T h‖ ≤ C.toReal * ‖h‖ := fun h => by
      change ‖(hm' h).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top h) hC) ?_
      exact (H _ (hm h).1).trans (mul_le_mul_left (eLpNorm_indicator_le _) _)
    exact ⟨T.mkContinuous _ hb, fun h => (hm' h).coeFn_toLp,
      T.mkContinuous_norm_le ENNReal.toReal_nonneg hb⟩
  have hS : ∀ u : Lp ℝ 2 μ, MeasurableSet {a | u a ∈ Icc (-1 : ℝ) 1} := fun u =>
    (Lp.stronglyMeasurable u).measurable measurableSet_Icc
  choose T h1 h2 using key
  refine ⟨fun u => T _ (hS u), fun u h => ?_, fun u => h2 _ _⟩
  filter_upwards [h1 _ (hS u) h] with a ha
  rw [ha]
  by_cases hc : u a ∈ Icc (-1 : ℝ) 1
  · rw [if_pos hc]
    exact indicator_of_mem (s := {a | u a ∈ Icc (-1 : ℝ) 1}) hc _
  · rw [if_neg hc]
    exact indicator_of_notMem (s := {a | u a ∈ Icc (-1 : ℝ) 1}) hc _

lemma remainder_ae [Fact (1 ≤ p)] {P : Lp ℝ 2 μ → Lp ℝ p μ}
    {G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ}
    (hP : IsClipMap μ p P) (hG : IsIndicatorMult μ p G) (u h : Lp ℝ 2 μ) :
    (P (u + h) - P u - G (u + h) h : Lp ℝ p μ) =ᵐ[μ] fun a => rem (u a) (h a) := by
  filter_upwards [hP (u + h), hP u, hG (u + h) h, Lp.coeFn_add u h,
    Lp.coeFn_sub (P (u + h) - P u) (G (u + h) h), Lp.coeFn_sub (P (u + h)) (P u)]
    with a h1 h2 h3 h4 h5 h6
  rw [h5, Pi.sub_apply, h6, Pi.sub_apply, h1, h2, h3, h4, Pi.add_apply]
  rfl

/-! ### The positive result for `p < 2` -/

lemma small_near (u : Lp ℝ 2 μ) [IsFiniteMeasure μ] (c : ℝ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ₀ > 0, μ {a | 0 < |u a - c| ∧ |u a - c| ≤ δ₀} < η := by
  let s : ℕ → Set α := fun n => {a | 0 < |u a - c| ∧ |u a - c| ≤ 1 / ((n : ℝ) + 1)}
  have hu : Measurable (fun a => |u a - c|) := by
    have := (Lp.stronglyMeasurable u).measurable
    fun_prop
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    (measurableSet_lt measurable_const hu).inter (measurableSet_le hu measurable_const)
  have hanti : Antitone s := fun m n hmn a ha =>
    ⟨ha.1, ha.2.trans (one_div_le_one_div_of_le (by positivity) (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith))⟩
  have hi : ⋂ n, s n = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_iInter] at ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ha 0).1
    exact absurd (ha n).2 (not_le.2 hn)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hs n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hi, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

theorem positive [IsFiniteMeasure μ] [Fact (1 ≤ p)] (hp : p < 2)
    {P : Lp ℝ 2 μ → Lp ℝ p μ} {G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ}
    (hP : IsClipMap μ p P) (hG : IsIndicatorMult μ p G) (u : Lp ℝ 2 μ) :
    IsNewtonDerivAt P G u := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hpt : p ≠ ∞ := (hp.trans_le le_top).ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hpt
  have hp2 : p.toReal < 2 := by
    have := (ENNReal.toReal_lt_toReal hpt (by norm_num)).2 hp
    simpa using this
  set s : ℝ := 1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal with hs
  have hs0 : 0 < s := by
    rw [hs, ENNReal.toReal_ofNat, sub_pos]
    exact one_div_lt_one_div_of_lt hp0 hp2
  rw [newton_iff]
  intro ε hε
  set η : ℝ≥0∞ := ENNReal.ofReal (ε ^ (1 / s)) with hη
  have hη0 : 0 < η := by rw [hη, ENNReal.ofReal_pos]; positivity
  have hηs : η ^ s = ENNReal.ofReal ε := by
    rw [hη, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le, ← Real.rpow_mul hε.le,
      one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη0.ne' (by norm_num)
  obtain ⟨d1, hd1, H1⟩ := small_near u 1 hη3
  obtain ⟨d2, hd2, H2⟩ := small_near u (-1) hη3
  set δ := min d1 d2 with hδ
  have hδ0 : 0 < δ := lt_min hd1 hd2
  have hm := tendstoInMeasure_of_tendsto_Lp (μ := μ) (p := 2) (E := ℝ)
    (tendsto_id (x := 𝓝 (0 : Lp ℝ 2 μ))) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ0)
  obtain ⟨r, hr, H3⟩ := Metric.eventually_nhds_iff.1 (hm.eventually (gt_mem_nhds hη3))
  refine ⟨r, hr, fun h hh => ?_⟩
  have H3 := H3 (y := h) (by simpa using hh)
  have hum : ∀ c : ℝ, Measurable fun a => |u a - c| := fun c => by
    have := (Lp.stronglyMeasurable u).measurable
    fun_prop
  have hhm : Measurable fun a => |h a| := by
    have := (Lp.stronglyMeasurable h).measurable
    fun_prop
  let A1 : Set α := {a | 0 < |u a - 1| ∧ |u a - 1| ≤ d1}
  let A2 : Set α := {a | 0 < |u a - -1| ∧ |u a - -1| ≤ d2}
  let A3 : Set α := {a | δ < |h a|}
  let A := A1 ∪ A2 ∪ A3
  have hA : MeasurableSet A :=
    (((measurableSet_lt measurable_const (hum _)).inter
      (measurableSet_le (hum _) measurable_const)).union
      ((measurableSet_lt measurable_const (hum _)).inter
      (measurableSet_le (hum _) measurable_const))).union (measurableSet_lt measurable_const hhm)
  have hA3 : μ A3 < η / 3 := by
    refine (measure_mono_ae ?_).trans_lt H3
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with a ha ha3
    change ENNReal.ofReal δ ≤ edist (h a) ((0 : Lp ℝ 2 μ) a)
    rw [ha, Pi.zero_apply, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_le_ofReal (le_of_lt ha3)
  have hμA : μ A ≤ η := by
    calc μ A ≤ μ A1 + μ A2 + μ A3 :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add H1.le H2.le) hA3.le
      _ = η := ENNReal.add_thirds η
  have e1 : eLpNorm (P (u + h) - P u - G (u + h) h : Lp ℝ p μ) p μ ≤
      ENNReal.ofReal ε * eLpNorm h 2 μ := by
    calc eLpNorm (P (u + h) - P u - G (u + h) h : Lp ℝ p μ) p μ
        ≤ eLpNorm (A.indicator h) p μ := by
          refine eLpNorm_mono_ae ?_
          filter_upwards [remainder_ae hP hG u h] with a ha
          rw [ha]
          by_cases haA : a ∈ A
          · rw [indicator_of_mem haA]
            exact rem_abs_le _ _
          · rw [indicator_of_notMem haA, norm_zero, norm_le_zero_iff]
            by_contra hne
            simp only [A, mem_union, not_or] at haA
            have h3 : |h a| ≤ δ := not_lt.1 haA.2
            rcases rem_ne_zero h3 hne with k | k
            · exact haA.1.1 ⟨k.1, k.2.trans (min_le_left _ _)⟩
            · refine haA.1.2 ?_
              change 0 < |u a - -1| ∧ |u a - -1| ≤ d2
              rw [sub_neg_eq_add]
              exact ⟨k.1, k.2.trans (min_le_right _ _)⟩
      _ = eLpNorm h p (μ.restrict A) := eLpNorm_indicator_eq_eLpNorm_restrict hA
      _ ≤ eLpNorm h 2 (μ.restrict A) * (μ.restrict A) univ ^ s :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le (Lp.aestronglyMeasurable h).restrict
      _ ≤ eLpNorm h 2 μ * η ^ s := by
          rw [Measure.restrict_apply_univ]
          exact mul_le_mul' (eLpNorm_restrict_le _ _ _ _) (ENNReal.rpow_le_rpow hμA hs0.le)
      _ = _ := by rw [hηs, mul_comm]
  have e2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h)) e1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at e2
  rw [Lp.norm_def, Lp.norm_def]
  exact e2

/-! ### The negative results for `p = 2` -/

lemma exists_pert (hs : HasSmallSets μ) (u : Lp ℝ 2 μ) {f : α → ℝ} (hf : Measurable f) (C : ℝ)
    (hfu : ∀ a, |f a| ≤ |u a| + C) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : Set α, MeasurableSet B ∧ 0 < μ B ∧ MemLp (B.indicator f) 2 μ ∧
      eLpNorm (B.indicator f) 2 μ < ENNReal.ofReal ρ := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  obtain ⟨δ₁, hδ₁, H₁⟩ := (Lp.memLp u).eLpNorm_indicator_le h2 (by norm_num)
    (show 0 < ρ / 4 by positivity)
  obtain ⟨B₀, hB₀, h0, h1⟩ := hs 1 one_pos
  have hc : MemLp (B₀.indicator fun _ => C) 2 μ :=
    memLp_indicator_const 2 hB₀ C (Or.inr (h1.trans ENNReal.one_lt_top).ne)
  obtain ⟨δ₂, hδ₂, H₂⟩ : ∃ δ > 0, ∀ s : Set α, MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
      eLpNorm (s.indicator fun _ => C) 2 μ ≤ ENNReal.ofReal (ρ / 4) := by
    refine ⟨(ρ / 4 / (|C| + 1)) ^ 2, by positivity, fun s hs hμ => ?_⟩
    rw [eLpNorm_indicator_const hs (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    calc ‖C‖ₑ * μ s ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal |C| * ENNReal.ofReal ((ρ / 4 / (|C| + 1)) ^ 2) ^ (1 / (2 : ℝ)) := by
          rw [Real.enorm_eq_ofReal_abs]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hμ (by norm_num))
      _ = ENNReal.ofReal (|C| * (ρ / 4 / (|C| + 1))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity), ← ENNReal.ofReal_mul (abs_nonneg C)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg C]
  obtain ⟨B, hB, hB0, hB1⟩ := hs (min (ENNReal.ofReal δ₁) (ENNReal.ofReal δ₂))
    (lt_min (ENNReal.ofReal_pos.2 hδ₁) (ENNReal.ofReal_pos.2 hδ₂))
  have hlt : eLpNorm (B.indicator f) 2 μ < ENNReal.ofReal ρ := by
    have hum : AEStronglyMeasurable (fun a => |u a|) μ := (Lp.aestronglyMeasurable u).norm
    calc eLpNorm (B.indicator f) 2 μ
        ≤ eLpNorm ((B.indicator fun a => |u a|) + B.indicator fun _ => C) 2 μ := by
          refine eLpNorm_mono_real fun a => ?_
          by_cases ha : a ∈ B
          · simpa [ha] using hfu a
          · simp [ha]
      _ ≤ eLpNorm (B.indicator fun a => |u a|) 2 μ + eLpNorm (B.indicator fun _ => C) 2 μ :=
          eLpNorm_add_le (hum.indicator hB) (aestronglyMeasurable_const.indicator hB) h2
      _ ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4) := by
          refine add_le_add ?_ (H₂ B hB (hB1.le.trans (min_le_right _ _)))
          refine le_trans (eLpNorm_mono fun a => ?_)
            (H₁ B hB (hB1.le.trans (min_le_left _ _)))
          by_cases ha : a ∈ B <;> simp [ha]
      _ = ENNReal.ofReal (ρ / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith)
  exact ⟨B, hB, hB0, ⟨(hf.indicator hB).aestronglyMeasurable, hlt.trans ENNReal.ofReal_lt_top⟩,
    hlt⟩

lemma toLp_norm_lt {f : α → ℝ} (hf : MemLp f 2 μ) {ρ : ℝ} (h : eLpNorm f 2 μ < ENNReal.ofReal ρ) :
    ‖hf.toLp f‖ < ρ := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_lt_of_lt_ofReal h

lemma toLp_norm_pos {f : α → ℝ} (hf : MemLp f 2 μ) {B : Set α} (hB : 0 < μ B)
    (h : ∀ a ∈ B, f a ≠ 0) : 0 < ‖hf.toLp f‖ := by
  rw [norm_pos_iff]
  intro h0
  have h1 : ∀ᵐ a ∂μ, f a = 0 := by
    have h2 := hf.coeFn_toLp
    rw [h0] at h2
    filter_upwards [h2, Lp.coeFn_zero ℝ 2 μ] with a h3 h4
    rw [← h3, h4, Pi.zero_apply]
  exact hB.ne' (measure_mono_null (fun a ha => h a ha) (ae_iff.1 h1))

theorem natural_fails (hs : HasSmallSets μ) {P : Lp ℝ 2 μ → Lp ℝ 2 μ}
    {G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hP : IsClipMap μ 2 P)
    (hG : IsIndicatorMult μ 2 G) (u : Lp ℝ 2 μ) : ¬ IsNewtonDerivAt P G u := by
  rw [newton_iff]
  intro H
  obtain ⟨ρ, hρ, H⟩ := H (1 / 16) (by norm_num)
  have hum := (Lp.stronglyMeasurable u).measurable
  obtain ⟨B, hB, hB0, hm, hlt⟩ := exists_pert hs u (f := fun a => bad (u a) - u a)
    ((bad_meas.comp hum).sub hum) 2 (fun a => bad_le _) hρ
  have h1 := H (hm.toLp _) (toLp_norm_lt hm hlt)
  have h2 : 0 < ‖hm.toLp _‖ := toLp_norm_pos hm hB0 fun a ha => by
    rw [indicator_of_mem ha]; exact bad_pos _
  have h3 : ‖hm.toLp _‖ ≤ 8 * ‖P (u + hm.toLp _) - P u - G (u + hm.toLp _) (hm.toLp _)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [remainder_ae hP hG u (hm.toLp _), hm.coeFn_toLp] with a ha hb
    rw [ha, hb]
    by_cases haB : a ∈ B
    · rw [indicator_of_mem haB]
      exact bad_rem _
    · rw [indicator_of_notMem haB, norm_zero]
      positivity
  linarith

lemma clipMap_lip {P : Lp ℝ 2 μ → Lp ℝ 2 μ} (hP : IsClipMap μ 2 P) : Continuous P := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hP u, hP v, Lp.coeFn_sub (P u) (P v), Lp.coeFn_sub u v] with a h1 h2 h3 h4
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
  exact clip_lip _ _

/-- The points where the error at scale `1/(n+1)` is at most a quarter. -/
def good (P : Lp ℝ 2 μ → Lp ℝ 2 μ) (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (n : ℕ) :
    Set (Lp ℝ 2 μ) :=
  ⋂ v : Lp ℝ 2 μ, {u | 1 / ((n : ℝ) + 1) ≤ ‖v - u‖} ∪
    {u | ‖P v - P u - G v (v - u)‖ ≤ 1 / 4 * ‖v - u‖}

lemma good_closed {P : Lp ℝ 2 μ → Lp ℝ 2 μ} (hP : Continuous P)
    (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (n : ℕ) : IsClosed (good P G n) := by
  refine isClosed_iInter fun v => IsClosed.union ?_ ?_
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma good_interior (hs : HasSmallSets μ) {P : Lp ℝ 2 μ → Lp ℝ 2 μ} (hP : IsClipMap μ 2 P)
    (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (n : ℕ) : interior (good P G n) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  set ρ := min (r / 2) (1 / ((n : ℝ) + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hwm := (Lp.stronglyMeasurable w).measurable
  -- one set on which both perturbations are small
  obtain ⟨B, hB, hB0, hm, hlt⟩ := exists_pert hs w (f := fun a => |w a| + 2)
    (by fun_prop) 2 (fun a => by rw [abs_of_nonneg (by positivity)]) hρ0
  have hmk : MemLp (B.indicator fun a => 1 - w a) 2 μ := by
    refine hm.mono ((measurable_const.sub hwm).indicator hB).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha, indicator_of_mem ha, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ |w a| + 2), abs_le]
      constructor <;> linarith [le_abs_self (w a), neg_abs_le (w a)]
    · simp [ha]
  have hmh : MemLp (B.indicator fun _ => (1 : ℝ)) 2 μ := by
    refine hm.mono (measurable_const.indicator hB).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha, indicator_of_mem ha, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ |w a| + 2), abs_one]
      linarith [abs_nonneg (w a)]
    · simp [ha]
  have hmn := toLp_norm_lt hm hlt
  set k := hmk.toLp _ with hk
  set h := hmh.toLp _ with hh
  have hkn : ‖k‖ < ρ := by
    refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hmn
    filter_upwards [hmk.coeFn_toLp, hm.coeFn_toLp] with a h1 h2
    rw [hk, h1, h2]
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha, indicator_of_mem ha, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ |w a| + 2), abs_le]
      constructor <;> linarith [le_abs_self (w a), neg_abs_le (w a)]
    · simp [ha]
  have hhn : ‖h‖ < ρ := by
    refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hmn
    filter_upwards [hmh.coeFn_toLp, hm.coeFn_toLp] with a h1 h2
    rw [hh, h1, h2]
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha, indicator_of_mem ha, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ |w a| + 2), abs_one]
      linarith [abs_nonneg (w a)]
    · simp [ha]
  have hh0 : 0 < ‖h‖ := toLp_norm_pos hmh hB0 fun a ha => by
    rw [indicator_of_mem ha]; exact one_ne_zero
  have hρ1 : ρ ≤ r / 2 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
  have step : ∀ e : Lp ℝ 2 μ, ‖e‖ = ‖h‖ →
      ‖P (w + k) - P (w + k + e) + G (w + k) e‖ ≤ 1 / 4 * ‖h‖ := by
    intro e he
    have hmem : w + k + e ∈ good P G n := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
      exact (norm_add_le _ _).trans_lt (by rw [he]; linarith)
    have h1 := mem_iInter.1 hmem (w + k)
    have e1 : w + k - (w + k + e) = -e := by abel
    rcases h1 with h1 | h1
    · change _ ≤ ‖w + k - (w + k + e)‖ at h1
      rw [e1, norm_neg, he] at h1
      linarith
    · change ‖P (w + k) - P (w + k + e) - G (w + k) (w + k - (w + k + e))‖ ≤
        1 / 4 * ‖w + k - (w + k + e)‖ at h1
      rwa [e1, norm_neg, he, map_neg, sub_neg_eq_add] at h1
  have s1 := step h rfl
  have s2 := step (-h) (norm_neg h)
  have s3 : ‖(P (w + k) - P (w + k + h)) + (P (w + k) - P (w + k + -h))‖ ≤ 1 / 2 * ‖h‖ := by
    calc _ = ‖(P (w + k) - P (w + k + h) + G (w + k) h) +
          (P (w + k) - P (w + k + -h) + G (w + k) (-h))‖ := by
          rw [map_neg]; congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have s4 : ‖h‖ ≤ ‖(P (w + k) - P (w + k + h)) + (P (w + k) - P (w + k + -h))‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hmk.coeFn_toLp, hmh.coeFn_toLp, hP (w + k), hP (w + k + h), hP (w + k + -h),
      Lp.coeFn_add w k, Lp.coeFn_add (w + k) h, Lp.coeFn_add (w + k) (-h), Lp.coeFn_neg h,
      Lp.coeFn_add (P (w + k) - P (w + k + h)) (P (w + k) - P (w + k + -h)),
      Lp.coeFn_sub (P (w + k)) (P (w + k + h)), Lp.coeFn_sub (P (w + k)) (P (w + k + -h))]
      with a a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha] at a1 a2
      have c1 : k a = 1 - w a := a1
      have c2 : h a = 1 := a2
      have c6 : (w + k) a = 1 := by rw [a6, Pi.add_apply, c1]; ring
      have c7 : (w + k + h) a = 2 := by rw [a7, Pi.add_apply, c6, c2]; norm_num
      have c8 : (w + k + -h) a = 0 := by
        rw [a8, Pi.add_apply, c6, a9, Pi.neg_apply, c2]; norm_num
      rw [b1, Pi.add_apply, b2, b3, Pi.sub_apply, Pi.sub_apply, a3, a4, a5, c6, c7, c8, c2]
      norm_num
    · rw [indicator_of_notMem ha] at a2
      have c2 : h a = 0 := a2
      rw [c2, norm_zero]
      exact norm_nonneg _
  linarith

theorem meagre (hs : HasSmallSets μ) {P : Lp ℝ 2 μ → Lp ℝ 2 μ} (hP : IsClipMap μ 2 P)
    (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : IsMeagre {u | IsNewtonDerivAt P G u} := by
  refine IsMeagre.mono (s := ⋃ n, good P G n) ?_ (isMeagre_iUnion fun n =>
    (((good_closed (clipMap_lip hP) G n).isNowhereDense_iff).2
      (good_interior hs hP G n)).isMeagre)
  intro u hu
  obtain ⟨δ, hδ, H⟩ := newton_iff.1 hu (1 / 4) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.2 ⟨n, mem_iInter.2 fun v => ?_⟩
  by_cases h : 1 / ((n : ℝ) + 1) ≤ ‖v - u‖
  · exact Or.inl h
  · right
    have h1 := H (v - u) ((not_le.1 h).trans hn)
    rwa [add_sub_cancel] at h1

end maps

theorem small_sets (d : ℕ) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : volume Ω ≠ 0) : HasSmallSets (volume.restrict Ω) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro ε hε
  obtain ⟨x, hx, H⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hΩ
  obtain ⟨U, hxU, hU, hlt⟩ := ({x} : Set (EuclideanSpace ℝ (Fin d))).exists_isOpen_lt_of_lt ε
    (μ := volume) (by rwa [measure_singleton])
  refine ⟨U, hU.measurableSet, ?_, (Measure.restrict_apply_le _ _).trans_lt hlt⟩
  rw [Measure.restrict_apply hU.measurableSet]
  exact H _ (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hxU rfl))) self_mem_nhdsWithin)

end OMA.Aux286160c2

open OMA.Aux286160c2

theorem OMA.solution : type_of% @OMA.S_mo_286160_c2.main := by
  refine ⟨fun X Y W _ _ _ _ _ _ f g Gf Gg x h1 h2 h3 h4 => chain f g Gf Gg x h1 h2 h3 h4,
    unbounded_example, fun X Y _ _ _ _ F x => single_point F x, ?_, ?_, small_sets⟩
  · intro α _ μ _ p _ hp
    have hpt : p ≠ ∞ := (hp.trans_le le_top).ne
    have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hpt
    have hp2 : p.toReal ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) hp.le
    obtain ⟨P, hP⟩ := exists_clip (μ := μ) (p := p) fun u =>
      (((Lp.memLp u).mono (clip_meas.comp_aemeasurable
        (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable
        (Eventually.of_forall fun a => clip_abs_le _))).mono_exponent hp.le
    obtain ⟨G, hG, hGb⟩ := exists_mult (μ := μ) (p := p)
      (μ univ ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hp0 hp2))
        (measure_ne_top _ _))
      fun f hf => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le hf
    exact ⟨P, hP, G, hG, ⟨_, hGb⟩, positive hp hP hG⟩
  · intro α _ μ hs
    obtain ⟨P, hP⟩ := exists_clip (μ := μ) (p := 2) fun u =>
      (Lp.memLp u).mono (clip_meas.comp_aemeasurable
        (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable
        (Eventually.of_forall fun a => clip_abs_le _)
    obtain ⟨G, hG, -⟩ := exists_mult (μ := μ) (p := 2) 1 ENNReal.one_ne_top
      fun f _ => (mul_one _).ge
    refine ⟨P, hP, ⟨G, hG, natural_fails hs hP hG⟩, meagre hs hP, ?_⟩
    rintro U hU hne ⟨G', hG'⟩
    exact not_isMeagre_of_isOpen hU hne ((meagre hs hP G').mono hG')
