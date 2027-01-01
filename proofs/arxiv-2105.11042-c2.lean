import OMAStatements.S_arxiv_2105_11042_c2
import Mathlib

namespace OMAProof.S_arxiv_2105_11042_c2

open OMA.S_arxiv_2105_11042_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal

open Set TopologicalSpace

def Good (b : ℝ≥0 → ℝ) : Prop :=
  Continuous b ∧ b 0 = 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ≥0, ∀ s, M ≤ s → |b s| ≤ ε * s

def Line (b : ℝ≥0 → ℝ) (α β : ℝ) : Prop := ∀ s : ℝ≥0, b s ≤ α + β * s

lemma Good.line {b : ℝ≥0 → ℝ} (h : Good b) {ε : ℝ} (hε : 0 < ε) : ∃ β, Line b ε β := by
  obtain ⟨hc, h0, hM⟩ := h
  obtain ⟨M, hM⟩ := hM 1 one_pos
  -- near zero
  have hn : ∀ᶠ s in nhds (0 : ℝ≥0), b s < ε := by
    have := hc.tendsto 0
    rw [h0] at this
    exact this.eventually_lt_const hε
  obtain ⟨d, hd, hd2⟩ := Metric.eventually_nhds_iff.1 hn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).bddAbove_image hc.continuousOn
  refine ⟨max 1 (max C 0 / d), fun s => ?_⟩
  have hs : (0 : ℝ) ≤ s := s.2
  have hm1 := le_max_left 1 (max C 0 / d)
  have hm2 := le_max_right 1 (max C 0 / d)
  by_cases h1 : M ≤ s
  · have := (le_abs_self _).trans (hM s h1)
    nlinarith
  · by_cases h2 : (s : ℝ) < d
    · have : b s < ε := hd2 (by rw [NNReal.dist_eq]; simpa using h2)
      nlinarith
    · push Not at h1 h2
      have h3 : b s ≤ C := hC ⟨s, ⟨zero_le, h1.le⟩, rfl⟩
      have h4 : max C 0 ≤ max C 0 / d * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        exact mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      have h5 := le_max_left C 0
      nlinarith

lemma K_set_ne {b : ℝ≥0 → ℝ} (h : Good b) (t : ℝ≥0) :
    {y | ∃ α β : ℝ, (∀ s : ℝ≥0, b s ≤ α + β * s) ∧ y = α + β * t}.Nonempty := by
  obtain ⟨β, hβ⟩ := h.line one_pos
  exact ⟨_, 1, β, hβ, rfl⟩

lemma K_bdd (b : ℝ≥0 → ℝ) (t : ℝ≥0) :
    BddBelow {y | ∃ α β : ℝ, (∀ s : ℝ≥0, b s ≤ α + β * s) ∧ y = α + β * t} := by
  refine ⟨b t, ?_⟩
  rintro _ ⟨α, β, h, rfl⟩
  exact h t

lemma le_K {b : ℝ≥0 → ℝ} (h : Good b) (t : ℝ≥0) : b t ≤ concaveMajorant b t := by
  refine le_csInf (K_set_ne h t) ?_
  rintro _ ⟨α, β, h, rfl⟩
  exact h t

lemma K_le {b : ℝ≥0 → ℝ} {α β : ℝ} (h : Line b α β) (t : ℝ≥0) :
    concaveMajorant b t ≤ α + β * t := csInf_le (K_bdd b t) ⟨α, β, h, rfl⟩

lemma K_zero {b : ℝ≥0 → ℝ} (h : Good b) : concaveMajorant b 0 = 0 := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨β, hβ⟩ := h.line hε
    simpa using K_le hβ 0
  · have := le_K h 0
    rwa [h.2.1] at this

lemma K_concave {b : ℝ≥0 → ℝ} (h : Good b) : ConcaveOn ℝ≥0 univ (concaveMajorant b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v _ _ huv
  refine le_csInf (K_set_ne h _) ?_
  rintro _ ⟨α, β, hl, rfl⟩
  have h1 := K_le hl x
  have h2 := K_le hl y
  have huv' : (u : ℝ) + v = 1 := by exact_mod_cast huv
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 u.2
  have h4 := mul_le_mul_of_nonneg_left h2 v.2
  have e : α + β * ((u : ℝ) * x + v * y) = u * (α + β * x) + v * (α + β * y) := by
    calc α + β * ((u : ℝ) * x + v * y) = (u + v) * α + β * (u * x + v * y) := by rw [huv', one_mul]
      _ = _ := by ring
  rw [e]
  exact add_le_add h3 h4

lemma three {L : ℝ≥0 → ℝ} (hL : ConcaveOn ℝ≥0 univ L) {r t s : ℝ≥0} (h1 : r < t) (h2 : t < s) :
    ((s : ℝ) - t) * L r + ((t : ℝ) - r) * L s ≤ ((s : ℝ) - r) * L t := by
  have h1' : (r : ℝ) < t := h1
  have h2' : (t : ℝ) < s := h2
  have hd : (0 : ℝ) < s - r := by linarith
  let u : ℝ≥0 := ⟨((s : ℝ) - t) / (s - r), by apply div_nonneg <;> linarith⟩
  let v : ℝ≥0 := ⟨((t : ℝ) - r) / (s - r), by apply div_nonneg <;> linarith⟩
  have huv : u + v = 1 := by
    apply NNReal.eq
    change ((s : ℝ) - t) / (s - r) + ((t : ℝ) - r) / (s - r) = 1
    field_simp; ring
  have ht : u • r + v • s = t := by
    apply NNReal.eq
    change ((s : ℝ) - t) / (s - r) * r + ((t : ℝ) - r) / (s - r) * s = t
    field_simp; ring
  have := hL.2 (mem_univ r) (mem_univ s) zero_le zero_le huv
  rw [ht] at this
  change ((s : ℝ) - t) / (s - r) * L r + ((t : ℝ) - r) / (s - r) * L s ≤ L t at this
  have h3 := mul_le_mul_of_nonneg_left this hd.le
  calc _ = ((s : ℝ) - r) * (((s : ℝ) - t) / (s - r) * L r + ((t : ℝ) - r) / (s - r) * L s) := by
        field_simp
    _ ≤ _ := h3

lemma K_least {b L : ℝ≥0 → ℝ} (h : Good b) (hL : ConcaveOn ℝ≥0 univ L) (hb : ∀ t, b t ≤ L t)
    (t : ℝ≥0) : concaveMajorant b t ≤ L t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [K_zero h, ← h.2.1]; exact hb 0
  have ht0 : 0 < t := pos_iff_ne_zero.2 ht
  let A : Set ℝ := {z | ∃ s : ℝ≥0, t < s ∧ z = (L s - L t) / (s - t)}
  have hkey : ∀ r : ℝ≥0, r < t → ∀ z ∈ A, z ≤ (L t - L r) / (t - r) := by
    rintro r hr _ ⟨s, hs, rfl⟩
    have h3 := three hL hr hs
    have hr' : (r : ℝ) < t := hr
    have hs' : (t : ℝ) < s := hs
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hne : A.Nonempty := ⟨_, t + 1, lt_add_one t, rfl⟩
  have hbd : BddAbove A := ⟨_, hkey 0 ht0⟩
  have hl : Line b (L t - sSup A * t) (sSup A) := by
    intro s
    refine (hb s).trans ?_
    rcases lt_trichotomy s t with h1 | h1 | h1
    · have h1' : (s : ℝ) < t := h1
      have := csSup_le hne (hkey s h1)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · subst h1; linarith
    · have h1' : (t : ℝ) < s := h1
      have := le_csSup hbd ⟨s, h1, rfl⟩
      rw [div_le_iff₀ (by linarith)] at this
      linarith
  have := K_le hl t
  linarith

/-- scaling -/
lemma K_scale (b : ℝ≥0 → ℝ) {k : ℝ} (hk : 0 < k) {c : ℝ≥0} (hc : c ≠ 0) (t : ℝ≥0) :
    concaveMajorant (fun s => k * b (c * s)) t = k * concaveMajorant b (c * t) := by
  unfold concaveMajorant
  rw [← smul_eq_mul k (sInf _), ← Real.sInf_smul_of_nonneg hk.le]
  congr 1
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  ext y
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, β, h, rfl⟩
    refine ⟨_, ⟨α / k, β / (k * c), fun s => ?_, rfl⟩, ?_⟩
    · have h1 := h (c⁻¹ * s)
      rw [mul_inv_cancel_left₀ hc] at h1
      have h2 : b s ≤ (α + β * ((c⁻¹ * s : ℝ≥0) : ℝ)) / k := by rw [le_div_iff₀ hk]; linarith
      refine h2.trans_eq ?_
      push_cast; field_simp
    · rw [smul_eq_mul]; push_cast; field_simp
  · rintro ⟨_, ⟨α, β, h, rfl⟩, rfl⟩
    refine ⟨k * α, k * c * β, fun s => ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (h (c * s)) hk.le
      refine h1.trans_eq ?_
      push_cast; ring
    · rw [smul_eq_mul]; push_cast; ring

noncomputable def inv (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := (t : ℝ) * b (1 / t)

lemma line_inv {b : ℝ≥0 → ℝ} (h : Good b) {α β : ℝ} (hl : Line b α β) : Line (inv b) β α := by
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [inv, NNReal.coe_zero, zero_mul, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := h.2.2 (ε / 2) (by positivity)
    obtain ⟨u, hu⟩ := exists_nat_gt (max (M : ℝ) (max 1 (2 * |α| / ε)))
    have u1 : (M : ℝ) < u := (le_max_left _ _).trans_lt hu
    have u2 : (1 : ℝ) < u := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hu
    have u3 : 2 * |α| / ε < u := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hu
    rw [div_lt_iff₀ hε] at u3
    have h1 := hM (u : ℝ≥0) (by exact_mod_cast u1.le)
    have h2 := hl (u : ℝ≥0)
    have h3 := (abs_le.1 h1).1
    have h4 := le_abs_self α
    simp only [NNReal.coe_natCast] at h1 h2 h3
    by_contra hneg
    push Not at hneg
    nlinarith
  · have hs' : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs
    have h1 := mul_le_mul_of_nonneg_left (hl (1 / s)) hs'.le
    refine h1.trans_eq ?_
    push_cast; field_simp; ring

lemma inv_inv' {b : ℝ≥0 → ℝ} (h : Good b) : inv (inv b) = b := by
  funext s
  rcases eq_or_ne s 0 with rfl | hs
  · simp [inv, h.2.1]
  · have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    simp only [inv, one_div, inv_inv, NNReal.coe_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul]

lemma K_inv {b : ℝ≥0 → ℝ} (h : Good b) (h' : Good (inv b)) (t : ℝ≥0) :
    concaveMajorant (inv b) t = t * concaveMajorant b (1 / t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [K_zero h']; simp
  have ht' : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  unfold concaveMajorant
  rw [← smul_eq_mul (t : ℝ) (sInf _), ← Real.sInf_smul_of_nonneg ht'.le]
  congr 1
  ext y
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, β, hl, rfl⟩
    have := line_inv h' hl
    rw [inv_inv' h] at this
    refine ⟨_, ⟨β, α, this, rfl⟩, ?_⟩
    rw [smul_eq_mul]; push_cast; field_simp; ring
  · rintro ⟨_, ⟨α, β, hl, rfl⟩, rfl⟩
    refine ⟨β, α, line_inv h hl, ?_⟩
    rw [smul_eq_mul]; push_cast; field_simp; ring

/-- a measurable version of the majorant -/
noncomputable def term (p : ℚ × ℚ) (t : ℝ≥0) (b : ℝ≥0 → ℝ) : EReal :=
  open Classical in
  if ∀ n : ℕ, b (denseSeq ℝ≥0 n) ≤ p.1 + p.2 * (denseSeq ℝ≥0 n : ℝ) then
    (((p.1 : ℝ) + p.2 * t : ℝ) : EReal) else ⊤

noncomputable def KQ (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := (⨅ p, term p t b).toReal

lemma KQ_eq {b : ℝ≥0 → ℝ} (h : Good b) (t : ℝ≥0) : KQ b t = concaveMajorant b t := by
  have : (⨅ p, term p t b) = ((concaveMajorant b t : ℝ) : EReal) := by
    apply le_antisymm
    · rw [← EReal.le_of_forall_lt_iff_le]
      intro z hz
      have hz : concaveMajorant b t < z := by exact_mod_cast hz
      obtain ⟨_, ⟨α, β, hl, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (K_set_ne h t) hz
      have ht : (0 : ℝ) ≤ t := t.2
      set e := (z - (α + β * t)) / (1 + t) with he
      have he0 : 0 < e := by rw [he]; apply div_pos <;> linarith
      have he1 : e * (1 + t) = z - (α + β * t) := by rw [he]; field_simp
      obtain ⟨α', a1, a2⟩ := exists_rat_btwn (show α < α + e by linarith)
      obtain ⟨β', b1, b2⟩ := exists_rat_btwn (show β < β + e by linarith)
      refine (iInf_le _ (α', β')).trans ?_
      unfold term
      rw [if_pos]
      · have : (α' : ℝ) + β' * t ≤ z := by nlinarith
        exact_mod_cast this
      · intro n
        have hn : (0 : ℝ) ≤ (denseSeq ℝ≥0 n : ℝ) := (denseSeq ℝ≥0 n).2
        have := hl (denseSeq ℝ≥0 n)
        nlinarith
    · refine le_iInf fun p => ?_
      unfold term
      split_ifs with hp
      · have hl : Line b p.1 p.2 := by
          intro s
          refine (denseRange_denseSeq ℝ≥0).induction_on (p := fun s => b s ≤ p.1 + p.2 * (s : ℝ)) s
            (isClosed_le h.1 (by fun_prop)) hp
        exact_mod_cast K_le hl t
      · exact le_top
  rw [KQ, this, EReal.toReal_coe]

lemma KQ_meas : Measurable KQ := by
  refine measurable_pi_lambda _ fun t => ?_
  refine Measurable.ereal_toReal (Measurable.iInf fun p => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [show {b : ℝ≥0 → ℝ | ∀ n : ℕ, b (denseSeq ℝ≥0 n) ≤ p.1 + p.2 * (denseSeq ℝ≥0 n : ℝ)} =
    ⋂ n : ℕ, {b | b (denseSeq ℝ≥0 n) ≤ p.1 + p.2 * (denseSeq ℝ≥0 n : ℝ)} by ext; simp]
  exact MeasurableSet.iInter fun n => measurableSet_le (measurable_pi_apply _) measurable_const

noncomputable def GG (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := 2 * KQ b t - b t

lemma GG_meas : Measurable GG := by
  refine measurable_pi_lambda _ fun t => ?_
  exact (((measurable_pi_apply t).comp KQ_meas).const_mul 2).sub (measurable_pi_apply t)

section prob
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

lemma path_meas {X : ℝ≥0 → Ω → ℝ} (h : ∀ t, Measurable (X t)) : Measurable fun ω t => X t ω :=
  measurable_pi_lambda _ h

lemma law_eq {X Y : ℝ≥0 → Ω → ℝ} (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t))
    (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P) :
    IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P P := by
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  refine ⟨(path_meas mX).aemeasurable, (path_meas mY).aemeasurable, ?_⟩
  rw [map_eq_iff_forall_finset_map_restrict_eq (path_meas mX).aemeasurable
    (path_meas mY).aemeasurable]
  intro I
  rw [(hX.hasLaw I).map_eq, (hY.hasLaw I).map_eq]

lemma inv_meas {X : ℝ≥0 → Ω → ℝ} (h : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    Measurable fun ω => (t : ℝ) * X (1 / t) ω := (h _).const_mul _

/-- near zero along the dense sequence -/
def nearZero : Set (ℝ≥0 → ℝ) :=
  ⋂ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, {b | (denseSeq ℝ≥0 n : ℝ) < 1 / (m + 1) →
    |b (denseSeq ℝ≥0 n)| ≤ 1 / ((k : ℝ) + 1)}

lemma nearZero_meas : MeasurableSet nearZero := by
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => ?_
  by_cases h : (denseSeq ℝ≥0 n : ℝ) < 1 / (m + 1)
  · simp only [h, true_imp_iff]
    exact measurableSet_le ((measurable_pi_apply _).abs) measurable_const
  · simp only [h, false_imp_iff]
    exact MeasurableSet.univ

lemma nearZero_of_tendsto {b : ℝ≥0 → ℝ} (h : Filter.Tendsto b (nhds 0) (nhds 0)) :
    b ∈ nearZero := by
  simp only [nearZero, mem_iInter, mem_iUnion, Set.mem_ofPred_eq]
  intro k
  obtain ⟨d, hd, h2⟩ := Metric.tendsto_nhds_nhds.1 h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  refine ⟨m, fun n hn => ?_⟩
  have := h2 (x := denseSeq ℝ≥0 n) (by rw [NNReal.dist_eq]; simpa using hn.trans hm)
  rw [Real.dist_eq, sub_zero] at this
  exact this.le

lemma ae_good {B : ℝ≥0 → Ω → ℝ} (mB : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Good (fun t => B t ω) := by
  have h1 : ∀ᵐ ω ∂P, (fun t => B t ω) ∈ nearZero := by
    filter_upwards [hB.tendsto_nhds_zero] with ω h using nearZero_of_tendsto h
  have h2 : ∀ᵐ ω ∂P, (fun t : ℝ≥0 => (t : ℝ) * B (1 / t) ω) ∈ nearZero := by
    have hid := law_eq mB (inv_meas mB) hB.toIsPreBrownianReal hB.toIsPreBrownianReal.inv
    exact hid.ae_mem_snd nearZero_meas h1
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, h2] with ω c0 z0 h2
  refine ⟨c0, z0, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  simp only [nearZero, mem_iInter, mem_iUnion, Set.mem_ofPred_eq] at h2
  obtain ⟨m, hm⟩ := h2 k
  -- all small positive times
  have hall : ∀ t : ℝ≥0, 0 < t → (t : ℝ) < 1 / (m + 1) → |(t : ℝ) * B (1 / t) ω| ≤ 1 / ((k : ℝ) + 1) := by
    intro t ht0 ht
    by_contra hcon
    push Not at hcon
    have hcont : ContinuousAt (fun t : ℝ≥0 => |(t : ℝ) * B (1 / t) ω|) t := by
      refine ContinuousAt.abs (ContinuousAt.mul (by fun_prop) ?_)
      exact ContinuousAt.comp (f := fun t : ℝ≥0 => 1 / t) c0.continuousAt
        (continuousAt_const.div continuousAt_id ht0.ne')
    have e1 : ∀ᶠ s : ℝ≥0 in nhds t, 1 / ((k : ℝ) + 1) < |(s : ℝ) * B (1 / s) ω| :=
      hcont.eventually_const_lt hcon
    have e2 : ∀ᶠ s : ℝ≥0 in nhds t, (s : ℝ) < 1 / (m + 1) :=
      (NNReal.continuous_coe.tendsto t).eventually_lt_const ht
    obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (e1.and e2)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open hUo ⟨t, htU⟩
    have h3 := hU _ hn
    exact absurd (hm n h3.2) (not_le.2 h3.1)
  refine ⟨m + 2, fun s hs => ?_⟩
  have hs' : (m : ℝ) + 2 ≤ s := by exact_mod_cast hs
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsp : (0 : ℝ) < s := by linarith
  have hsp' : 0 < s := by exact_mod_cast hsp
  have hlt : ((1 / s : ℝ≥0) : ℝ) < 1 / ((m : ℝ) + 1) := by
    rw [NNReal.coe_div, NNReal.coe_one]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h3 := hall (1 / s) (by positivity) hlt
  simp only [one_div, inv_inv, NNReal.coe_inv] at h3 hk
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hsp] at h3
  have := mul_le_mul_of_nonneg_left hk.le hsp.le
  linarith

lemma inv_brownian {B : ℝ≥0 → Ω → ℝ} (mB : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) :
    IsBrownianReal (fun (t : ℝ≥0) ω => (t : ℝ) * B (1 / t) ω) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.inv
  cont := by
    filter_upwards [ae_good mB hB] with ω h
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := h.2.2 (ε / 2) (by positivity)
      have hMp : (0 : ℝ) < 1 / (M + 1) := by positivity
      refine ⟨1 / (M + 1), hMp, fun {x} hx => ?_⟩
      rw [NNReal.dist_eq] at hx
      simp only [NNReal.coe_zero, sub_zero, NNReal.abs_eq] at hx
      simp only [NNReal.coe_zero, zero_mul, dist_zero_right, Real.norm_eq_abs]
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa using hε
      · have hxp : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 hx0
        have h1 : M ≤ 1 / x := by
          have : (M : ℝ) ≤ 1 / x := by
            rw [lt_div_iff₀ (by positivity)] at hx
            rw [le_div_iff₀ hxp]; nlinarith
          exact_mod_cast this
        have h2 := hM _ h1
        rw [abs_mul, abs_of_pos hxp]
        have h3 := mul_le_mul_of_nonneg_left h2 hxp.le
        have : (x : ℝ) * (ε / 2 * ((1 / x : ℝ≥0) : ℝ)) = ε / 2 := by push_cast; field_simp
        linarith
    · refine ContinuousAt.mul (by fun_prop) ?_
      exact ContinuousAt.comp (f := fun t : ℝ≥0 => 1 / t) h.1.continuousAt
        (continuousAt_const.div continuousAt_id ht)

lemma twoK_ae {B : ℝ≥0 → Ω → ℝ} (mB : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) :
    (fun ω => GG (fun t => B t ω)) =ᵐ[P] fun ω t => twoKminusB B t ω := by
  filter_upwards [ae_good mB hB] with ω h
  funext t
  simp only [GG, twoKminusB, KQ_eq h]

lemma inv_twoK {B : ℝ≥0 → Ω → ℝ} (mB : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) :
    ScalingAndInversionInvariant P (twoKminusB B) := by
  have mG : ∀ {X : ℝ≥0 → Ω → ℝ}, (∀ t, Measurable (X t)) →
      AEMeasurable (fun ω => GG (fun t => X t ω)) P :=
    fun h => (GG_meas.comp (path_meas h)).aemeasurable
  have hY := IdentDistrib.of_ae_eq (mG mB) (twoK_ae mB hB)
  constructor
  · intro c hc
    have mB' : ∀ t, Measurable (fun ω => (Real.sqrt c)⁻¹ * B (c * t) ω) :=
      fun t => (mB _).const_mul _
    have hB' : IsBrownianReal (fun t ω => (Real.sqrt c)⁻¹ * B (c * t) ω) P := hB.smul hc
    have h1 := (law_eq mB' mB hB'.toIsPreBrownianReal hB.toIsPreBrownianReal).comp GG_meas
    have hk : (0 : ℝ) < (Real.sqrt c)⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hc))
    have h2 : (fun ω => GG (fun t => (Real.sqrt c)⁻¹ * B (c * t) ω)) =ᵐ[P]
        fun ω (t : ℝ≥0) => (Real.sqrt c)⁻¹ * twoKminusB B (c * t) ω := by
      filter_upwards [twoK_ae mB' hB'] with ω h
      rw [h]; funext t
      simp only [twoKminusB]
      rw [K_scale (fun s => B s ω) hk hc t]; ring
    exact ((IdentDistrib.of_ae_eq (mG mB') h2).symm.trans h1).trans hY
  · have hB' := inv_brownian mB hB
    have mB' := inv_meas mB
    have h1 := (law_eq mB' mB hB'.toIsPreBrownianReal hB.toIsPreBrownianReal).comp GG_meas
    have h2 : (fun ω => GG (fun t : ℝ≥0 => (t : ℝ) * B (1 / t) ω)) =ᵐ[P]
        fun ω (t : ℝ≥0) => (t : ℝ) * twoKminusB B (1 / t) ω := by
      filter_upwards [twoK_ae mB' hB', ae_good mB hB, ae_good mB' hB'] with ω h g1 g2
      rw [h]; funext t
      simp only [twoKminusB]
      rw [show (fun s : ℝ≥0 => (s : ℝ) * B (1 / s) ω) = inv (fun t => B t ω) from rfl]
      rw [K_inv g1 g2 t]; ring
    exact ((IdentDistrib.of_ae_eq (mG mB') h2).symm.trans h1).trans hY

noncomputable def NN (x : Fin 5 → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Real.sqrt (∑ i, x i t ^ 2)

lemma NN_meas : Measurable NN := by
  refine measurable_pi_lambda _ fun t => Measurable.sqrt ?_
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply t).comp (measurable_pi_apply i)).pow_const 2)

lemma inv_norm5 {X : Fin 5 → ℝ≥0 → Ω → ℝ} (mX : ∀ i t, Measurable (X i t))
    (hX : ∀ i, IsBrownianReal (X i) P) (hI : iIndepFun (fun i ω t => X i t ω) P) :
    ScalingAndInversionInvariant P (norm5 X) := by
  constructor
  · intro c hc
    have g : Measurable fun (b : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt c)⁻¹ * b (c * t) :=
      measurable_pi_lambda _ fun t => (measurable_pi_apply _).const_mul _
    have h1 := IdentDistrib.pi (fun i => law_eq (fun t => (mX i _).const_mul _) (mX i)
      ((hX i).smul hc).toIsPreBrownianReal (hX i).toIsPreBrownianReal)
      (hI.comp (fun _ => _) fun _ => g) hI
    have h2 := h1.comp NN_meas
    refine Eq.mp ?_ h2
    congr 1
    funext ω t
    simp only [Function.comp, NN, norm5]
    have hk : (0 : ℝ) ≤ (Real.sqrt c)⁻¹ := by positivity
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq hk]
  · have g : Measurable fun (b : ℝ≥0 → ℝ) (t : ℝ≥0) => (t : ℝ) * b (1 / t) :=
      measurable_pi_lambda _ fun t => (measurable_pi_apply _).const_mul _
    have h1 := IdentDistrib.pi (fun i => law_eq (inv_meas (mX i)) (mX i)
      (hX i).toIsPreBrownianReal.inv (hX i).toIsPreBrownianReal)
      (hI.comp (fun _ => _) fun _ => g) hI
    have h2 := h1.comp NN_meas
    refine Eq.mp ?_ h2
    congr 1
    funext ω t
    simp only [Function.comp, NN, norm5]
    have ht : (0 : ℝ) ≤ t := t.2
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq ht]

end prob

theorem final : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω),
    (∀ B : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (B t)) → IsBrownianReal B P →
      (∀ᵐ ω ∂P, ConcaveOn ℝ≥0 Set.univ (concaveMajorant fun t => B t ω) ∧
        (∀ t, B t ω ≤ concaveMajorant (fun t => B t ω) t) ∧
        ∀ L : ℝ≥0 → ℝ, ConcaveOn ℝ≥0 Set.univ L → (∀ t, B t ω ≤ L t) →
          ∀ t, concaveMajorant (fun t => B t ω) t ≤ L t) ∧
      ScalingAndInversionInvariant P (twoKminusB B)) ∧
    (∀ X : Fin 5 → ℝ≥0 → Ω → ℝ, (∀ i t, Measurable (X i t)) → (∀ i, IsBrownianReal (X i) P) →
      iIndepFun (fun i ω t => X i t ω) P → ScalingAndInversionInvariant P (norm5 X)) := by
  intro Ω _ P
  refine ⟨fun B mB hB => ⟨?_, inv_twoK mB hB⟩, fun X mX hX hI => inv_norm5 mX hX hI⟩
  filter_upwards [ae_good mB hB] with ω h
  exact ⟨K_concave h, le_K h, fun L hL hb => K_least h hL hb⟩

end OMAProof.S_arxiv_2105_11042_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_11042_c2.main := @OMAProof.S_arxiv_2105_11042_c2.final
