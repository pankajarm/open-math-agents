import OMAStatements.S_mo_450169_c2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.DenseEmbedding
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open OMA.S_mo_450169_c2 Filter MeasureTheory
open scoped NNReal Topology ENNReal

section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 m} {U : ℝ≥0 → Ω → ℝ}

private def crossing (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (s : Finset ℝ≥0) :=
  {ω | ∃ t ∈ s, a < U t ω}

private lemma grid (hU : Martingale U ℱ μ) (a : ℝ) (s : Finset ℝ≥0) :
    ∀ t : ℝ≥0, (∀ r ∈ s, r ≤ t) → MeasurableSet[ℱ t] (crossing U a s) ∧
      a * μ.real (crossing U a s) ≤ ∫ ω in crossing U a s, U t ω ∂μ := by
  induction s using Finset.induction_on_max with
  | empty => simp [crossing]
  | insert r s hrs ih =>
    intro t ht
    have hrt := ht r (Finset.mem_insert_self r s)
    obtain ⟨hs,hb⟩ := ih r (fun x hx => (hrs x hx).le)
    let N := {ω | a < U r ω} \ crossing U a s
    have hN : MeasurableSet[ℱ r] N :=
      (measurableSet_lt measurable_const (hU.stronglyMeasurable r).measurable).diff hs
    have hN' : MeasurableSet N := ℱ.le r _ hN
    have hd : Disjoint (crossing U a s) N := Set.disjoint_left.mpr (fun _ hw hn => hn.2 hw)
    have he : crossing U a (insert r s) = crossing U a s ∪ N := by
      ext ω
      simp [N, crossing]
      exact or_comm
    have hr : MeasurableSet[ℱ r] (crossing U a s ∪ N) := hs.union hN
    rw [he]
    refine ⟨ℱ.mono hrt _ hr, ?_⟩
    have hn : a * μ.real N ≤ ∫ ω in N, U r ω ∂μ := by
      have h := setIntegral_mono_on (integrable_const (μ := μ) a).integrableOn
        (hU.integrable r).integrableOn hN' (fun ω hw => hw.1.le)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    rw [← hU.setIntegral_eq hrt hr, measureReal_union hd hN',
      setIntegral_union hd hN' (hU.integrable r).integrableOn (hU.integrable r).integrableOn, mul_add]
    exact add_le_add hb hn

private lemma bounded (hU : Martingale U ℱ μ) (hp : ∀ t ω, 0 ≤ U t ω) (d : ℕ → ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ k, U (d k) ω ≤ C := by
  let B := {ω | ¬ ∃ C : ℝ, ∀ k, U (d k) ω ≤ C}
  let E := ∫ ω, U 0 ω ∂μ
  have hE : 0 ≤ E := integral_nonneg (hp 0)
  rw [ae_iff]
  change μ B = 0
  by_contra h
  have hB : 0 < μ.real B := ENNReal.toReal_pos h (measure_ne_top μ _)
  let a := (E + 1) / μ.real B
  have ha : 0 < a := div_pos (by linarith) hB
  have hcross : B ⊆ ⋃ k, {ω | a < U (d k) ω} := by
    intro ω hw
    by_contra hh
    exact hw ⟨a, fun k => le_of_not_gt (fun h' => hh (Set.mem_iUnion.mpr ⟨k,h'⟩))⟩
  have hbound : μ B ≤ ENNReal.ofReal (E / a) := by
    refine (measure_mono hcross).trans ?_
    rw [measure_iUnion_eq_iSup_accumulate]
    apply iSup_le
    intro n
    let s := (Finset.range (n+1)).image d
    let t := s.sup id
    have hsub : Set.accumulate (fun k => {ω | a < U (d k) ω}) n ⊆ crossing U a s := by
      intro ω hw
      obtain ⟨k,hk,hω⟩ := Set.mem_accumulate.mp hw
      exact ⟨d k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩, hω⟩
    refine (measure_mono hsub).trans ?_
    have hfin := (grid hU a s t (fun x hx => Finset.le_sup (f := id) hx)).2
    have hi : (∫ ω, U t ω ∂μ) = E := by
      have hh := hU.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
      simp only [Measure.restrict_univ] at hh
      exact hh.symm
    have hb : a * μ.real (crossing U a s) ≤ E :=
      hfin.trans ((setIntegral_le_integral (hU.integrable t) (ae_of_all μ (hp t))).trans_eq hi)
    have hv : ENNReal.ofReal (μ.real (crossing U a s)) ≤ ENNReal.ofReal (E / a) :=
      ENNReal.ofReal_le_ofReal ((le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hb))
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at hv
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (div_nonneg hE ha.le)] at he
  change μ.real B ≤ E / a at he
  have hb := (le_div_iff₀ ha).mp he
  have hbad : a * μ.real B = E + 1 := div_mul_cancel₀ _ hB.ne'
  nlinarith

end

theorem OMA.solution : type_of% @OMA.S_mo_450169_c2.main := by
  intro Ω m μ hm ℱ X hc
  have sufficient : ∀ (a : ℝ) (A : ℝ → ℝ → ℝ) (b : ℝ → ℝ),
        Continuous (Function.uncurry A) →
        Martingale (compensated X a A) ℱ μ →
        (∀ s, 0 ≤ b s) → IntegrableOn b (Set.Ioi 0) →
        (∀ s x : ℝ, 0 < s → Real.exp s * ((x-a)^2 + A s x) ≤ b s) →
        ∀ᵐ ω ∂μ, rate X a ω := by
    intro a A b hA hM hb hi hle
    let U := compensated X a A + fun (_ : ℝ≥0) (_ : Ω) => ∫ s in Set.Ioi 0, b s
    have hU : Martingale U ℱ μ := hM.add (martingale_const ℱ μ _)
    have dom (t : ℝ≥0) (ω : Ω) : Real.exp t * (X t ω - a)^2 ≤ U t ω := by
      have hc' : Continuous (fun s : ℝ => X s.toNNReal ω) := (hc ω).comp continuous_real_toNNReal
      have hcA : Continuous (fun s : ℝ => A s (X s.toNNReal ω)) :=
        hA.comp (continuous_id.prodMk hc')
      have hd : Continuous (drift X a A ω) := Real.continuous_exp.mul
        (((hc'.sub continuous_const).pow 2).add hcA)
      have hsub : Set.Ioc (0:ℝ) (t:ℝ) ⊆ Set.Ioi 0 := fun _ hs => hs.1
      have hi' : IntegrableOn (drift X a A ω) (Set.Ioc (0:ℝ) (t:ℝ)) :=
        (hd.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have h1 := setIntegral_mono_on hi' (hi.mono_set hsub) measurableSet_Ioc
        (fun s hs => hle s (X s.toNNReal ω) hs.1)
      have h2 := setIntegral_mono_set hi (ae_of_all _ hb) (ae_of_all _ hsub)
      simp only [U, Pi.add_apply, compensated]
      linarith only [h1.trans h2]
    have hp (t : ℝ≥0) (ω : Ω) : 0 ≤ U t ω :=
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).trans (dom t ω)
    filter_upwards [bounded hU hp (TopologicalSpace.denseSeq ℝ≥0)] with ω hω
    obtain ⟨C,hC⟩ := hω
    have hv (t : ℝ≥0) : Real.exp t * (X t ω - a)^2 ≤ C := by
      refine (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on t ?_
        (fun n => (dom _ ω).trans (hC n))
      exact isClosed_le ((Real.continuous_exp.comp continuous_subtype_val).mul
        (((hc ω).sub continuous_const).pow 2)) continuous_const
    refine ⟨⟨C,hv⟩, Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    have ht : Tendsto (fun t : ℝ≥0 => Real.exp t) atTop atTop :=
      Real.tendsto_exp_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    filter_upwards [ht.eventually (eventually_gt_atTop (C / ε^2))] with t h
    rw [Real.dist_eq]
    have hlt := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h
    have hs := lt_of_mul_lt_mul_left ((hv t).trans_lt hlt) (Real.exp_pos _).le
    nlinarith [sq_abs (X t ω - a)]
  refine ⟨sufficient, fun h => sufficient 0 _ (fun s => Real.exp (-s)) ?_ h
    (fun _ => (Real.exp_pos _).le) (integrableOn_exp_neg_Ioi 0) ?_⟩
  · unfold Function.uncurry
    fun_prop
  · intro s x _
    have he : Real.exp s * Real.exp (-(2*s)) = Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (Real.exp_pos s).le
