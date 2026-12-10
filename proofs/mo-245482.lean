import OMAStatements.S_mo_245482
import Mathlib

namespace W231

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ProbabilityTheory

theorem p2a {H : Type*} [DecidableEq H] {n : ℕ} (hn : 0 < n) (x : Fin n → H) :
    ∑ h ∈ Finset.univ.image x, OMA.S_mo_245482.empiricalMass x h = 1 := by
  unfold OMA.S_mo_245482.empiricalMass
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
  have : (n : ℝ) ≠ 0 := by positivity
  simp [this]

theorem p2b {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] [DecidableEq H]
    {n : ℕ} (hn : 0 < n) (x : Fin n → H) (Q : Measure H) [IsProbabilityMeasure Q] :
    (∏ i, Q.real {x i}) ≤ ∏ i, OMA.S_mo_245482.empiricalMass x (x i) := by
  set c : H → ℝ := fun h => ((Finset.univ.filter (fun i => x i = h)).card : ℝ) with hcdef
  have hc : ∀ i, 1 ≤ c (x i) := by
    intro i
    simp only [hcdef]
    exact_mod_cast Finset.card_pos.2 ⟨i, by simp⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have he : ∀ i, OMA.S_mo_245482.empiricalMass x (x i) = c (x i) / n := fun i => rfl
  have hepos : ∀ i, 0 < OMA.S_mo_245482.empiricalMass x (x i) := by
    intro i; rw [he]; have := hc i; positivity
  by_cases h0 : ∃ i, Q.real {x i} = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact Finset.prod_nonneg (fun j _ => (hepos j).le)
  simp only [not_exists] at h0
  set z : Fin n → ℝ := fun i => Q.real {x i} / OMA.S_mo_245482.empiricalMass x (x i) with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => div_nonneg measureReal_nonneg (hepos i).le
  have key : ∑ i, (1 / (n : ℝ)) * z i ≤ 1 := by
    have h1 : ∀ i, (1 / (n : ℝ)) * z i = (fun h => Q.real {h} / c h) (x i) := by
      intro i
      have := hc i
      simp only [hz, he]
      field_simp
    simp_rw [h1]
    rw [Finset.sum_comp (fun h => Q.real {h} / c h) x]
    have h2 : ∀ b ∈ Finset.univ.image x,
        (Finset.univ.filter (fun a => x a = b)).card • (Q.real {b} / c b) = Q.real {b} := by
      intro b hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      have := hc i
      rw [nsmul_eq_mul]
      simp only [hcdef] at this ⊢
      field_simp
    rw [Finset.sum_congr rfl h2, sum_measureReal_singleton]
    exact measureReal_le_one
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (n : ℝ)) z
    (fun i _ => by positivity) (by simp; field_simp) (fun i _ => hz0 i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz0 i)] at amgm
  have hprod : ∏ i, z i ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have := Real.one_lt_rpow hlt (show (0 : ℝ) < 1 / n by positivity)
    linarith
  have hq : ∀ i, Q.real {x i} = z i * OMA.S_mo_245482.empiricalMass x (x i) := by
    intro i; simp only [hz]; field_simp [(hepos i).ne']
  simp_rw [hq]
  rw [Finset.prod_mul_distrib]
  exact mul_le_of_le_one_left (Finset.prod_nonneg (fun j _ => (hepos j).le)) hprod

theorem p3 : ((Measure.dirac false : Measure Bool) ≠ Measure.dirac true ∧
      ∀ n : ℕ, let K₀ := Kernel.const Bool (Measure.pi (fun _ : Fin n => Measure.dirac false));
        (⇑K₀ ∘ₘ Measure.dirac false) = (⇑K₀ ∘ₘ Measure.dirac true)) := by
  refine ⟨?_, fun n => ?_⟩
  · intro h
    have := congrArg (fun μ : Measure Bool => μ {true}) h
    simp at this
  · intro K₀
    rw [Measure.dirac_bind K₀.measurable, Measure.dirac_bind K₀.measurable]
    rfl

theorem hoeff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ψ : Ω → ℝ) (hψ : Measurable ψ) (a : ℝ) (hb : ∀ ω, ψ ω ∈ Set.Icc a (a + 1))
    (h0 : ∫ ω, ψ ω ∂ν = 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin n => ν)).real {z | ε ≤ ∑ i, ψ (z i)} ≤
      Real.exp (-ε ^ 2 / (2 * ((n : ℝ) / 4))) := by
  have hind : iIndepFun (fun i (z : Fin n → Ω) => ψ (z i)) (Measure.pi fun _ => ν) :=
    iIndepFun_pi (fun i => hψ.aemeasurable)
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (fun z => ψ (z i))
      ((‖(a + 1) - a‖₊ / 2) ^ 2) (Measure.pi fun _ => ν) := by
    intro i _
    apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    · exact (hψ.comp (measurable_pi_apply i)).aemeasurable
    · exact ae_of_all _ (fun z => hb (z i))
    · rw [integral_comp_eval (μ := fun _ => ν) hψ.aestronglyMeasurable]
      exact h0
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  refine this.trans (le_of_eq ?_)
  congr 2
  simp
  ring

theorem conv {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
    [MetricSpace H] [BorelSpace H] [SecondCountableTopology H]
    (P : Measure H) [IsProbabilityMeasure P] (g : Kernel H X) [IsMarkovKernel g]
    (K : ∀ n, Kernel H (Fin n → X)) [∀ n, IsMarkovKernel (K n)]
    (hK : ∀ n h, K n h = Measure.pi (fun _ : Fin n => g h))
    (T : ∀ n, (Fin n → X) → H) (hT : ∀ n, Measurable (T n))
    (hc : ∀ᵐ h ∂P, ∀ d : ℝ, 0<d → Tendsto
      (fun n => (Measure.pi (fun _ : Fin n => g h)).real {y | d ≤ dist (T n y) h}) atTop (𝓝 0))
    (f : H → ℝ) (hf : Continuous f) (hf01 : ∀ h, f h ∈ Set.Icc 0 1) :
    Tendsto (fun n => ∫ p, f (T n p.2) ∂(P ⊗ₘ K n)) atTop (𝓝 (∫ h, f h ∂P)) := by
  have hfm : Measurable f := hf.measurable
  have eq : ∀ n, ∫ p, f (T n p.2) ∂(P ⊗ₘ K n) = ∫ h, (∫ y, f (T n y) ∂(K n h)) ∂P := by
    intro n
    exact Measure.integral_compProd (f := fun p => f (T n p.2))
      (Integrable.of_mem_Icc 0 1 ((hfm.comp ((hT n).comp measurable_snd)).aemeasurable)
        (ae_of_all _ (fun p => hf01 _)))
  simp_rw [eq]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact ((hfm.comp (hT n)).stronglyMeasurable.integral_kernel (κ := K n)).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    refine ae_of_all _ (fun h => ?_)
    have := norm_integral_le_of_norm_le_const (μ := K n h) (C := 1) (f := fun y => f (T n y))
      (ae_of_all _ (fun y => by
        have := hf01 (T n y)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]))
    simpa using this
  · filter_upwards [hc] with h hh
    simp_rw [hK]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hf h (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hh δ hδ)) (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have hm := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hm
    set μn := Measure.pi (fun _ : Fin n => g h)
    set S := {y : Fin n → X | δ ≤ dist (T n y) h} with hSdef
    have hS : MeasurableSet S := measurableSet_le measurable_const ((hT n).dist measurable_const)
    have hint : Integrable (fun y => f (T n y)) μn :=
      Integrable.of_mem_Icc 0 1 ((hfm.comp (hT n)).aemeasurable) (ae_of_all _ (fun p => hf01 _))
    rw [Real.dist_eq]
    have h1 : ∫ y, f (T n y) ∂μn - f h = ∫ y, (f (T n y) - f h) ∂μn := by
      rw [integral_sub hint (integrable_const _), integral_const]
      simp
    rw [h1]
    calc |∫ y, (f (T n y) - f h) ∂μn| ≤ ∫ y, |f (T n y) - f h| ∂μn :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, (ε / 2 + S.indicator (fun _ => (1 : ℝ)) y) ∂μn := by
          apply integral_mono (hint.sub (integrable_const _)).abs
            ((integrable_const _).add ((integrable_const 1).indicator hS))
          intro y
          simp only [Pi.add_apply, Pi.sub_apply]
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]
            have a1 := hf01 (T n y)
            have a2 := hf01 h
            rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
          · rw [Set.indicator_of_notMem hy]
            simp only [hSdef, Set.mem_ofPred_eq, not_le] at hy
            have := hδf (T n y) hy
            rw [Real.dist_eq] at this
            linarith
      _ = ε / 2 + μn.real S := by
          rw [integral_add (integrable_const _) ((integrable_const 1).indicator hS),
            integral_const, integral_indicator_const (1 : ℝ) hS]
          simp
      _ < ε := by linarith

end W231

open MeasureTheory ProbabilityTheory Filter Finset in
open scoped Topology ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_245482.main := by
  intro H X _ _ _ _ _ _ P _ g _ K _ hK T hT hc
  refine ⟨?_, fun n hn x => ⟨W231.p2a hn x, fun Q _ => W231.p2b hn x Q⟩, W231.p3⟩
  intro f hf hf01 e he
  have hconv := W231.conv P g K hK T hT hc f hf hf01
  have h1 : ∀ᶠ n in atTop, |∫ p, f (T n p.2) ∂(P ⊗ₘ K n) - ∫ h, f h ∂P| < e / 2 := by
    filter_upwards [Metric.tendsto_nhds.1 hconv (e / 2) (by linarith)] with n hn
    rwa [Real.dist_eq] at hn
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  set μn := ∫ p, f (T n p.2) ∂(P ⊗ₘ K n) with hμn
  set I := ∫ h, f h ∂P
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfm : Measurable f := hf.measurable
  have hφm : Measurable (fun p : H × (Fin n → X) => f (T n p.2)) :=
    hfm.comp ((hT n).comp measurable_snd)
  have hint : Integrable (fun p : H × (Fin n → X) => f (T n p.2)) (P ⊗ₘ K n) :=
    Integrable.of_mem_Icc 0 1 hφm.aemeasurable (ae_of_all _ (fun p => hf01 _))
  have hA := W231.hoeff (P ⊗ₘ K n) (fun p => f (T n p.2) - μn) (hφm.sub measurable_const) (-μn)
    (fun p => by have := hf01 (T n p.2); constructor <;> linarith [this.1, this.2])
    (by rw [integral_sub hint (integrable_const _), integral_const]; simp [μn]) n
    (ε := n * (e / 2)) (by positivity)
  have hB := W231.hoeff (P ⊗ₘ K n) (fun p => μn - f (T n p.2)) (measurable_const.sub hφm) (μn - 1)
    (fun p => by have := hf01 (T n p.2); constructor <;> linarith [this.1, this.2])
    (by rw [integral_sub (integrable_const _) hint, integral_const]; simp [μn]) n
    (ε := n * (e / 2)) (by positivity)
  have hexp : Real.exp (-(n * (e / 2)) ^ 2 / (2 * ((n : ℝ) / 4))) = Real.exp (-2 * n * (e / 2) ^ 2) := by
    congr 1
    field_simp
    ring
  rw [hexp] at hA hB
  unfold OMA.S_mo_245482.panel
  set A := {z : Fin n → H × (Fin n → X) | n * (e / 2) ≤ ∑ i, (f (T n (z i).2) - μn)}
  set B := {z : Fin n → H × (Fin n → X) | n * (e / 2) ≤ ∑ i, (μn - f (T n (z i).2))}
  have hsub : {z | e ≤ |OMA.S_mo_245482.fittedMean (T n) f z - I|} ⊆ A ∪ B := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    unfold OMA.S_mo_245482.fittedMean at hz
    set s := ∑ i, f (T n (z i).2)
    have hsA : ∑ i, (f (T n (z i).2) - μn) = s - n * μn := by
      rw [Finset.sum_sub_distrib]; simp [s]
    have hsB : ∑ i, (μn - f (T n (z i).2)) = n * μn - s := by
      rw [Finset.sum_sub_distrib]; simp [s]
    have h2 := abs_lt.1 hn
    have hnpos : (0 : ℝ) < n := by linarith
    rcases le_abs'.1 hz with h | h
    · right
      show n * (e / 2) ≤ ∑ i, (μn - f (T n (z i).2))
      rw [hsB]
      have : s / n ≤ μn - e / 2 := by linarith
      rw [div_le_iff₀ hnpos] at this
      nlinarith
    · left
      show n * (e / 2) ≤ ∑ i, (f (T n (z i).2) - μn)
      rw [hsA]
      have : μn + e / 2 ≤ s / n := by linarith
      rw [le_div_iff₀ hnpos] at this
      nlinarith
  calc (Measure.pi fun _ : Fin n => P ⊗ₘ K n).real {z | e ≤ |OMA.S_mo_245482.fittedMean (T n) f z - I|}
      ≤ (Measure.pi fun _ : Fin n => P ⊗ₘ K n).real (A ∪ B) := measureReal_mono hsub
    _ ≤ (Measure.pi fun _ : Fin n => P ⊗ₘ K n).real A + (Measure.pi fun _ : Fin n => P ⊗ₘ K n).real B :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * n * (e / 2) ^ 2) := by linarith

