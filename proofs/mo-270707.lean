import OMAStatements.S_mo_270707
import Mathlib

namespace OMA.W250_270707

open MeasureTheory ProbabilityTheory

theorem sum_fin_val (D : ℕ) (hD : 0 < D) :
    (∑ k : Fin D, ((k.val : ℕ) : ℝ)) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
  have h1 : (∑ k : Fin D, ((k.val : ℕ) : ℝ)) = ((∑ k ∈ Finset.range D, k : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun k => (k : ℝ))]
  have h2 := Finset.sum_range_id_mul_two D
  rw [h1]
  have h3 : ((∑ k ∈ Finset.range D, k : ℕ) : ℝ) * 2 = (D : ℝ) * ((D : ℝ) - 1) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp
  linarith

theorem mean_unif (D : ℕ) (hD : 0 < D) :
    ∫ k, ((k : Fin D).val : ℝ) ∂(uniformOn (Set.univ : Set (Fin D))) = ((D : ℝ) - 1) / 2 := by
  rw [integral_fintype]
  · have : ∀ k : Fin D, (uniformOn (Set.univ : Set (Fin D))).real {k} = 1 / (D : ℝ) := by
      intro k
      simp [measureReal_def, uniformOn_univ]
    simp only [this, smul_eq_mul]
    rw [← Finset.mul_sum, sum_fin_val D hD]
    have : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  · exact Integrable.of_finite

theorem part1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ) (hn : 0 < n) (hD : 0 < D)
      (X : Fin n → Ω → Fin D) (ε : ℝ) (hε : 0 ≤ ε)
      (hlaw : ∀ i, HasLaw (X i) (uniformOn Set.univ) P)
      (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) :
      P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases hbig : 1 ≤ 16 * (ε + (D : ℝ)^2) / n
  · calc _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbig
  push Not at hbig
  rw [div_lt_one hnr] at hbig
  set g : Fin D → ℝ := fun k => ((k.val : ℕ) : ℝ) with hg
  have gm : Measurable g := measurable_of_finite g
  let Y : Fin n → Ω → ℝ := fun i => g ∘ X i
  have Ym : ∀ i, AEMeasurable (Y i) P := fun i => gm.comp_aemeasurable (hlaw i).aemeasurable
  have Ybd : ∀ i, ∀ ω, Y i ω ∈ Set.Icc (0 : ℝ) D := by
    intro i ω
    simp only [Y, Function.comp, hg, Set.mem_Icc]
    exact ⟨by positivity, by exact_mod_cast (X i ω).isLt.le⟩
  have YL : ∀ i, MemLp (Y i) 2 P := fun i =>
    memLp_of_bounded (Filter.Eventually.of_forall (Ybd i)) (Ym i).aestronglyMeasurable 2
  have Ymean : ∀ i, P[Y i] = ((D : ℝ) - 1) / 2 := by
    intro i
    rw [(hlaw i).integral_comp gm.aestronglyMeasurable]
    exact mean_unif D hD
  have Yvar : ∀ i, variance (Y i) P ≤ (D : ℝ) ^ 2 := by
    intro i
    have := variance_le_sq_of_bounded (Filter.Eventually.of_forall (Ybd i)) (Ym i)
    have h2 : (((D : ℝ) - 0) / 2) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
    linarith
  let S : Ω → ℝ := ∑ i, Y i
  have hS : ∀ ω, S ω = ∑ i, ((X i ω).val : ℝ) := by
    intro ω
    simp [S, Y, hg]
  have SL : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => YL i)
  have Smean : P[S] = (n : ℝ) * (((D : ℝ) - 1) / 2) := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (YL i).integrable (by norm_num))]
    simp [Ymean]
  have Svar : variance S P ≤ n * (D : ℝ) ^ 2 := by
    have : variance S P = ∑ i, variance (Y i) P := by
      apply IndepFun.variance_sum (fun i _ => YL i)
      intro i _ j _ hij
      exact (hind i j hij).comp gm gm
    rw [this]
    calc ∑ i, variance (Y i) P ≤ ∑ _i : Fin n, (D : ℝ) ^ 2 := Finset.sum_le_sum (fun i _ => Yvar i)
      _ = _ := by simp
  have hsub : {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ⊆
      {ω | (n : ℝ) / 4 ≤ |S ω - P[S]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hS ω, Smean]
    have hεs : ε < (n : ℝ) / 16 := by nlinarith
    rw [abs_le] at hω
    rw [le_abs]
    left
    linarith [hω.1, hω.2]
  calc P _ ≤ P {ω | (n : ℝ) / 4 ≤ |S ω - P[S]|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (variance S P / ((n : ℝ) / 4) ^ 2) :=
        meas_ge_le_variance_div_sq SL (by positivity)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ (by positivity) hnr]
        have hv0 : 0 ≤ variance S P := variance_nonneg _ _
        nlinarith

end OMA.W250_270707

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  refine ⟨fun Ω _ P _ n D hn hD X ε hε hl hi => OMA.W250_270707.part1 Ω P n D hn hD X ε hε hl hi, ?_⟩
  intro n hn
  refine ⟨fun _ => id, fun _ => HasLaw.id, ?_⟩
  have hset : {ω : Fin 2 | (∑ _i : Fin n, ((id ω : Fin 2).val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
    ext ω
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    fin_cases ω <;> simp [hnr]
  simp only
  rw [hset, uniformOn_univ]
  simp
