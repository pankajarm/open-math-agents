import OMAStatements.S_mo_252872_c2
import Mathlib

namespace W6P252872

open OMA.S_mo_252872_c2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- `Y` is a martingale for `𝓕` and, almost surely, its path is bounded by a constant that does
not depend on the sample point. -/
def IsBoundedMartingale {Ω : Type} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  Martingale Y 𝓕 P ∧ ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ K

/-- essentially bounded -/
def Bd (P : Measure Ω) (Z : Ω → ℝ) : Prop := ∃ C : ℝ, ∀ᵐ ω ∂P, |Z ω| ≤ C

omit [IsProbabilityMeasure P] in
lemma Bd.sub {Z W : Ω → ℝ} (h : Bd P Z) (h' : Bd P W) : Bd P (fun ω => Z ω - W ω) := by
  obtain ⟨C, hC⟩ := h; obtain ⟨D, hD⟩ := h'
  exact ⟨C + D, by filter_upwards [hC, hD] with ω a b using (abs_sub _ _).trans (add_le_add a b)⟩

omit [IsProbabilityMeasure P] in
lemma Bd.add {Z W : Ω → ℝ} (h : Bd P Z) (h' : Bd P W) : Bd P (fun ω => Z ω + W ω) := by
  obtain ⟨C, hC⟩ := h; obtain ⟨D, hD⟩ := h'
  exact ⟨C + D, by filter_upwards [hC, hD] with ω a b using (abs_add_le _ _).trans (add_le_add a b)⟩

omit [IsProbabilityMeasure P] in
lemma Bd.mul {Z W : Ω → ℝ} (h : Bd P Z) (h' : Bd P W) : Bd P (fun ω => Z ω * W ω) := by
  obtain ⟨C, hC⟩ := h; obtain ⟨D, hD⟩ := h'
  refine ⟨C * D, ?_⟩
  filter_upwards [hC, hD] with ω a b
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

omit [IsProbabilityMeasure P] in
lemma Bd.const (c : ℝ) : Bd P (fun _ => c) := ⟨|c|, by simp⟩

lemma Bd.int {Z : Ω → ℝ} (h : Bd P Z) (hm : AEStronglyMeasurable Z P) : Integrable Z P := by
  obtain ⟨C, hC⟩ := h
  exact Integrable.of_bound hm C (by simpa using hC)

lemma orth {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hb : ∀ t, Bd P (M t)) {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ}
    (hZ : StronglyMeasurable[𝓕 s] Z) (hZb : Bd P Z) :
    ∫ ω, Z ω * (M t ω - M s ω) ∂P = 0 := by
  have hZm : AEStronglyMeasurable Z P := (hZ.mono (𝓕.le s)).aestronglyMeasurable
  have hi : Integrable (M t - M s) P := (hM.integrable t).sub (hM.integrable s)
  have hZi : Integrable (Z * (M t - M s)) P :=
    (hZb.mul ((hb t).sub (hb s))).int (hZm.mul hi.1)
  have h1 : P[Z * (M t - M s) | 𝓕 s] =ᵐ[P] Z * P[M t - M s | 𝓕 s] :=
    condExp_mul_of_stronglyMeasurable_left hZ hZi hi
  have h2 : P[M t - M s | 𝓕 s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (𝓕 s), hM.2 s t hst,
      hM.2 s s le_rfl] with ω a b c
    rw [a, Pi.sub_apply, b, c]; simp
  have h3 := integral_condExp (μ := P) (𝓕.le s) (f := Z * (M t - M s))
  have h4 : ∫ ω, (P[Z * (M t - M s) | 𝓕 s]) ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · filter_upwards [h1, h2] with ω a b
      rw [a, Pi.mul_apply, b]; simp
  rw [h4] at h3
  exact h3.symm

/-- partition points -/
noncomputable def pt (t : ℝ≥0) (m i : ℕ) : ℝ≥0 := t * (i : ℝ≥0) / m

lemma pt_mono (t : ℝ≥0) (m : ℕ) : Monotone (pt t m) := by
  intro i j h
  unfold pt
  gcongr

/-- the compensated square increment -/
noncomputable def D (Y N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m i : ℕ) (ω : Ω) : ℝ :=
  (N (pt t m (i + 1)) ω - N (pt t m i) ω)
    - 2 * (Y (pt t m i) ω * (Y (pt t m (i + 1)) ω - Y (pt t m i) ω))

section core
variable {𝓕 : Filtration ℝ≥0 mΩ} {Y N : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma D_bd (hYb : ∀ t, Bd P (Y t)) (hNb : ∀ t, Bd P (N t)) (t : ℝ≥0) (m i : ℕ) :
    Bd P (D Y N t m i) :=
  ((hNb _).sub (hNb _)).sub ((Bd.const 2).mul ((hYb _).mul ((hYb _).sub (hYb _))))

omit [IsProbabilityMeasure P] in
lemma D_meas (hY : Martingale Y 𝓕 P) (hN : Martingale N 𝓕 P) (t : ℝ≥0) (m i : ℕ) :
    StronglyMeasurable[𝓕 (pt t m (i + 1))] (D Y N t m i) := by
  have a : StronglyMeasurable[𝓕 (pt t m (i + 1))] (Y (pt t m i)) :=
    (hY.1 _).mono (𝓕.mono (pt_mono t m (Nat.le_succ i)))
  have b : StronglyMeasurable[𝓕 (pt t m (i + 1))] (N (pt t m i)) :=
    (hN.1 _).mono (𝓕.mono (pt_mono t m (Nat.le_succ i)))
  exact ((hN.1 _).sub b).sub ((a.mul ((hY.1 _).sub a)).const_mul 2)

lemma sumD_meas (hY : Martingale Y 𝓕 P) (hN : Martingale N 𝓕 P) (t : ℝ≥0) (m k : ℕ) :
    StronglyMeasurable[𝓕 (pt t m k)] (fun ω => ∑ i ∈ Finset.range k, D Y N t m i ω) := by
  refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
  exact (D_meas hY hN t m i).mono (𝓕.mono (pt_mono t m (Finset.mem_range.1 hi)))

omit [IsProbabilityMeasure P] in
lemma sumD_bd (hYb : ∀ t, Bd P (Y t)) (hNb : ∀ t, Bd P (N t)) (t : ℝ≥0) (m k : ℕ) :
    Bd P (fun ω => ∑ i ∈ Finset.range k, D Y N t m i ω) := by
  induction k with
  | zero => simpa using Bd.const 0
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (D_bd hYb hNb t m k)

lemma D_orth (hY : Martingale Y 𝓕 P) (hN : Martingale N 𝓕 P) (hYb : ∀ t, Bd P (Y t))
    (hNb : ∀ t, Bd P (N t)) (t : ℝ≥0) (m k : ℕ) {Z : Ω → ℝ}
    (hZ : StronglyMeasurable[𝓕 (pt t m k)] Z) (hZb : Bd P Z) :
    ∫ ω, Z ω * D Y N t m k ω ∂P = 0 := by
  have hle := pt_mono t m (Nat.le_succ k)
  have h1 := orth hN hNb hle hZ hZb
  have h2 := orth hY hYb hle (hZ.mul (hY.1 (pt t m k))) (hZb.mul (hYb _))
  have hZm : AEStronglyMeasurable Z P := (hZ.mono (𝓕.le _)).aestronglyMeasurable
  have i1 : Integrable (fun ω => Z ω * (N (pt t m (k + 1)) ω - N (pt t m k) ω)) P :=
    (hZb.mul ((hNb _).sub (hNb _))).int
      (hZm.mul ((hN.integrable _).1.sub (hN.integrable _).1))
  have i2 : Integrable (fun ω => (Z * Y (pt t m k)) ω *
      (Y (pt t m (k + 1)) ω - Y (pt t m k) ω)) P :=
    ((hZb.mul (hYb _)).mul ((hYb _).sub (hYb _))).int
      ((hZm.mul (hY.integrable _).1).mul ((hY.integrable _).1.sub (hY.integrable _).1))
  calc ∫ ω, Z ω * D Y N t m k ω ∂P
      = ∫ ω, (Z ω * (N (pt t m (k + 1)) ω - N (pt t m k) ω)
          - 2 * ((Z * Y (pt t m k)) ω * (Y (pt t m (k + 1)) ω - Y (pt t m k) ω))) ∂P := by
        congr 1; ext ω; simp only [D, Pi.mul_apply]; ring
    _ = 0 := by
        rw [integral_sub i1 (i2.const_mul 2), integral_const_mul, h1]
        erw [h2]; simp

lemma sq_sum (hY : Martingale Y 𝓕 P) (hN : Martingale N 𝓕 P) (hYb : ∀ t, Bd P (Y t))
    (hNb : ∀ t, Bd P (N t)) (t : ℝ≥0) (m k : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range k, D Y N t m i ω) ^ 2 ∂P =
      ∫ ω, ∑ i ∈ Finset.range k, D Y N t m i ω ^ 2 ∂P := by
  have hDm : ∀ i, AEStronglyMeasurable (D Y N t m i) P := fun i =>
    ((D_meas hY hN t m i).mono (𝓕.le _)).aestronglyMeasurable
  have hSm : ∀ k, AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range k, D Y N t m i ω) P :=
    fun k => ((sumD_meas hY hN t m k).mono (𝓕.le _)).aestronglyMeasurable
  have hi2 : ∀ i, Integrable (fun ω => D Y N t m i ω ^ 2) P := fun i => by
    have := ((D_bd hYb hNb t m i).mul (D_bd hYb hNb t m i)).int ((hDm i).mul (hDm i))
    simpa [pow_two] using this
  induction k with
  | zero => simp
  | succ k ih =>
    have hS := sumD_bd hYb hNb t m k
    have hSS : Integrable (fun ω => (∑ i ∈ Finset.range k, D Y N t m i ω) ^ 2) P := by
      have := (hS.mul hS).int ((hSm k).mul (hSm k))
      simpa [pow_two] using this
    have hSD := (hS.mul (D_bd hYb hNb t m k)).int ((hSm k).mul (hDm k))
    have h0 := D_orth hY hN hYb hNb t m k (sumD_meas hY hN t m k) hS
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_finsetSum _ (fun i _ => hi2 i)) (hi2 k), ← ih]
    calc _ = ∫ ω, ((∑ i ∈ Finset.range k, D Y N t m i ω) ^ 2
          + 2 * ((∑ i ∈ Finset.range k, D Y N t m i ω) * D Y N t m k ω)
          + D Y N t m k ω ^ 2) ∂P := by congr 1; ext ω; ring
      _ = _ := by
        have e1 := integral_add (hSS.add (hSD.const_mul 2)) (hi2 k)
        have e2 := integral_add hSS (hSD.const_mul 2)
        simp only [Pi.add_apply] at e1
        rw [e1, e2, integral_const_mul, h0]; simp

/-- largest increment over the partition -/
noncomputable def osc (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0 :=
  (Finset.range m).sup fun i => ‖Z (pt t m (i + 1)) ω - Z (pt t m i) ω‖₊

omit mΩ in
lemma le_osc (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) {i : ℕ} (hi : i < m) :
    |Z (pt t m (i + 1)) ω - Z (pt t m i) ω| ≤ osc Z t m ω := by
  have := Finset.le_sup (f := fun i => ‖Z (pt t m (i + 1)) ω - Z (pt t m i) ω‖₊)
    (Finset.mem_range.2 hi)
  exact_mod_cast this

omit mΩ in
lemma osc_le (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s, |Z s ω| ≤ K) : (osc Z t m ω : ℝ) ≤ 2 * K := by
  have : osc Z t m ω ≤ (2 * K).toNNReal := by
    refine Finset.sup_le (fun i _ => ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    exact (abs_sub _ _).trans (by linarith [h (pt t m (i + 1)), h (pt t m i)])
  have h2 := NNReal.coe_le_coe.2 this
  rwa [Real.coe_toNNReal _ (by positivity)] at h2

omit mΩ in
lemma osc_tendsto (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (h : Continuous fun s => Z s ω) :
    Tendsto (fun m => (osc Z t m ω : ℝ)) atTop (𝓝 0) := by
  have huc : UniformContinuousOn (fun s => Z s ω) (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous h.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := huc (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨M + 1, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmem : ∀ i, i ≤ m → pt t m i ∈ Set.Icc 0 t := by
    intro i hi
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_le_coe]
    simp only [pt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    rw [div_le_iff₀ hm0]
    have : (i : ℝ) ≤ m := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_left this t.2
  have hle : osc Z t m ω ≤ (ε / 2).toNNReal := by
    refine Finset.sup_le (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have := hd _ (hmem (i + 1) hi') _ (hmem i hi'.le) (by
      rw [NNReal.dist_eq]
      simp only [pt, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
      have e : (t : ℝ) * ((i + 1 : ℕ) : ℝ) / m - t * i / m = t / m := by push_cast; ring
      rw [e, abs_of_nonneg (by positivity), div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hδ] at hM
      have h1 : (M : ℝ) ≤ m := by
        have : M ≤ m := by omega
        exact_mod_cast this
      nlinarith)
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact this.le
  have h2 : (osc Z t m ω : ℝ) ≤ ε / 2 := by
    have h3 := NNReal.coe_le_coe.2 hle
    rwa [Real.coe_toNNReal _ (by positivity)] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  linarith

lemma osc_meas (Z : ℝ≥0 → Ω → ℝ) (hZ : ∀ s, StronglyMeasurable (Z s)) (t : ℝ≥0) (m : ℕ) :
    Measurable (fun ω => (osc Z t m ω : ℝ)) := by
  have : Measurable (osc Z t m) := by
    have hg : ∀ u : Finset ℕ, Measurable (fun ω => u.sup
        fun i => ‖Z (pt t m (i + 1)) ω - Z (pt t m i) ω‖₊) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        simp only [Finset.sup_insert]
        exact (((hZ _).measurable.sub (hZ _).measurable).nnnorm).sup ih
    exact hg _
  exact this.coe_nnreal_real

lemma core (hY : Martingale Y 𝓕 P) (hN : Martingale N 𝓕 P) {K : ℝ}
    (hYb : ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ K) (hNb : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ K)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω)
    (hBc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω ^ 2 - N t ω)
    (hBm : ∀ᵐ ω ∂P, Monotone fun t => Y t ω ^ 2 - N t ω) (t : ℝ≥0) :
    Tendsto (fun m => ∫ ω, (∑ i ∈ Finset.range m, D Y N t m i ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hK : 0 ≤ K := by
    obtain ⟨ω, h⟩ := hYb.exists
    exact (abs_nonneg _).trans (h 0)
  have hYb' : ∀ t, Bd P (Y t) := fun t => ⟨K, by filter_upwards [hYb] with ω h using h t⟩
  have hNb' : ∀ t, Bd P (N t) := fun t => ⟨K, by filter_upwards [hNb] with ω h using h t⟩
  let B : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω ^ 2 - N t ω
  let L : ℝ := K ^ 2 + K
  have hL : 0 ≤ L := by positivity
  have hBb : ∀ᵐ ω ∂P, ∀ t, |B t ω| ≤ L := by
    filter_upwards [hYb, hNb] with ω a b t
    refine (abs_sub _ _).trans (add_le_add ?_ (b t))
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (a t) 2
  let R : ℕ → Ω → ℝ := fun m ω =>
    2 * ((osc Y t m ω : ℝ) ^ 2) ^ 2 + 4 * L * (osc Y t m ω : ℝ) ^ 2 + 4 * L * (osc B t m ω : ℝ)
  have hYm : ∀ s, StronglyMeasurable (Y s) := fun s => (hY.1 s).mono (𝓕.le s)
  have hNm : ∀ s, StronglyMeasurable (N s) := fun s => (hN.1 s).mono (𝓕.le s)
  have hBms : ∀ s, StronglyMeasurable (B s) := fun s => ((hYm s).pow 2).sub (hNm s)
  have hRm : ∀ m, AEStronglyMeasurable (R m) P := fun m => by
    have a := osc_meas Y hYm t m
    have b := osc_meas B hBms t m
    exact ((((a.pow_const 2).pow_const 2).const_mul 2).add
      ((a.pow_const 2).const_mul (4 * L)) |>.add (b.const_mul (4 * L))).aestronglyMeasurable
  have hRb : ∀ m, ∀ᵐ ω ∂P, ‖R m ω‖ ≤ 2 * ((2 * K) ^ 2) ^ 2 + 4 * L * (2 * K) ^ 2
      + 4 * L * (2 * L) := fun m => by
    filter_upwards [hYb, hBb] with ω a b
    have a' := osc_le Y t m ω hK a
    have b' := osc_le B t m ω hL b
    have a0 : (0 : ℝ) ≤ osc Y t m ω := NNReal.coe_nonneg _
    have b0 : (0 : ℝ) ≤ osc B t m ω := NNReal.coe_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [R]
    gcongr
  have hRi : ∀ m, Integrable (R m) P := fun m => Integrable.of_bound (hRm m) _ (hRb m)
  have hR0 : Tendsto (fun m => ∫ ω, R m ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := R) (f := fun _ => (0 : ℝ))
      _ hRm (integrable_const _) hRb (by
        filter_upwards [hYc, hBc] with ω a b
        have a' := osc_tendsto Y t ω a
        have b' := osc_tendsto B t ω b
        have := ((((a'.pow 2).pow 2).const_mul 2).add ((a'.pow 2).const_mul (4 * L))).add
          (b'.const_mul (4 * L))
        simpa [R] using this)
    simpa using this
  have hDm : ∀ m i, AEStronglyMeasurable (D Y N t m i) P := fun m i =>
    ((D_meas hY hN t m i).mono (𝓕.le _)).aestronglyMeasurable
  have hi2 : ∀ m i, Integrable (fun ω => D Y N t m i ω ^ 2) P := fun m i => by
    have := ((D_bd hYb' hNb' t m i).mul (D_bd hYb' hNb' t m i)).int ((hDm m i).mul (hDm m i))
    simpa [pow_two] using this
  have hmain : ∀ m, ∫ ω, (∑ i ∈ Finset.range m, D Y N t m i ω) ^ 2 ∂P ≤ 2 * ∫ ω, R m ω ∂P := by
    intro m
    have hS := sumD_bd hYb' hNb' t m m
    have hSm : AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range m, D Y N t m i ω) P :=
      ((sumD_meas hY hN t m m).mono (𝓕.le _)).aestronglyMeasurable
    have hSS : Integrable (fun ω => (∑ i ∈ Finset.range m, D Y N t m i ω) ^ 2) P := by
      have := (hS.mul hS).int (hSm.mul hSm)
      simpa [pow_two] using this
    have hle : ∫ ω, ∑ i ∈ Finset.range m, D Y N t m i ω ^ 2 ∂P ≤
        ∫ ω, ((1 / 2) * (∑ i ∈ Finset.range m, D Y N t m i ω) ^ 2 + R m ω) ∂P := by
      refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi2 m i))
        ((hSS.const_mul _).add (hRi m)) ?_
      filter_upwards [hBb, hBm] with ω hb hmon
      set a : ℝ := ((osc Y t m ω : ℝ≥0) : ℝ)
      set b : ℝ := ((osc B t m ω : ℝ≥0) : ℝ)
      have a0 : (0 : ℝ) ≤ a := NNReal.coe_nonneg _
      have b0 : (0 : ℝ) ≤ b := NNReal.coe_nonneg _
      let dY : ℕ → ℝ := fun i => Y (pt t m (i + 1)) ω - Y (pt t m i) ω
      let dB : ℕ → ℝ := fun i => B (pt t m (i + 1)) ω - B (pt t m i) ω
      have hD : ∀ i, D Y N t m i ω = dY i ^ 2 - dB i := by
        intro i; simp only [D, dY, dB, B]; ring
      have hdB : ∀ i, 0 ≤ dB i := fun i => sub_nonneg.2 (hmon (pt_mono t m (Nat.le_succ i)))
      have hT : ∑ i ∈ Finset.range m, dB i ≤ 2 * L := by
        rw [Finset.sum_range_sub (fun i => B (pt t m i) ω)]
        have := abs_le.1 (hb (pt t m m)); have := abs_le.1 (hb (pt t m 0)); linarith
      have h1 : ∑ i ∈ Finset.range m, D Y N t m i ω ^ 2 ≤
          2 * a ^ 2 * ∑ i ∈ Finset.range m, dY i ^ 2 + 2 * b * ∑ i ∈ Finset.range m, dB i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        have e1 : dY i ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_osc Y t m ω hi') 2
        have e2 : dB i ≤ b := (le_abs_self _).trans (le_osc B t m ω hi')
        rw [hD]
        nlinarith [sq_nonneg (dY i ^ 2 + dB i), sq_nonneg (dY i), hdB i,
          mul_le_mul_of_nonneg_right e1 (sq_nonneg (dY i)), mul_le_mul_of_nonneg_right e2 (hdB i)]
      have h2 : ∑ i ∈ Finset.range m, dY i ^ 2 =
          ∑ i ∈ Finset.range m, D Y N t m i ω + ∑ i ∈ Finset.range m, dB i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by rw [hD]; ring)
      rw [h2] at h1
      have hT0 : 0 ≤ ∑ i ∈ Finset.range m, dB i := Finset.sum_nonneg (fun i _ => hdB i)
      change _ ≤ 1 / 2 * _ + (2 * (a ^ 2) ^ 2 + 4 * L * a ^ 2 + 4 * L * b)
      nlinarith [sq_nonneg (∑ i ∈ Finset.range m, D Y N t m i ω - 2 * a ^ 2),
        mul_le_mul_of_nonneg_left hT (sq_nonneg a), mul_le_mul_of_nonneg_left hT b0]
    rw [← sq_sum hY hN hYb' hNb' t m m, integral_add (hSS.const_mul _) (hRi m),
      integral_const_mul] at hle
    linarith
  refine squeeze_zero (fun m => integral_nonneg (fun ω => sq_nonneg _)) hmain ?_
  simpa using hR0.const_mul 2

end core

omit mΩ in
lemma cut_def (τ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    cut τ Z s ω = {ω | ⊥ < τ ω}.indicator (Z (min (s : WithTop ℝ≥0) (τ ω)).untopA) ω := rfl

omit mΩ in
lemma cut_apply {τ : Ω → WithTop ℝ≥0} (Z : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} {ω : Ω}
    (h : (t : WithTop ℝ≥0) < τ ω) {s : ℝ≥0} (hs : s ≤ t) : cut τ Z s ω = Z s ω := by
  have h1 : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.2 hs).trans h.le
  have h2 : (⊥ : WithTop ℝ≥0) < τ ω := lt_of_le_of_lt bot_le h
  have h3 : ω ∈ {ω | ⊥ < τ ω} := h2
  rw [cut_def, min_eq_left h1, Set.indicator_of_mem h3]
  rfl

/-- the real time `min s (τ ω)` -/
noncomputable def rr (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (s : WithTop ℝ≥0) (τ ω)).untopA

omit mΩ in
lemma coe_rr (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ((rr τ s ω : ℝ≥0) : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) (τ ω) := by
  have h : min (s : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top s))
  unfold rr
  generalize min (s : WithTop ℝ≥0) (τ ω) = z at h
  lift z to ℝ≥0 using h
  rfl

omit mΩ in
lemma rr_le (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) : rr τ s ω ≤ s := by
  rw [← WithTop.coe_le_coe, coe_rr]; exact min_le_left _ _

omit mΩ in
lemma rr_lt (τ : Ω → WithTop ℝ≥0) {s e : ℝ≥0} (h : e < s ∨ e = s) (ω : Ω) :
    rr τ s ω < e ↔ τ ω < (e : WithTop ℝ≥0) := by
  rw [← WithTop.coe_lt_coe, coe_rr, min_lt_iff, WithTop.coe_lt_coe]
  constructor
  · rintro (h' | h')
    · rcases h with h | h
      · exact absurd h' h.not_gt
      · exact absurd h' (h ▸ lt_irrefl _)
    · exact h'
  · exact Or.inr

/-- the next point of the grid of mesh `1 / (k + 1)` -/
noncomputable def dk (k : ℕ) (x : ℝ≥0) : ℝ≥0 := ((⌊x * (k + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (k + 1)

lemma dk_gt (k : ℕ) (x : ℝ≥0) : x < dk k x := by
  unfold dk
  rw [lt_div_iff₀ (by positivity)]
  exact_mod_cast Nat.lt_floor_add_one (x * (k + 1))

lemma dk_le (k : ℕ) (x : ℝ≥0) : dk k x ≤ x + 1 / (k + 1) := by
  unfold dk
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  push_cast
  gcongr
  exact Nat.floor_le (by positivity)

lemma dk_le_iff (k : ℕ) (x j : ℝ≥0) :
    dk k x ≤ j ↔ x < (⌊j * (k + 1)⌋₊ : ℝ≥0) / (k + 1) := by
  unfold dk
  rw [div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), ← Nat.le_floor_iff (by positivity),
    Nat.succ_le_iff, Nat.floor_lt (by positivity)]

/-- discretised stopped time -/
noncomputable def qq (τ : Ω → WithTop ℝ≥0) (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min t (dk k (rr τ t ω))

omit mΩ in
lemma qq_tendsto (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun k => qq τ k t ω) atTop (𝓝 (rr τ t ω)) := by
  have h1 : Tendsto (fun k : ℕ => rr τ t ω + 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 (rr τ t ω)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add (rr τ t ω)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => ?_) (fun k => ?_)
  · exact le_min (rr_le τ t ω) (dk_gt _ _).le
  · exact (min_le_right _ _).trans (dk_le _ _)

lemma qq_stop {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (k : ℕ) (t : ℝ≥0) : IsStoppingTime 𝓕 (fun ω => ((qq τ k t ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro j
  simp only [WithTop.coe_le_coe]
  by_cases h : t ≤ j
  · have : {ω | qq τ k t ω ≤ j} = Set.univ := by
      ext ω; simpa [qq] using Or.inl h
    rw [this]; exact MeasurableSet.univ
  · push Not at h
    have hej : (⌊j * (k + 1)⌋₊ : ℝ≥0) / (k + 1) ≤ j := by
      rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have : {ω | qq τ k t ω ≤ j} =
        {ω | τ ω < (((⌊j * (k + 1)⌋₊ : ℝ≥0) / (k + 1) : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, qq]
      rw [min_le_iff, dk_le_iff, rr_lt τ (Or.inl (hej.trans_lt h))]
      constructor
      · rintro (h' | h')
        · exact absurd h' h.not_ge
        · exact h'
      · exact Or.inr
    rw [this]
    exact 𝓕.mono hej _ (hτ.measurableSet_lt _)

omit mΩ in
lemma qq_count (τ : Ω → WithTop ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    (Set.range (fun ω => ((qq τ k t ω : ℝ≥0) : WithTop ℝ≥0))).Countable := by
  have h : (Set.range (fun n : ℕ => ((min t ((n : ℝ≥0) / (k + 1)) : ℝ≥0) : WithTop ℝ≥0))).Countable :=
    Set.countable_range _
  refine h.mono ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌊rr τ t ω * (k + 1)⌋₊ + 1, rfl⟩

omit mΩ in
/-- below `s` the two discretised times agree, above it the earlier one is `s` -/
lemma qq_cases (τ : Ω → WithTop ℝ≥0) (k : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    (qq τ k t ω ≤ s → qq τ k t ω = qq τ k s ω) ∧ (s < qq τ k t ω → qq τ k s ω = s) := by
  have hr : rr τ s ω = min s (rr τ t ω) := by
    rw [← WithTop.coe_inj, WithTop.coe_min, coe_rr, coe_rr, ← min_assoc,
      min_eq_left (WithTop.coe_le_coe.2 hst)]
  unfold qq
  rw [hr]
  constructor
  · intro h
    rcases min_le_iff.1 h with h1 | h1
    · have := le_antisymm hst h1
      subst this
      rw [min_eq_right (rr_le τ s ω)]
    · have h2 := (dk_gt k (rr τ t ω)).le.trans h1
      rw [min_eq_right h2, min_eq_right h1, min_eq_right (h1.trans hst)]
  · intro h
    have h1 := (lt_min_iff.1 h).2
    refine min_eq_left ?_
    rcases le_total s (rr τ t ω) with h2 | h2
    · rw [min_eq_left h2]; exact (dk_gt _ _).le
    · rw [min_eq_right h2]; exact h1.le

omit mΩ in
lemma sm_of (m : MeasurableSpace Ω) {f : Ω → ℝ}
    (h : ∀ B : Set ℝ, MeasurableSet B → MeasurableSet[m] (f ⁻¹' B)) : StronglyMeasurable[m] f :=
  Measurable.stronglyMeasurable (fun B hB => h B hB)

omit mΩ in
lemma sm_lim (m : MeasurableSpace Ω) {f : ℕ → Ω → ℝ} (h : ∀ k, StronglyMeasurable[m] (f k)) :
    StronglyMeasurable[m] (fun ω => limUnder atTop (fun k => f k ω)) :=
  StronglyMeasurable.limUnder h

/-- null sets belong to every sigma-algebra of the filtration -/
def Cpl {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) : Prop :=
  ∀ (t : ℝ≥0) (s : Set Ω), P s = 0 → MeasurableSet[𝓕 t] s

omit [IsProbabilityMeasure P] in
lemma Cpl.set {𝓕 : Filtration ℝ≥0 mΩ} (hc : Cpl P 𝓕) {t : ℝ≥0} {S T : Set Ω}
    (hT : MeasurableSet[𝓕 t] T) (h : ∀ᵐ ω ∂P, ω ∈ S ↔ ω ∈ T) : MeasurableSet[𝓕 t] S := by
  have hN : P {ω | ¬ (ω ∈ S ↔ ω ∈ T)} = 0 := h
  have h1 := hc t (S \ T) (measure_mono_null (fun ω hω => by
    simp only [Set.mem_ofPred_eq]; exact fun h => hω.2 (h.1 hω.1)) hN)
  have h2 := hc t (T \ S) (measure_mono_null (fun ω hω => by
    simp only [Set.mem_ofPred_eq]; exact fun h => hω.2 (h.2 hω.1)) hN)
  have : S = (T ∪ (S \ T)) \ (T \ S) := by ext ω; simp; tauto
  rw [this]
  exact (hT.union h1).diff h2

omit [IsProbabilityMeasure P] in
lemma Cpl.fn {𝓕 : Filtration ℝ≥0 mΩ} (hc : Cpl P 𝓕) {t : ℝ≥0} {f g : Ω → ℝ}
    (hg : StronglyMeasurable[𝓕 t] g) (h : f =ᵐ[P] g) : StronglyMeasurable[𝓕 t] f := by
  refine sm_of _ (fun B hB => ?_)
  refine hc.set (hg.measurable hB) ?_
  filter_upwards [h] with ω hω
  simp [hω]

/-- optional stopping in continuous time -/
lemma stop_mart {𝓕 : Filtration ℝ≥0 mΩ} (hc : Cpl P 𝓕) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hMc : ∀ᵐ ω ∂P, Continuous fun t => M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) : Martingale (cut τ M) 𝓕 P := by
  have hqle : ∀ k t ω, ((qq τ k t ω : ℝ≥0) : WithTop ℝ≥0) ≤ t := fun k t ω =>
    WithTop.coe_le_coe.2 (min_le_left _ _)
  have hE : ∀ k t, (fun ω => M (qq τ k t ω) ω) =ᵐ[P]
      P[M t | (qq_stop hτ k t).measurableSpace] := fun k t =>
    hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (qq_stop hτ k t) (hqle k t)
      (qq_count τ k t)
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun k => M (qq τ k t ω) ω) atTop (𝓝 (M (rr τ t ω) ω)) := by
    intro t
    filter_upwards [hMc] with ω h
    exact (h.tendsto _).comp (qq_tendsto τ t ω)
  have hUI : ∀ t, UniformIntegrable (fun k => P[M t | (qq_stop hτ k t).measurableSpace]) 1 P :=
    fun t => (hM.integrable t).uniformIntegrable_condExp
      (fun k => (qq_stop hτ k t).measurableSpace_le_of_le (hqle k t))
  have hE' : ∀ t, ∀ᵐ ω ∂P, ∀ k, M (qq τ k t ω) ω =
      (P[M t | (qq_stop hτ k t).measurableSpace]) ω := fun t => ae_all_iff.2 (fun k => hE k t)
  have hlim' : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun k => (P[M t | (qq_stop hτ k t).measurableSpace]) ω)
      atTop (𝓝 (M (rr τ t ω) ω)) := by
    intro t
    filter_upwards [hlim t, hE' t] with ω a b
    simpa only [b] using a
  have hmem : ∀ t, MemLp (fun ω => M (rr τ t ω) ω) 1 P := fun t =>
    (hUI t).memLp_of_ae_tendsto (hlim' t)
  have hsm : ∀ t, StronglyMeasurable[𝓕 t] (fun ω => M (rr τ t ω) ω) := by
    intro t
    have h1 : ∀ k, StronglyMeasurable[𝓕 t] (P[M t | (qq_stop hτ k t).measurableSpace]) :=
      fun k => stronglyMeasurable_condExp.mono
        ((qq_stop hτ k t).measurableSpace_le_of_le_const (hqle k t))
    refine hc.fn (sm_lim _ h1) ?_
    filter_upwards [hlim' t] with ω h
    exact h.limUnder_eq.symm
  have hzero : ∀ t, MeasurableSet[𝓕 t] {ω | (⊥ : WithTop ℝ≥0) < τ ω} := by
    intro t
    have : {ω | (⊥ : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]; rfl
    rw [this]
    exact (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hτ 0)).compl
  have hcut : ∀ t, cut τ M t = {ω | (⊥ : WithTop ℝ≥0) < τ ω}.indicator
      (fun ω => M (rr τ t ω) ω) := by
    intro t; ext ω; rw [cut_def]; rfl
  have hint : ∀ t, Integrable (cut τ M t) P := by
    intro t
    rw [hcut]
    exact ((memLp_one_iff_integrable.1 (hmem t)).indicator (𝓕.le t _ (hzero t)))
  refine ⟨fun t => by rw [hcut]; exact (hsm t).indicator (hzero t), fun s t hst => ?_⟩
  -- set integrals at the discretised level
  have hdisc : ∀ k (S : Set Ω), MeasurableSet[𝓕 s] S →
      ∫ ω in S, M (qq τ k t ω) ω ∂P = ∫ ω in S, M (qq τ k s ω) ω ∂P := by
    intro k S hS
    have hqi : ∀ t, Integrable (fun ω => M (qq τ k t ω) ω) P := fun t =>
      (integrable_congr (hE k t)).2 integrable_condExp
    let U : Set Ω := {ω | ((qq τ k t ω : ℝ≥0) : WithTop ℝ≥0) ≤ s}
    have hU : MeasurableSet[𝓕 s] U := qq_stop hτ k t s
    have hUm := 𝓕.le s _ hU
    have hSm := 𝓕.le s _ hS
    have hd : MeasurableSet[𝓕 s] (S \ U) := hS.diff hU
    rw [← integral_inter_add_sdiff hUm (hqi t).integrableOn,
      ← integral_inter_add_sdiff hUm (hqi s).integrableOn]
    congr 1
    · refine setIntegral_congr_fun (hSm.inter hUm) (fun ω hω => ?_)
      have := (qq_cases τ k hst ω).1 (WithTop.coe_le_coe.1 hω.2)
      simp only [this]
    · have e1 : ∫ ω in S \ U, M (qq τ k t ω) ω ∂P = ∫ ω in S \ U, M t ω ∂P := by
        have hd' : MeasurableSet[(qq_stop hτ k t).measurableSpace] (S \ U) := by
          refine ⟨(le_iSup (fun i => 𝓕 i) s) _ hd, fun j => ?_⟩
          by_cases hj : s ≤ j
          · exact (𝓕.mono hj _ hd).inter (qq_stop hτ k t j)
          · have : (S \ U) ∩ {ω | ((qq τ k t ω : ℝ≥0) : WithTop ℝ≥0) ≤ j} = ∅ := by
              ext ω
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2⟩
              push Not at hj
              exact h1.2 (h2.trans (WithTop.coe_le_coe.2 hj.le))
            rw [this]; exact @MeasurableSet.empty _ (𝓕 j)
        rw [← setIntegral_condExp ((qq_stop hτ k t).measurableSpace_le_of_le (hqle k t))
          (hM.integrable t) hd']
        exact integral_congr_ae (ae_restrict_of_ae (hE k t))
      have e2 : ∫ ω in S \ U, M (qq τ k s ω) ω ∂P = ∫ ω in S \ U, M s ω ∂P := by
        refine setIntegral_congr_fun (hSm.diff hUm) (fun ω hω => ?_)
        have h3 : s < qq τ k t ω := by
          have := hω.2
          simp only [U, Set.mem_ofPred_eq, WithTop.coe_le_coe, not_le] at this
          exact this
        simp only [(qq_cases τ k hst ω).2 h3]
      rw [e1, e2, hM.setIntegral_eq hst hd]
  have hL1 : ∀ r (S : Set Ω), Tendsto (fun k => ∫ ω in S, M (qq τ k r ω) ω ∂P) atTop
      (𝓝 (∫ ω in S, M (rr τ r ω) ω ∂P)) := by
    intro r S
    have h1 := tendsto_Lp_finite_of_tendsto_ae (le_refl (1 : ENNReal)) ENNReal.one_ne_top
      (hUI r).1 (hmem r) (hUI r).2.1 (hlim' r)
    have h2 := tendsto_setIntegral_of_L1' (μ := P) _ (hmem r).1
      (Filter.Eventually.of_forall (fun k => integrable_condExp)) h1 S
    refine h2.congr (fun k => ?_)
    exact integral_congr_ae (ae_restrict_of_ae (hE k r).symm)
  have hS : ∀ S : Set Ω, MeasurableSet[𝓕 s] S →
      ∫ ω in S, M (rr τ t ω) ω ∂P = ∫ ω in S, M (rr τ s ω) ω ∂P := fun S hS =>
    tendsto_nhds_unique (hL1 t S) ((hL1 s S).congr (fun k => (hdisc k S hS).symm))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
    (fun S _ _ => (hint s).integrableOn) (fun S hSm _ => ?_) ?_
  · rw [hcut, hcut, setIntegral_indicator (𝓕.le s _ (hzero s)),
      setIntegral_indicator (𝓕.le s _ (hzero s))]
    exact (hS _ (hSm.inter (hzero s))).symm
  · rw [hcut]
    exact ((hsm s).indicator (hzero s)).aestronglyMeasurable

omit mΩ in
/-- either the cut process vanishes, or it is the process along a continuous monotone clock -/
lemma cut_form (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    (∀ Z : ℝ≥0 → Ω → ℝ, ∀ s, cut τ Z s ω = 0) ∨
      ∃ c : ℝ≥0 → ℝ≥0, Continuous c ∧ Monotone c ∧ c 0 = 0 ∧
        ∀ Z : ℝ≥0 → Ω → ℝ, ∀ s, cut τ Z s ω = Z (c s) ω := by
  by_cases h : (⊥ : WithTop ℝ≥0) < τ ω
  · right
    cases hτ : τ ω with
    | top =>
      exact ⟨id, continuous_id, monotone_id, rfl, fun Z s => by
        have h3 : ω ∈ {ω | ⊥ < τ ω} := h
        rw [cut_def, Set.indicator_of_mem h3, hτ, min_eq_left le_top]
        rfl⟩
    | coe r =>
      refine ⟨fun s => min s r, by fun_prop, fun a b h => min_le_min_right _ h, by simp,
        fun Z s => ?_⟩
      have h3 : ω ∈ {ω | ⊥ < τ ω} := h
      rw [cut_def, Set.indicator_of_mem h3, hτ, ← WithTop.coe_min]
      rfl
  · left
    intro Z s
    have h3 : ω ∉ {ω | ⊥ < τ ω} := h
    rw [cut_def, Set.indicator_of_notMem h3]

/-- first time at which `W` is at least `c` -/
noncomputable def hit (W : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  @ite _ (∃ s, c ≤ W s ω) (Classical.propDecidable _) ((sInf {s | c ≤ W s ω} : ℝ≥0) : WithTop ℝ≥0) ⊤

omit mΩ in
lemma lt_of_lt_hit {W : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω} {s : ℝ≥0}
    (h : (s : WithTop ℝ≥0) < hit W c ω) : W s ω < c := by
  by_contra hc
  push Not at hc
  have h1 : ∃ s, c ≤ W s ω := ⟨s, hc⟩
  unfold hit at h
  rw [if_pos h1, WithTop.coe_lt_coe] at h
  exact absurd (csInf_le (a := s) (s := {s | c ≤ W s ω}) (OrderBot.bddBelow _) hc) h.not_ge

omit mΩ in
lemma hit_le_iff {W : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω} (hW : Continuous fun s => W s ω) (t : ℝ≥0) :
    hit W c ω ≤ t ↔ ∃ s ≤ t, c ≤ W s ω := by
  constructor
  · intro h
    by_cases h1 : ∃ s, c ≤ W s ω
    · unfold hit at h
      rw [if_pos h1, WithTop.coe_le_coe] at h
      have hcl : IsClosed {s | c ≤ W s ω} := isClosed_le continuous_const hW
      exact ⟨_, h, hcl.csInf_mem h1 (OrderBot.bddBelow _)⟩
    · unfold hit at h
      rw [if_neg h1] at h
      exact absurd h (not_le.2 (WithTop.coe_lt_top t))
  · rintro ⟨s, hs, hc⟩
    by_contra h
    push Not at h
    exact absurd hc (lt_of_lt_hit (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs) h)).not_ge

omit mΩ in
lemma le_of_le_hit {W : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω} (hW : Continuous fun s => W s ω) {s : ℝ≥0}
    (h0 : (⊥ : WithTop ℝ≥0) < hit W c ω) (h : (s : WithTop ℝ≥0) ≤ hit W c ω) : W s ω ≤ c := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact (lt_of_lt_hit h0).le
  have h1 : ∀ r ∈ Set.Iio s, W r ω ≤ c := fun r hr =>
    (lt_of_lt_hit (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hr) h)).le
  have h2 : s ∈ closure (Set.Iio s) := by
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hs⟩]; exact Set.mem_Iic.2 le_rfl
  exact closure_minimal h1 (isClosed_le hW continuous_const) h2

lemma dense_frac : Dense (Set.range fun n : ℕ × ℕ => (n.1 : ℝ≥0) / n.2) := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / r).trans hm
  refine ⟨((⌊(x : ℝ) * m⌋₊ : ℕ) : ℝ≥0) / m, ?_, ⟨(⌊(x : ℝ) * m⌋₊, m), rfl⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq]
  have h1 := Nat.floor_le (show 0 ≤ (x : ℝ) * m by positivity)
  have h2 := Nat.lt_floor_add_one ((x : ℝ) * m)
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  rw [div_lt_iff₀ hr] at hm
  rw [abs_lt]
  constructor
  · rw [neg_lt_sub_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hm0]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm0]; nlinarith

lemma hit_stop {𝓕 : Filtration ℝ≥0 mΩ} (hc : Cpl P 𝓕) {W : ℝ≥0 → Ω → ℝ}
    (hWm : ∀ t, StronglyMeasurable[𝓕 t] (W t)) (hW : ∀ᵐ ω ∂P, Continuous fun t => W t ω)
    (c : ℝ) : IsStoppingTime 𝓕 (hit W c) := by
  intro t
  let T : Set Ω := ⋂ k : ℕ, ⋃ n : ℕ × ℕ,
    {ω | c - 1 / ((k : ℝ) + 1) < W (min t ((n.1 : ℝ≥0) / n.2)) ω}
  have hT : MeasurableSet[𝓕 t] T := by
    refine @MeasurableSet.iInter _ _ (𝓕 t) _ _ (fun k => @MeasurableSet.iUnion _ _ (𝓕 t) _ _
      (fun n => ?_))
    have h1 := ((hWm (min t ((n.1 : ℝ≥0) / n.2))).mono (𝓕.mono (min_le_left _ _))).measurable
    exact h1 (measurableSet_Ioi (a := c - 1 / ((k : ℝ) + 1)))
  refine hc.set hT ?_
  filter_upwards [hW] with ω hω
  change hit W c ω ≤ t ↔ _
  rw [hit_le_iff hω]
  simp only [T, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, hsc⟩ k
    have hcont : Continuous fun x : ℝ≥0 => W (min t x) ω := hω.comp (by fun_prop)
    have hopen : IsOpen {x : ℝ≥0 | c - 1 / ((k : ℝ) + 1) < W (min t x) ω} :=
      isOpen_lt continuous_const hcont
    have hne : {x : ℝ≥0 | c - 1 / ((k : ℝ) + 1) < W (min t x) ω}.Nonempty := by
      refine ⟨s, ?_⟩
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [Set.mem_ofPred_eq, min_eq_right hs]
      linarith
    obtain ⟨_, hx, n, rfl⟩ := dense_frac.exists_mem_open hopen hne |>.imp
      (fun _ h => And.symm h)
    exact ⟨n, hx⟩
  · intro h
    obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
      ⟨0, Set.mem_Icc.2 ⟨le_rfl, zero_le⟩⟩ hω.continuousOn
    refine ⟨m, hm.2, le_of_forall_pos_lt_add (fun ε hε => ?_)⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h k
    have := hmax (Set.mem_Icc.2 ⟨(zero_le : (0 : ℝ≥0) ≤ min t ((n.1 : ℝ≥0) / n.2)), min_le_left _ _⟩)
    simp only [Set.mem_ofPred_eq] at this
    linarith

omit mΩ in
lemma hit_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW : Continuous fun s => W s ω) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) < hit W n ω := by
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
    ⟨0, Set.mem_Icc.2 ⟨le_rfl, zero_le⟩⟩ hW.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (W m ω)
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra h
  push Not at h
  obtain ⟨s, hs, hc⟩ := (hit_le_iff hW t).1 h
  have h1 := hmax (Set.mem_Icc.2 ⟨(zero_le : (0 : ℝ≥0) ≤ s), hs⟩)
  simp only [Set.mem_ofPred_eq] at h1
  have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

omit mΩ in
lemma cut_rr (τ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    cut τ Z s ω = {ω | ⊥ < τ ω}.indicator (fun ω => Z (rr τ s ω) ω) ω := by
  rw [cut_def]; rfl

omit mΩ in
lemma cut_cut {ρ τ : Ω → WithTop ℝ≥0} (h : ∀ ω, ρ ω ≤ τ ω) (Z : ℝ≥0 → Ω → ℝ) :
    cut ρ (cut τ Z) = cut ρ Z := by
  ext s ω
  rw [cut_rr, cut_rr]
  by_cases h0 : ω ∈ {ω | ⊥ < ρ ω}
  · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0, cut_rr,
      Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from lt_of_lt_of_le h0 (h ω))]
    have : rr τ (rr ρ s ω) ω = rr ρ s ω := by
      rw [← WithTop.coe_inj, coe_rr, min_eq_left]
      rw [coe_rr]; exact (min_le_right _ _).trans (h ω)
    simp only [this]
  · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0]

omit mΩ in
lemma sm_max (m : MeasurableSpace Ω) {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] (fun ω => max |f ω| |g ω|) :=
  hf.norm.sup hg.norm

/-- Two continuous local martingales have common stopping times along which both are bounded
martingales. -/
lemma reduce {𝓕 : Filtration ℝ≥0 mΩ} (hc : Cpl P 𝓕) {X N : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousLocalMartingale 𝓕 P X) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (ρ n)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < ρ n ω) ∧
      ∀ n, IsBoundedMartingale 𝓕 P (cut (ρ n) X) ∧ IsBoundedMartingale 𝓕 P (cut (ρ n) N) := by
  obtain ⟨τ, hτ, hτm⟩ := hX.reduced
  obtain ⟨σ, hσ, hσm⟩ := hN.reduced
  let W : ℝ≥0 → Ω → ℝ := fun t ω => max |X t ω| |N t ω|
  have hWm : ∀ t, StronglyMeasurable[𝓕 t] (W t) := fun t => by
    exact sm_max _ (hX.adapted t) (hN.adapted t)
  have hWc : ∀ᵐ ω ∂P, Continuous fun t => W t ω := by
    filter_upwards [hX.continuous, hN.continuous] with ω a b
    exact a.abs.max b.abs
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (min (τ n ω) (σ n ω)) (hit W n ω)
  have hρ : ∀ n, IsStoppingTime 𝓕 (ρ n) := fun n =>
    ((hτ.isStoppingTime n).min (hσ.isStoppingTime n)).min (hit_stop hc hWm hWc n)
  have hbd : ∀ n, ∀ Z : ℝ≥0 → Ω → ℝ, (∀ t ω, |Z t ω| ≤ W t ω) →
      ∀ᵐ ω ∂P, ∀ t, |cut (ρ n) Z t ω| ≤ n := by
    intro n Z hZ
    filter_upwards [hWc] with ω hω t
    rw [cut_rr]
    by_cases h0 : ω ∈ {ω | ⊥ < ρ n ω}
    · rw [Set.indicator_of_mem h0]
      refine (hZ _ _).trans (le_of_le_hit hω (lt_of_lt_of_le h0 (min_le_right _ _)) ?_)
      rw [coe_rr]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [Set.indicator_of_notMem h0]; simp
  have hcc : ∀ (θ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → ℝ), (∀ᵐ ω ∂P, Continuous fun t => Z t ω) →
      ∀ᵐ ω ∂P, Continuous fun t => cut θ Z t ω := by
    intro θ Z hZ
    filter_upwards [hZ] with ω h
    rcases cut_form θ ω with h0 | ⟨c, hc1, _, _, hc⟩
    · simp only [h0]; exact continuous_const
    · simp only [hc]; exact h.comp hc1
  refine ⟨ρ, hρ, fun t => ?_, fun n => ⟨⟨?_, n, hbd n X fun t ω => le_max_left _ _⟩,
    ⟨?_, n, hbd n N fun t ω => le_max_right _ _⟩⟩⟩
  · filter_upwards [hτ.tendsto_top, hσ.tendsto_top, hWc] with ω a b c
    filter_upwards [a.eventually (lt_mem_nhds (WithTop.coe_lt_top t)),
      b.eventually (lt_mem_nhds (WithTop.coe_lt_top t)), hit_top c t] with n a b c
    exact lt_min (lt_min a b) c
  · rw [← cut_cut (ρ := ρ n) (τ := τ n) (fun ω => (min_le_left _ _).trans (min_le_left _ _)) X]
    exact stop_mart hc (hτm n) (hcc _ _ hX.continuous) (hρ n)
  · rw [← cut_cut (ρ := ρ n) (τ := σ n) (fun ω => (min_le_left _ _).trans (min_le_right _ _)) N]
    exact stop_mart hc (hσm n) (hcc _ _ hN.continuous) (hρ n)

lemma conv {𝓕 : Filtration ℝ≥0 mΩ} {X A : ℝ≥0 → Ω → ℝ}
    (h𝓕 : Cpl P 𝓕)
    (hX' : IsContinuousLocalMartingale 𝓕 P X) (h : IsQuadraticVariation 𝓕 P X A) (t : ℝ≥0) :
    TendstoInMeasure P (squareSum X t) atTop (A t) := by
  have hX := hX'.continuous
  obtain ⟨τ, hτ, hτt, hred⟩ := reduce h𝓕 hX' h.compensates
  -- the localised statement
  have hloc : ∀ n, TendstoInMeasure P (fun m ω => ∑ i ∈ Finset.range m,
      D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) atTop (fun _ => (0 : ℝ)) := by
    intro n
    obtain ⟨⟨hY, K1, hK1⟩, ⟨hN, K2, hK2⟩⟩ := hred n
    have hform : ∀ s ω, cut (τ n) X s ω ^ 2 - cut (τ n) (fun t ω => X t ω ^ 2 - A t ω) s ω
        = cut (τ n) A s ω := by
      intro s ω
      rcases cut_form (τ n) ω with h0 | ⟨c, _, _, _, hc⟩
      · simp [h0]
      · simp only [hc]; ring
    have hc := core hY hN (K := max K1 K2)
      (by filter_upwards [hK1] with ω h t using (h t).trans (le_max_left _ _))
      (by filter_upwards [hK2] with ω h t using (h t).trans (le_max_right _ _))
      (by
        filter_upwards [hX] with ω h
        rcases cut_form (τ n) ω with h0 | ⟨c, hc1, _, _, hc⟩
        · simp only [h0]; exact continuous_const
        · simp only [hc]; exact h.comp hc1)
      (by
        filter_upwards [h.continuous] with ω h
        simp only [hform]
        rcases cut_form (τ n) ω with h0 | ⟨c, hc1, _, _, hc⟩
        · simp only [h0]; exact continuous_const
        · simp only [hc]; exact h.comp hc1)
      (by
        filter_upwards [h.increasing] with ω h
        simp only [hform]
        rcases cut_form (τ n) ω with h0 | ⟨c, _, hc1, _, hc⟩
        · simp only [h0]; exact monotone_const
        · simp only [hc]; exact h.comp hc1) t
    have hYb' : ∀ t, Bd P (cut (τ n) X t) :=
      fun t => ⟨K1, by filter_upwards [hK1] with ω h using h t⟩
    have hNb' : ∀ t, Bd P (cut (τ n) (fun t ω => X t ω ^ 2 - A t ω) t) :=
      fun t => ⟨K2, by filter_upwards [hK2] with ω h using h t⟩
    have hSm : ∀ m, AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range m,
        D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) P := fun m =>
      ((sumD_meas hY hN t m m).mono (𝓕.le _)).aestronglyMeasurable
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hSm
      aestronglyMeasurable_const ?_
    have hL2 : ∀ m, MemLp (fun ω => ∑ i ∈ Finset.range m,
        D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) 2 P := fun m => by
      obtain ⟨C, hC⟩ := sumD_bd hYb' hNb' t m m
      exact MemLp.of_bound (hSm m) C (by simpa using hC)
    have e : ∀ m, eLpNorm ((fun ω => ∑ i ∈ Finset.range m,
        D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) - fun _ => (0 : ℝ)) 2 P
        = ENNReal.ofReal (Real.sqrt (∫ ω, (∑ i ∈ Finset.range m,
        D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) ^ 2 ∂P)) := by
      intro m
      have : ((fun ω => ∑ i ∈ Finset.range m,
        D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) - fun _ => (0 : ℝ))
        = (fun ω => ∑ i ∈ Finset.range m,
        D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) := by ext; simp
      rw [this, (hL2 m).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      congr 1
      rw [Real.sqrt_eq_rpow]
      simp
    simp only [e]
    have := (Real.continuous_sqrt.tendsto 0).comp hc
    rw [Real.sqrt_zero] at this
    have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rw [ENNReal.ofReal_zero] at h5
    exact h5
  -- probability that the stopping time is not past t
  have hpr : Tendsto (fun n => P {ω | τ n ω ≤ t}) atTop (𝓝 0) := by
    have hm : ∀ n, MeasurableSet {ω | τ n ω ≤ t} := fun n =>
      𝓕.le t _ (hτ n t)
    have := tendsto_measure_of_ae_tendsto_indicator (μ := P) atTop (A := ∅)
      (As := fun n => {ω | τ n ω ≤ t}) MeasurableSet.empty hm MeasurableSet.univ
      (measure_ne_top _ _) (Filter.Eventually.of_forall fun _ => Set.subset_univ _) (by
        filter_upwards [hτt t] with ω this
        filter_upwards [this] with n hn
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_le.2 hn)
    simpa using this
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hpr) (δ / 2) hδ2).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hloc n ε hε)) (δ / 2) hδ2, eventually_gt_atTop 0] with m hm hmpos
  calc P {ω | ε ≤ edist (squareSum X t m ω) (A t ω)}
      ≤ P ({ω | ε ≤ edist (∑ i ∈ Finset.range m,
          D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω) (0 : ℝ)}
          ∪ {ω | τ n ω ≤ t}) := by
        refine measure_mono_ae ?_
        filter_upwards [h.zero] with ω h0 hω
        by_cases hle : τ n ω ≤ t
        · exact Or.inr hle
        left
        have hlt : (t : WithTop ℝ≥0) < τ n ω := lt_of_not_ge hle
        change ε ≤ edist _ _ at hω
        change ε ≤ edist _ _
        convert hω using 1
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, sub_zero]
        congr 2
        have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast hmpos.ne'
        have hptle : ∀ i, i ≤ m → pt t m i ≤ t := by
          intro i hi
          have := pt_mono t m hi
          refine this.trans (le_of_eq ?_)
          simp [pt, hm0]
        have : ∀ i ∈ Finset.range m,
            D (cut (τ n) X) (cut (τ n) fun t ω => X t ω ^ 2 - A t ω) t m i ω =
            (X (pt t m (i + 1)) ω - X (pt t m i) ω) ^ 2
              - (A (pt t m (i + 1)) ω - A (pt t m i) ω) := by
          intro i hi
          have hi' := Finset.mem_range.1 hi
          simp only [D]
          rw [cut_apply _ hlt (hptle i hi'.le), cut_apply _ hlt (hptle _ hi'),
            cut_apply _ hlt (hptle i hi'.le), cut_apply _ hlt (hptle _ hi')]
          ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
          Finset.sum_range_sub (fun i => A (pt t m i) ω)]
        have e0 : pt t m 0 = 0 := by simp [pt]
        have e1 : pt t m m = t := by simp [pt, hm0]
        rw [e0, e1, h0, sub_zero]
        rfl
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hm hn)
    _ = δ := ENNReal.add_halves δ


end W6P252872

open W6P252872
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open OMA.S_mo_252872_c2

theorem OMA.solution : type_of% @OMA.S_mo_252872_c2.main := by
  intro Ω mΩ P _ 𝓕 𝓖 X A A' h𝓕 hX h
  refine ⟨conv h𝓕 hX h, fun h𝓖 hX' h' => ?_⟩
  have hq : ∀ᵐ ω ∂P, ∀ n : ℕ × ℕ, A ((n.1 : ℝ≥0) / n.2) ω = A' ((n.1 : ℝ≥0) / n.2) ω :=
    ae_all_iff.2 (fun n => tendstoInMeasure_ae_unique (conv h𝓕 hX h _) (conv h𝓖 hX' h' _))
  filter_upwards [hq, h.continuous, h'.continuous] with ω a b c t
  have := Continuous.ext_on dense_frac b c (by rintro _ ⟨n, rfl⟩; exact a n)
  exact congrFun this t
