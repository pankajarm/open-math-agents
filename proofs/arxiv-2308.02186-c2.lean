import OMAStatements.S_arxiv_2308_02186_c2
import Mathlib

namespace Strat
open OMA.S_arxiv_2308_02186_c2 MeasureTheory ProbabilityTheory

variable {M : ℕ}

lemma meas (w f : Fin M → ℝ) : Measurable (atLevel w f) := by
  unfold atLevel
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)

lemma bdd (w f : Fin M → ℝ) (u : ℝ) : ‖atLevel w f u‖ ≤ ∑ j, |f j| := by
  unfold atLevel
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs <;> simp

lemma Iic_eq (w : Fin M → ℝ) (j : Fin M) : ∑ i ∈ Finset.Iic j, w i = ∑ i ∈ Finset.Iio j, w i + w j := by
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]; ring

lemma sq_level {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j) (f : Fin M → ℝ) (u : ℝ) :
    atLevel w f u ^ 2 = atLevel w (fun j => f j ^ 2) u := by
  have key : ∀ i j : Fin M, i < j → ∑ l ∈ Finset.Iic i, w l ≤ ∑ l ∈ Finset.Iio j, w l := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
      simp only [Finset.mem_Iic, Finset.mem_Iio] at *; exact hx.trans_lt hij) fun _ _ _ => hw _
  unfold atLevel
  by_cases h : ∃ j, ∑ i ∈ Finset.Iio j, w i < u ∧ u ≤ ∑ i ∈ Finset.Iic j, w i
  · obtain ⟨j, hj⟩ := h
    have hu : ∀ i, i ≠ j → ¬ (∑ l ∈ Finset.Iio i, w l < u ∧ u ≤ ∑ l ∈ Finset.Iic i, w l) := by
      intro i hi hc
      rcases lt_or_gt_of_ne hi with h1 | h1
      · have := key _ _ h1; linarith [hj.1, hc.2]
      · have := key _ _ h1; linarith [hj.2, hc.1]
    rw [Finset.sum_eq_single j (fun i _ hi => if_neg (hu i hi)) (by simp),
      Finset.sum_eq_single j (fun i _ hi => if_neg (hu i hi)) (by simp), if_pos hj, if_pos hj]
  · push Not at h
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · simp
    · intro j _; exact if_neg fun hc => absurd (h j hc.1) (not_lt.2 hc.2)
    · intro j _; exact if_neg fun hc => absurd (h j hc.1) (not_lt.2 hc.2)

lemma bint {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ u, ‖g u‖ ≤ C) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hb)

lemma int_level {w : Fin M → ℝ} (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) (f : Fin M → ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, atLevel w f u = ∑ j, w j * f j := by
  have e : ∀ u, atLevel w f u = ∑ j, (Set.Ioc (∑ i ∈ Finset.Iio j, w i) (∑ i ∈ Finset.Iic j, w i)).indicator (fun _ => f j) u := by
    intro u; unfold atLevel
    exact Finset.sum_congr rfl fun j _ => by simp [Set.indicator_apply]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => (integrable_const _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a : 0 ≤ ∑ i ∈ Finset.Iio j, w i := Finset.sum_nonneg fun _ _ => hw _
  have b : ∑ i ∈ Finset.Iic j, w i ≤ 1 := by
    rw [← h1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hw _
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioc a b), setIntegral_const,
    Real.volume_real_Ioc_of_le (by rw [Iic_eq]; linarith [hw j]), Iic_eq]
  simp

/-- The strata tile the unit interval. -/
lemma tile {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ u, ‖g u‖ ≤ C) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, ∫ u in Set.Ioc (0 : ℝ) 1, g ((i : ℝ) / n + u / n) = n * ∫ u in Set.Ioc (0 : ℝ) 1, g u := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∀ i : ℕ, ∫ u in Set.Ioc (0 : ℝ) 1, g ((i : ℝ) / n + u / n) = n * ∫ u in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), g u := by
    intro i
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_div _ hn', smul_eq_mul]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun (i : Fin n) _ => e i,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (n : ℝ) * ∫ u in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), g u), ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) / n)
      (fun k _ => ⟨bint hg hb _, bint hg hb _⟩)]
  simp [hn', intervalIntegral.integral_of_le zero_le_one]

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma moments {U : Ω → ℝ} (hU : Measurable U) (hlaw : P.map U = volume.restrict (Set.Ioc 0 1)) {g : ℝ → ℝ}
    (hg : Measurable g) : ∫ ω, g (U ω) ∂P = ∫ u in Set.Ioc (0 : ℝ) 1, g u := by
  rw [← hlaw, integral_map hU.aemeasurable hg.aestronglyMeasurable]

lemma var_avg {n : ℕ} (hn : 0 < n) {U : Fin n → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (hI : iIndepFun U P)
    (hlaw : ∀ i, P.map (U i) = volume.restrict (Set.Ioc 0 1)) {g : Fin n → ℝ → ℝ} (hg : ∀ i, Measurable (g i)) {C : ℝ}
    (hb : ∀ i u, ‖g i u‖ ≤ C) :
    variance (fun ω => √n * (1 / n * ∑ i, g i (U i ω))) P =
      1 / n * ∑ i, ((∫ u in Set.Ioc (0 : ℝ) 1, g i u ^ 2) - (∫ u in Set.Ioc (0 : ℝ) 1, g i u) ^ 2) := by
  have hL : ∀ i, MemLp (fun ω => g i (U i ω)) 2 P := fun i =>
    MemLp.of_bound ((hg i).comp (hU i)).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => hb i _)
  have hv : variance (fun ω => ∑ i, g i (U i ω)) P = ∑ i, variance (fun ω => g i (U i ω)) P := by
    have := IndepFun.variance_sum (μ := P) (X := fun i ω => g i (U i ω)) (s := Finset.univ) (fun i _ => hL i)
      (fun i _ j _ hij => (hI.indepFun hij).comp (hg i) (hg j))
    rw [← this]; congr 1; ext ω; simp
  have e : (fun ω => √n * (1 / n * ∑ i, g i (U i ω))) = fun ω => (√n * (1 / n)) * ∑ i, g i (U i ω) := by
    funext ω; ring
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [e, variance_const_mul, hv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have : (n : ℝ) * (1 / n) ^ 2 = 1 / n := by field_simp
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_eq_sub (hL i)]
  have a := moments (hU i) (hlaw i) (hg i)
  have b := moments (hU i) (hlaw i) ((hg i).pow_const 2)
  rw [← a, ← b]; rfl

end
end Strat

open Strat OMA.S_arxiv_2308_02186_c2 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186_c2.main := by
  intro Ω _ P _ M n w f U hn hw h1 hU hI hlaw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mG := meas w f
  have bG := bdd w f
  have mg : ∀ i : Fin n, Measurable fun u : ℝ => atLevel w f ((i : ℝ) / n + u / n) := fun i =>
    mG.comp (by fun_prop)
  have hE : ∫ ω, stratified w f (fun i => U i ω) ∂P = ∑ j, w j * f j := by
    unfold stratified
    rw [integral_const_mul, integral_finsetSum]
    · rw [Finset.sum_congr rfl fun i _ => moments (hU i) (hlaw i) (mg i), tile mG bG hn, int_level hw h1]
      field_simp
    · intro i _
      exact Integrable.of_bound ((mg i).comp (hU i)).aestronglyMeasurable _ (Filter.Eventually.of_forall fun ω => bG _)
  have sqG : ∀ u, atLevel w f u ^ 2 = atLevel w (fun j => f j ^ 2) u := sq_level hw f
  have hV : variance (fun ω => √n * stratified w f (fun i => U i ω)) P ≤ ∑ j, w j * f j ^ 2 - (∑ j, w j * f j) ^ 2 := by
    unfold stratified
    rw [var_avg hn hU hI hlaw (g := fun i u => atLevel w f ((i : ℝ) / n + u / n)) mg (fun i u => bG _),
      Finset.sum_sub_distrib]
    simp only [sqG]
    rw [tile (meas w _) (bdd w _) hn, int_level hw h1]
    have hS : ∑ i : Fin n, ∫ u in Set.Ioc (0 : ℝ) 1, atLevel w f ((i : ℝ) / n + u / n) = n * ∑ j, w j * f j := by
      rw [tile mG bG hn, int_level hw h1]
    have hC := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i : Fin n => ∫ u in Set.Ioc (0 : ℝ) 1, atLevel w f ((i : ℝ) / n + u / n))
    rw [hS, Finset.card_univ, Fintype.card_fin, mul_pow] at hC
    have hC2 : (n : ℝ) * (∑ j, w j * f j) ^ 2 ≤
        ∑ i : Fin n, (∫ u in Set.Ioc (0 : ℝ) 1, atLevel w f ((i : ℝ) / n + u / n)) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hn0
      calc _ = (n : ℝ) ^ 2 * (∑ j, w j * f j) ^ 2 := by ring
        _ ≤ _ := hC
    rw [one_div, inv_mul_le_iff₀ hn0]
    linarith
  refine ⟨hE, hV, ?_, fun K t hK ht => ?_⟩
  · unfold multinomial
    rw [var_avg hn hU hI hlaw (g := fun _ u => atLevel w f u) (fun _ => mG) (fun i u => bG _)]
    simp only [sqG, int_level hw h1]
    simp; field_simp
  · have mZ : Measurable fun ω => stratified w f (fun i => U i ω) := by
      unfold stratified
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ => (mg i).comp (hU i))
    have bZ : ∀ ω, ‖√n * stratified w f (fun i => U i ω)‖ ≤ √n * (1 / n * ∑ _i : Fin n, ∑ j, |f j|) := by
      intro ω
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      unfold stratified
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => bG _)) (by positivity)
    have hL : MemLp (fun ω => √n * stratified w f (fun i => U i ω)) 2 P :=
      MemLp.of_bound (measurable_const.mul mZ).aestronglyMeasurable _ (Filter.Eventually.of_forall bZ)
    have hch := meas_ge_le_variance_div_sq hL ht
    rw [integral_const_mul, hE] at hch
    have hset : {ω | t ≤ √n * |stratified w f (fun i => U i ω) - ∑ j, w j * f j|} =
        {ω | t ≤ |√n * stratified w f (fun i => U i ω) - √n * ∑ j, w j * f j|} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hvK : variance (fun ω => √n * stratified w f (fun i => U i ω)) P ≤ K ^ 2 := by
      refine hV.trans ?_
      have : ∑ j, w j * f j ^ 2 ≤ ∑ j, w j * K ^ 2 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hK j)).1 (abs_le.1 (hK j)).2) (hw j)
      rw [← Finset.sum_mul, h1, one_mul] at this
      nlinarith [sq_nonneg (∑ j, w j * f j)]
    rw [hset, Measure.real]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hch).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    gcongr
