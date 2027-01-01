import OMAStatements.S_arxiv_1909_02546_c2
import Mathlib

namespace Yule
open OMA.S_arxiv_1909_02546_c2 MeasureTheory ProbabilityTheory

lemma walk_neg {n : ℕ} (x : Fin n → ℝ) : walk (-x) = -walk x := by
  funext i; simp [walk]

lemma rho_neg {n : ℕ} (x y : Fin n → ℝ) : rho x (-y) = -rho x y := by
  unfold rho
  rw [walk_neg]
  have h1 : ∀ a b : Fin n → ℝ, cross a (-b) = -cross a b := by
    intro a b; simp [cross]; ring
  have h2 : ∀ a : Fin n → ℝ, cross (-a) (-a) = cross a a := by
    intro a; simp [cross]
  rw [h1, h2, neg_div]

lemma cross_center {n : ℕ} (a b : Fin n → ℝ) :
    cross a b = ∑ i, (a i - 1 / n * ∑ j, a j) * (b i - 1 / n * ∑ j, b j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cross]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : ∀ s t : ℝ, ∑ i, (a i - s) * (b i - t) = ∑ i, a i * b i - t * ∑ i, a i - s * ∑ i, b i + n * (s * t) := by
    intro s t
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp; ring
  rw [this, cross]
  field_simp
  ring

lemma rho_le {n : ℕ} (x y : Fin n → ℝ) : |rho x y| ≤ 1 := by
  unfold rho
  generalize walk x = a
  generalize walk y = b
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i - 1 / n * ∑ j, a j) (fun i => b i - 1 / n * ∑ j, b j)
  have e : ∀ c : Fin n → ℝ, ∑ i, (c i - 1 / n * ∑ j, c j) ^ 2 = cross c c := by
    intro c; rw [cross_center]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [← cross_center, e, e] at h
  have h0 : 0 ≤ cross a a := by rw [← e]; positivity
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ √(cross a a) * √(cross b b)), ← Real.sqrt_mul h0]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt h) (Real.sqrt_nonneg _)

lemma cross_meas {n : ℕ} {f g : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p => cross (f p) (g p) := by
  unfold cross
  have h1 : ∀ i, Measurable fun p => f p i := fun i => (measurable_pi_apply i).comp hf
  have h2 : ∀ i, Measurable fun p => g p i := fun i => (measurable_pi_apply i).comp hg
  fun_prop

lemma rho_meas (n : ℕ) : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => rho p.1 p.2 := by
  have h1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => walk p.1 := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold walk; fun_prop
  have h2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => walk p.2 := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold walk; fun_prop
  unfold rho
  exact (cross_meas h1 h2).div ((cross_meas h1 h1).sqrt.mul (cross_meas h2 h2).sqrt)

lemma rho_two (x y : Fin 2 → ℝ) (hx : x 1 ≠ 0) (hy : y 1 ≠ 0) : rho x y = 1 ∨ rho x y = -1 := by
  have h : ∀ x y : Fin 2 → ℝ, cross (walk x) (walk y) = x 1 * y 1 / 2 := by
    intro x y
    have i0 : Finset.Iic (0 : Fin 2) = {0} := by decide
    have i1 : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
    simp [cross, walk, Fin.sum_univ_two, i0, i1]; ring
  have hx2 := mul_self_pos.2 hx
  have hy2 := mul_self_pos.2 hy
  have hp : 0 < x 1 * x 1 / 2 * (y 1 * y 1 / 2) := by positivity
  have hq : 0 ≤ x 1 * x 1 / 2 := by positivity
  have : rho x y ^ 2 = 1 := by
    unfold rho
    rw [h, h, h, ← Real.sqrt_mul hq, div_pow, Real.sq_sqrt hp.le]
    field_simp
  have h3 : (rho x y - 1) * (rho x y + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left; linarith
  · right; linarith

lemma two {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : Ω → ℝ} (mρ : Measurable r)
    (hlaw : P.map (fun ω => -r ω) = P.map r) (hvar : variance r P = ∫ ω, r ω ^ 2 ∂P)
    (h2 : ∀ᵐ ω ∂P, r ω = 1 ∨ r ω = -1) :
    P {ω | r ω = 1} = 1 / 2 ∧ P {ω | r ω = -1} = 1 / 2 ∧ variance r P = 1 := by
  have m1 : MeasurableSet {ω | r ω = 1} := mρ (measurableSet_singleton 1)
  have m2 : MeasurableSet {ω | r ω = -1} := mρ (measurableSet_singleton (-1))
  have heq : P {ω | r ω = -1} = P {ω | r ω = 1} := by
    have a : P.map (fun ω => -r ω) {1} = P ((fun ω => -r ω) ⁻¹' {1}) := Measure.map_apply mρ.neg (measurableSet_singleton (1 : ℝ))
    have b := Measure.map_apply mρ (measurableSet_singleton (1 : ℝ)) (μ := P)
    have c : (fun ω => -r ω) ⁻¹' {1} = {ω | r ω = -1} := by
      ext ω; simp [neg_eq_iff_eq_neg]
    rw [c] at a
    have d : P.map (fun ω => -r ω) {1} = P.map r {1} := by rw [hlaw]
    exact (a.symm.trans d).trans b
  have hsum : P {ω | r ω = 1} + P {ω | r ω = -1} = 1 := by
    rw [← measure_union _ m2]
    · rw [← prob_compl_eq_zero_iff (m1.union m2)]
      exact measure_mono_null (fun ω h h' => h h') (ae_iff.1 h2)
    · rw [Set.disjoint_left]; intro ω h h'
      simp only [Set.mem_ofPred_eq] at h h'; rw [h] at h'; norm_num at h'
  have half : P {ω | r ω = 1} = 1 / 2 := by
    rw [heq, ← two_mul] at hsum
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]; exact hsum
  refine ⟨half, heq.trans half, ?_⟩
  rw [hvar]
  have : ∫ ω, r ω ^ 2 ∂P = ∫ _, (1 : ℝ) ∂P := integral_congr_ae (h2.mono fun ω h => by
    rcases h with h | h <;> simp [h])
  rw [this]; simp

lemma gen {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXY : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) P) (hYY : iIndepFun Y P)
    (hsym : ∀ i, P.map (fun ω => -Y i ω) = P.map (Y i)) {ρ : Ω → ℝ}
    (hρ : ρ = fun ω => rho (fun i => X i ω) (fun i => Y i ω)) :
    Measurable ρ ∧ P.map (fun ω => -ρ ω) = P.map ρ ∧ (∀ k : ℕ, ∫ ω, ρ ω ^ (2 * k + 1) ∂P = 0) ∧
      variance ρ P = ∫ ω, ρ ω ^ 2 ∂P := by
  have mX : Measurable fun ω i => X i ω := measurable_pi_lambda _ hX
  have mY : Measurable fun ω i => Y i ω := measurable_pi_lambda _ hY
  have mY' : Measurable fun ω i => -Y i ω := measurable_pi_lambda _ fun i => (hY i).neg
  have mρ : Measurable ρ := by
    rw [hρ]
    have hq : Measurable (fun ω => ((fun i => X i ω, fun i => Y i ω) : (Fin n → ℝ) × (Fin n → ℝ))) := mX.prodMk mY
    have := Measurable.comp (f := fun ω => ((fun i => X i ω, fun i => Y i ω) : (Fin n → ℝ) × (Fin n → ℝ))) (rho_meas n) hq
    simpa only [Function.comp_def] using this
  have hYneg : P.map (fun ω i => -Y i ω) = P.map (fun ω i => Y i ω) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).1 hYY
    have h2 : iIndepFun (fun i ω => -Y i ω) P := iIndepFun.comp hYY (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => -Y i ω) (fun i => ((hY i).neg).aemeasurable)).1 h2
    rw [h1]
    refine h3.trans ?_
    exact congrArg Measure.pi (funext hsym)
  have hj : P.map (fun ω => ((fun i => X i ω), (fun i => -Y i ω))) = P.map (fun ω => ((fun i => X i ω), (fun i => Y i ω))) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable).1 hXY
    have h2 : IndepFun (fun ω i => X i ω) (fun ω i => -Y i ω) P :=
      hXY.comp (φ := id) (ψ := fun y => -y) measurable_id measurable_neg
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mY'.aemeasurable).1 h2
    rw [h1, h3, hYneg]
  have hlaw : P.map (fun ω => -ρ ω) = P.map ρ := by
    have h1 : (fun ω => -ρ ω) = (fun p : (Fin n → ℝ) × (Fin n → ℝ) => rho p.1 p.2) ∘
        (fun ω => ((fun i => X i ω), (fun i => -Y i ω))) := by
      funext ω; rw [hρ]; exact (rho_neg _ _).symm
    rw [h1, ← Measure.map_map (rho_meas n) (mX.prodMk mY'), hj, Measure.map_map (rho_meas n) (mX.prodMk mY), hρ]
    rfl
  have hodd : ∀ k : ℕ, ∫ ω, ρ ω ^ (2 * k + 1) ∂P = 0 := by
    intro k
    have h1 : ∫ ω, (-ρ ω) ^ (2 * k + 1) ∂P = ∫ ω, ρ ω ^ (2 * k + 1) ∂P := by
      rw [← integral_map (φ := fun ω => -ρ ω) (f := fun x : ℝ => x ^ (2 * k + 1)) mρ.neg.aemeasurable (by fun_prop),
        hlaw, integral_map mρ.aemeasurable (by fun_prop)]
    have h2 : ∀ ω, (-ρ ω) ^ (2 * k + 1) = -ρ ω ^ (2 * k + 1) := fun ω => Odd.neg_pow ⟨k, rfl⟩ _
    simp only [h2, integral_neg] at h1
    linarith
  have hvar : variance ρ P = ∫ ω, ρ ω ^ 2 ∂P := by
    refine variance_of_integral_eq_zero mρ.aemeasurable ?_
    simpa using hodd 0
  exact ⟨mρ, hlaw, hodd, hvar⟩

end Yule

open Yule OMA.S_arxiv_1909_02546_c2 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546_c2.main := by
  intro Ω _ P _ n X Y hX hY hXY hYY hsym ρ
  obtain ⟨mρ, hlaw, hodd, hvar⟩ := gen hX hY hXY hYY hsym (ρ := ρ) rfl
  refine ⟨hlaw, hodd, fun ω => rho_le _ _, hvar, ?_⟩
  intro hn hne
  subst hn
  exact two mρ hlaw hvar (hne.mono fun ω h => rho_two _ _ h.1 h.2)
