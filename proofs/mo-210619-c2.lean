import OMAStatements.S_mo_210619_c2
import Mathlib

namespace P210619
open OMA.S_mo_210619_c2 MeasureTheory Set ProbabilityTheory
open scoped ENNReal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- An affine injection multiplies `k`-dimensional measure by a constant `0 < c < ∞`. -/
lemma scale {n k : ℕ} (hk : Module.finrank ℝ F = k) (μ : Measure F) [μ.IsAddHaarMeasure]
    (L : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hL : Function.Injective L)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ S : Set F, (Measure.hausdorffMeasure k :
      Measure (EuclideanSpace ℝ (Fin n))) ((fun z => p + L z) '' S) = c * μ S := by
  subst hk
  set d : ℝ := (Module.finrank ℝ F : ℝ)
  have hd : 0 ≤ d := by positivity
  have hemb : MeasurableEmbedding L :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).measurableEmbedding
  set ν : Measure F := Measure.comap L (Measure.hausdorffMeasure d) with hν
  have nu : ∀ S, ν S = Measure.hausdorffMeasure d (L '' S) := fun S => hemb.comap_apply _ S
  have inv : ν.IsAddLeftInvariant := by
    have := Measure.IsAddLeftInvariant.comap (f := L.toAddMonoidHom) (G := F)
      (Measure.hausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin n))) hemb
    exact this
  obtain ⟨K, hK, hK'⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have lip := (LinearMap.toContinuousLinearMap L).lipschitz
  have fin : IsFiniteMeasureOnCompacts ν := ⟨fun C hC => by
    rw [nu]
    refine (lip.hausdorffMeasure_image_le hd C).trans_lt ?_
    exact ENNReal.mul_lt_top (by simp [ENNReal.rpow_lt_top_of_nonneg hd]) hC.measure_lt_top⟩
  have op : ν.IsOpenPosMeasure := ⟨fun U hU hne h0 => by
    have h1 := hK'.le_hausdorffMeasure_image hd U
    rw [nu] at h0
    rw [h0, mul_zero] at h1
    exact (hU.measure_pos _ hne).ne' (le_antisymm h1 bot_le)⟩
  have haar : ν.IsAddHaarMeasure := { }
  refine ⟨Measure.addHaarScalarFactor ν μ, ?_, ENNReal.coe_ne_top, fun S => ?_⟩
  · exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ).ne'
  · have e : (fun z => p + L z) '' S = (fun w => p + w) '' (L '' S) := by rw [image_image]
    rw [e, (isometry_add_left p).hausdorffMeasure_image (Or.inl hd), ← nu]
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν μ]
    rfl

lemma push {n k : ℕ} (hk : Module.finrank ℝ F = k) (μ : Measure F) [μ.IsAddHaarMeasure]
    (L : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hL : Function.Injective L)
    (p : EuclideanSpace ℝ (Fin n)) {P : Set (EuclideanSpace ℝ (Fin n))} (hP : MeasurableSet P)
    (hr : ∀ w ∈ P, ∃ z, p + L z = w) :
    Measure.map (fun z => p + L z) (cond μ {z | p + L z ∈ P}) = unif k P := by
  obtain ⟨c, h0, h1, hc⟩ := scale hk μ L hL p
  have hm : Measurable fun z => p + L z :=
    (continuous_const.add (LinearMap.toContinuousLinearMap L).continuous).measurable
  have hQ : MeasurableSet {z | p + L z ∈ P} := hm hP
  have e : ∀ S, (fun z => p + L z) '' ({z | p + L z ∈ P} ∩ (fun z => p + L z) ⁻¹' S) = P ∩ S := by
    intro S; ext w; constructor
    · rintro ⟨z, ⟨a, b⟩, rfl⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; obtain ⟨z, rfl⟩ := hr w a; exact ⟨z, ⟨a, b⟩, rfl⟩
  have e0 := hc {z | p + L z ∈ P}
  have e1 := e univ
  rw [preimage_univ, inter_univ, inter_univ] at e1
  rw [e1] at e0
  ext S hS
  rw [Measure.map_apply hm hS, cond_apply hQ, unif, cond_apply hP, e0, ← e S, hc,
    ENNReal.mul_inv (Or.inl h0) (Or.inl h1)]
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel h0 h1, one_mul]

section
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

lemma poly_meas : MeasurableSet (poly A b) := by
  refine IsClosed.measurableSet ?_
  have h : poly A b = (⋂ i, {w : EuclideanSpace ℝ (Fin n) | 0 ≤ w i}) ∩
      ({w | ∑ i, w i = 1} ∩ {w | A.mulVec (fun i => w i) = b}) := by
    ext w; simp [poly]
  rw [h]
  refine (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq ?_ (by fun_prop)))
  exact Continuous.matrix_mulVec continuous_const (by fun_prop)

variable {A b} {p : EuclideanSpace ℝ (Fin n)}

lemma homog_sub (h1 : ∑ i, p i = 1) (h2 : A.mulVec (fun i => p i) = b)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ poly A b) : Homog A (w - p) := by
  refine ⟨by simp [hw.2.1, h1], ?_⟩
  have : (fun i => (w - p) i) = (fun i => w i) - fun i => p i := by ext i; simp
  rw [this, Matrix.mulVec_sub, hw.2.2, h2, sub_self]

lemma mem_iff (h1 : ∑ i, p i = 1) (h2 : A.mulVec (fun i => p i) = b)
    {v : EuclideanSpace ℝ (Fin n)} (hv : Homog A v) :
    p + v ∈ poly A b ↔ ∀ i, 0 ≤ (p + v) i := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · simp [Finset.sum_add_distrib, hv.1, h1]
  · have : (fun i => (p + v) i) = (fun i => p i) + fun i => v i := by ext i; simp
    rw [this, Matrix.mulVec_add, h2, hv.2, add_zero]

lemma bdd : Bornology.IsBounded (poly A b) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := √n)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have : ∀ i ∈ Finset.univ, ‖w i‖ ^ 2 ≤ (1 : ℝ) := fun i _ => by
    have := Finset.single_le_sum (f := fun i => w i) (fun j _ => hw.1 j) (Finset.mem_univ i)
    rw [hw.2.1] at this
    rw [Real.norm_of_nonneg (hw.1 i)]
    exact pow_le_one₀ (hw.1 i) this
  simpa using Finset.sum_le_sum this

lemma prob (h1 : ∑ i, p i = 1) (h2 : A.mulVec (fun i => p i) = b) {k : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : Function.Injective L) (hr : ∀ v, Homog A v ↔ v ∈ LinearMap.range L)
    (hw : ∃ w ∈ poly A b, ∀ i, 0 < w i) : IsProbabilityMeasure (unif k (poly A b)) := by
  obtain ⟨c, h0, htop, hc⟩ := scale (k := k) (by simp) volume L hL p
  have cont : Continuous fun z => p + L z :=
    continuous_const.add (LinearMap.toContinuousLinearMap L).continuous
  set Q := {z | p + L z ∈ poly A b} with hQ
  have e : (fun z => p + L z) '' Q = poly A b := by
    ext w; constructor
    · rintro ⟨z, h, rfl⟩; exact h
    · intro h
      obtain ⟨z, hz⟩ := (hr _).1 (homog_sub h1 h2 h)
      have : p + L z = w := by rw [hz]; abel
      exact ⟨z, by rw [hQ, mem_ofPred_eq, this]; exact h, this⟩
  have hm := hc Q
  rw [e] at hm
  have v0 : volume Q ≠ 0 := by
    obtain ⟨w, hwP, hwi⟩ := hw
    obtain ⟨z, hz⟩ := (hr _).1 (homog_sub h1 h2 hwP)
    have hzw : p + L z = w := by rw [hz]; abel
    have ho : IsOpen {z | ∀ i, 0 < (p + L z) i} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp cont)
    have hs : {z | ∀ i, 0 < (p + L z) i} ⊆ Q := fun z hz =>
      (mem_iff h1 h2 ((hr _).2 ⟨z, rfl⟩)).2 fun i => (hz i).le
    exact ((ho.measure_pos volume ⟨z, fun i => by rw [hzw]; exact hwi i⟩).trans_le (measure_mono hs)).ne'
  have v1 : volume Q ≠ ∞ := by
    obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
    have hK2 : AntilipschitzWith K fun z => p + L z := fun x y => by
      rw [edist_add_left]; exact hK x y
    exact (hK2.isBounded_preimage bdd).measure_lt_top.ne
  exact cond_isProbabilityMeasure_of_finite (by rw [hm]; exact mul_ne_zero h0 v0)
    (by rw [hm]; exact ENNReal.mul_ne_top htop v1)

end

end P210619

open P210619 OMA.S_mo_210619_c2 MeasureTheory Set ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_210619_c2.main := by
  intro m n A b p h1 h2
  refine ⟨fun k L hL hr => ⟨prob h1 h2 L hL hr, ?_⟩, ?_⟩
  · rw [← push (by simp) volume L hL p (poly_meas A b) fun w hw => ?_]
    · congr 2
      ext z; exact (mem_iff h1 h2 ((hr _).2 ⟨z, rfl⟩)).symm
    · obtain ⟨z, hz⟩ := (hr _).1 (homog_sub h1 h2 hw)
      exact ⟨z, by rw [hz]; abel⟩
  · intro d lo hi hd hr hne hlo hhi hlt
    have hs : ∑ i, d i = 0 := ((hr d).2 ⟨1, by simp⟩).1
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra h; push Not at h; exact hd (by ext i; simpa using h i)
    have npos : Nonempty {i // 0 < d i} := by
      by_contra h
      rw [not_nonempty_iff, isEmpty_subtype] at h
      exact hj ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => not_lt.1 (h i)).1 hs j (Finset.mem_univ j))
    have nneg : Nonempty {i // d i < 0} := by
      by_contra h
      rw [not_nonempty_iff, isEmpty_subtype] at h
      exact hj ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => not_lt.1 (h i)).1 hs j (Finset.mem_univ j))
    have key : ∀ t : ℝ, p + t • d ∈ poly A b ↔ lo ≤ t ∧ t ≤ hi := by
      intro t
      rw [mem_iff h1 h2 ((hr _).2 ⟨t, rfl⟩), hlo, hhi, ciSup_le_iff (finite_range _).bddAbove,
        le_ciInf_iff (finite_range _).bddBelow]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · intro h
        exact ⟨fun i => by rw [div_le_iff₀ i.2]; linarith [h i],
          fun i => by rw [le_div_iff₀ (neg_pos.2 i.2)]; linarith [h i]⟩
      · rintro ⟨a, c⟩ i
        rcases lt_trichotomy (d i) 0 with h | h | h
        · have := c ⟨i, h⟩
          rw [le_div_iff₀ (neg_pos.2 h)] at this; simp only at this; linarith
        · obtain ⟨w, hw⟩ := hne
          obtain ⟨r, hr'⟩ := (hr _).1 (homog_sub h1 h2 hw)
          have h3 := hw.1 i
          have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hr'
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h, mul_zero] at h4
          rw [h]; linarith
        · have := a ⟨i, h⟩
          rw [div_le_iff₀ h] at this; simp only at this; linarith
    have hpos : 0 < hi - lo := by linarith
    have hne' : (hi - lo) • d ≠ 0 := smul_ne_zero hpos.ne' hd
    have hL : Function.Injective (LinearMap.toSpanSingleton ℝ _ ((hi - lo) • d)) := by
      intro a b hab
      simp only [LinearMap.toSpanSingleton_apply] at hab
      exact smul_left_injective ℝ hne' hab
    have e : ∀ u : ℝ, p + lo • d + LinearMap.toSpanSingleton ℝ _ ((hi - lo) • d) u =
        p + (lo + (hi - lo) * u) • d := by
      intro u; rw [LinearMap.toSpanSingleton_apply]; module
    have P := push (k := 1) (by simp) (volume : Measure ℝ) _ hL (p + lo • d) (poly_meas A b)
      fun w hw => by
        obtain ⟨t, ht⟩ := (hr _).1 (homog_sub h1 h2 hw)
        refine ⟨(t - lo) / (hi - lo), ?_⟩
        rw [e, mul_div_cancel₀ _ hpos.ne', add_sub_cancel, ← ht]; abel
    have e2 : {u : ℝ | p + lo • d + LinearMap.toSpanSingleton ℝ _ ((hi - lo) • d) u ∈ poly A b} =
        Icc 0 1 := by
      ext u
      rw [mem_ofPred_eq, e, key, mem_Icc]
      constructor
      · rintro ⟨a, c⟩; constructor <;> nlinarith
      · rintro ⟨a, c⟩; constructor <;> nlinarith
    rw [e2] at P
    simp only [e] at P
    rw [← P, ProbabilityTheory.cond]; simp
