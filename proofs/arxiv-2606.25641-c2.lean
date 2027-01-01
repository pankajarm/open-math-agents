import OMAStatements.S_arxiv_2606_25641_c2
import Mathlib
namespace HR
open MeasureTheory Set

section abs
variable {S : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] (ν : Measure S) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

lemma contInt {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsFiniteMeasure m] {f : X → ℝ} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

structure Ultra (d : S → S → ℝ) : Prop where
  cont : Continuous (fun z : S × S => d z.1 z.2)
  nonneg : ∀ x y, 0 ≤ d x y
  le_one : ∀ x y, d x y ≤ 1
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x y ≤ max (d x z) (d z y)

variable {d : S → S → ℝ} (hd : Ultra d)
include hd

lemma ball_open {t : ℝ} (ht : 0 < t) (x : S) : IsOpen {y | d x y ≤ t} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hc : Continuous fun z => d y z := hd.cont.comp (continuous_const.prodMk continuous_id)
  have : {z | d y z < t} ∈ nhds y := (isOpen_lt hc continuous_const).mem_nhds (by simpa [hd.refl] using ht)
  filter_upwards [this] with z hz
  exact (hd.tri x z y).trans (max_le hy hz.le)

noncomputable def J (f : S → ℝ) (t : ℝ) : ℝ :=
  ∫ z : S × S, (if d z.1 z.2 ≤ t then f z.1 * f z.2 else 0) ∂(ν.prod ν)

lemma J_ge {f : S → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) (x0 : S) :
    (∫ y in {y | d x0 y ≤ t}, f y ∂ν) ^ 2 ≤ J (d := d) ν f t := by
  classical
  let s : Setoid S := ⟨fun x y => d x y ≤ t, fun x => by rw [hd.refl]; exact ht.le,
    fun {x y} h => by rw [hd.symm]; exact h, fun {x y z} h1 h2 => (hd.tri x z y).trans (max_le h1 h2)⟩
  have hdisc : DiscreteTopology (Quotient s) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change IsOpen ((Quotient.mk s) ⁻¹' {⟦x⟧})
      convert ball_open hd ht x using 1
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq]
      rw [Quotient.eq]
      change d y x ≤ t ↔ _
      rw [hd.symm]
  have : Finite (Quotient s) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (Quotient s)
  have hcl : ∀ x : S, {y | (⟦y⟧ : Quotient s) = ⟦x⟧} = {y | d x y ≤ t} := by
    intro x; ext y
    simp only [mem_setOf_eq]
    rw [Quotient.eq]
    change d y x ≤ t ↔ _
    rw [hd.symm]
  have hms : ∀ q : Quotient s, MeasurableSet {y | (⟦y⟧ : Quotient s) = q} := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => rw [hcl]; exact (ball_open hd ht x).measurableSet
  let g : Quotient s → S → ℝ := fun q => {y | (⟦y⟧ : Quotient s) = q}.indicator f
  have hg : ∀ q, Integrable (g q) ν := fun q => (contInt ν hf).indicator (hms q)
  have e1 : J (d := d) ν f t = ∑ q, (∫ y, g q y ∂ν) ^ 2 := by
    unfold J
    have : ∀ z : S × S, (if d z.1 z.2 ≤ t then f z.1 * f z.2 else 0) = ∑ q, g q z.1 * g q z.2 := by
      rintro ⟨x, y⟩
      simp only [g, indicator, mem_setOf_eq]
      rw [Finset.sum_eq_single (⟦x⟧ : Quotient s)]
      · have : ((⟦y⟧ : Quotient s) = ⟦x⟧) ↔ d x y ≤ t := by
          have := congrArg (fun A => y ∈ A) (hcl x)
          simpa using this
        by_cases h : d x y ≤ t
        · simp [h, this.2 h]
        · simp [h, mt this.1 h]
      · intro q _ hq
        simp [hq.symm]
      · simp
    simp_rw [this]
    rw [integral_finset_sum _ fun q _ => (hg q).mul_prod (hg q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_prod_mul, sq]
  rw [e1]
  have := Finset.single_le_sum (f := fun q => (∫ y, g q y ∂ν) ^ 2) (fun q _ => sq_nonneg _)
    (Finset.mem_univ (⟦x0⟧ : Quotient s))
  refine le_trans (le_of_eq ?_) this
  simp only [g]
  rw [integral_indicator (hms _), hcl]

lemma J_int {f : S → ℝ} (hf : Continuous f) :
    Integrable (fun w : (S × S) × ℝ => if d w.1.1 w.1.2 ≤ w.2 then f w.1.1 * f w.1.2 else 0)
      ((ν.prod ν).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have h1 : Integrable (fun z : S × S => f z.1 * f z.2) (ν.prod ν) := contInt _ (by fun_prop)
  have h2 := h1.comp_fst (volume.restrict (Ioc (0:ℝ) 1))
  have hm : MeasurableSet {w : (S × S) × ℝ | d w.1.1 w.1.2 ≤ w.2} :=
    (isClosed_le (hd.cont.comp continuous_fst) continuous_snd).measurableSet
  exact h2.indicator hm

lemma layer {f : S → ℝ} (hf : Continuous f) (h0 : ∫ x, f x ∂ν = 0) :
    ∫ z : S × S, f z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) = - ∫ t in Ioc (0:ℝ) 1, J (d := d) ν f t := by
  have hz : ∫ z : S × S, f z.1 * f z.2 ∂(ν.prod ν) = 0 := by rw [integral_prod_mul, h0]; simp
  have h1 : Integrable (fun z : S × S => f z.1 * f z.2) (ν.prod ν) := contInt _ (by fun_prop)
  have hsw := integral_integral_swap (f := fun (z : S × S) (t : ℝ) =>
    if d z.1 z.2 ≤ t then f z.1 * f z.2 else 0) (J_int ν hd hf)
  have : (fun t => J (d := d) ν f t) = fun t => ∫ z : S × S, (if d z.1 z.2 ≤ t then f z.1 * f z.2 else 0) ∂(ν.prod ν) := rfl
  rw [this, ← hsw]
  have h3 : ∀ z : S × S, ∫ t in Ioc (0:ℝ) 1, (if d z.1 z.2 ≤ t then f z.1 * f z.2 else 0) =
      f z.1 * f z.2 - f z.1 * f z.2 * d z.1 z.2 := by
    intro z
    have a0 := hd.nonneg z.1 z.2
    have a1 := hd.le_one z.1 z.2
    have : (fun t => if d z.1 z.2 ≤ t then f z.1 * f z.2 else 0) =
        (Ici (d z.1 z.2)).indicator fun _ => f z.1 * f z.2 := by
      ext t; simp [indicator]
    rw [this, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    rw [setIntegral_const, smul_eq_mul]
    have hv : volume.real (Ici (d z.1 z.2) ∩ Ioc (0:ℝ) 1) = 1 - d z.1 z.2 := by
      have hae : (Ici (d z.1 z.2) ∩ Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (d z.1 z.2) 1 := by
        have : (Ioi (d z.1 z.2) ∩ Ioc (0:ℝ) 1 : Set ℝ) = Ioc (d z.1 z.2) 1 := by
          ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
          · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
        rw [← this]
        exact (Ioi_ae_eq_Ici.symm).inter (ae_eq_refl _)
      rw [measureReal_congr hae]
      simp [Measure.real, a1]
    rw [hv]; ring
  simp_rw [h3]
  have h4 : Integrable (fun z : S × S => f z.1 * f z.2 * d z.1 z.2) (ν.prod ν) :=
    contInt _ (by have := hd.cont; fun_prop)
  rw [integral_sub h1 h4, hz]; ring

theorem neg {f : S → ℝ} (hf : Continuous f) (hdf : ∀ x y, d x y = 0 → f x = f y) (h0 : ∫ x, f x ∂ν = 0) :
    ∫ z : S × S, f z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) ≤ 0 ∧
    (∫ z : S × S, f z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) = 0 → ∀ x, f x = 0) := by
  rw [layer ν hd hf h0]
  have hJ0 : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ J (d := d) ν f t := by
    intro t ht
    rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
    · simp [J, integral_of_isEmpty]
    · exact (sq_nonneg _).trans (J_ge ν hd hf ht.1 x)
  constructor
  · exact neg_nonpos.2 (setIntegral_nonneg measurableSet_Ioc hJ0)
  intro hz x0
  rw [neg_eq_zero] at hz
  by_contra hx
  have hJi : IntegrableOn (fun t => J (d := d) ν f t) (Ioc (0:ℝ) 1) := (J_int ν hd hf).integral_prod_right
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hJ0)) hJi).1 hz
  -- small balls around x0
  obtain ⟨t0, ht0, ht01, hb⟩ : ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ 1 ∧ ∀ y, d x0 y ≤ t0 → f x0 ^ 2 / 2 ≤ f x0 * f y := by
    have hc : Continuous fun z => d x0 z := hd.cont.comp (continuous_const.prodMk continuous_id)
    have hA : IsCompact {y | f x0 * f y ≤ f x0 ^ 2 / 2} :=
      (isClosed_le (continuous_const.mul hf) continuous_const).isCompact
    rcases {y | f x0 * f y ≤ f x0 ^ 2 / 2}.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, le_rfl, fun y _ => ?_⟩
      have : y ∉ {y | f x0 * f y ≤ f x0 ^ 2 / 2} := by rw [he]; simp
      exact (not_le.1 this).le
    · obtain ⟨y1, hy1, hmin⟩ := hA.exists_isMinOn hne hc.continuousOn
      have hpos : 0 < d x0 y1 := by
        rcases (hd.nonneg x0 y1).lt_or_eq with h | h
        · exact h
        · exfalso
          have := hdf _ _ h.symm
          have h2 : f x0 * f y1 ≤ f x0 ^ 2 / 2 := hy1
          rw [← this] at h2
          have : 0 < f x0 ^ 2 := by positivity
          nlinarith
      refine ⟨d x0 y1 / 2, by positivity, by linarith [hd.le_one x0 y1], fun y hy => ?_⟩
      by_contra h
      have := hmin (show y ∈ {y | f x0 * f y ≤ f x0 ^ 2 / 2} from (not_le.1 h).le)
      simp only [mem_setOf_eq] at this
      linarith
  have hpos : ∀ t ∈ Ioc (0:ℝ) t0, 0 < J (d := d) ν f t := by
    intro t ht
    refine lt_of_lt_of_le ?_ (J_ge ν hd hf ht.1 x0)
    have hm := (ball_open hd ht.1 x0).measurableSet
    have hμ : 0 < ν.real {y | d x0 y ≤ t} := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨(ball_open hd ht.1 x0).measure_pos ν ⟨x0, by simp [hd.refl, ht.1.le]⟩, measure_lt_top _ _⟩
    have h1 : f x0 ^ 2 / 2 * ν.real {y | d x0 y ≤ t} ≤ f x0 * ∫ y in {y | d x0 y ≤ t}, f y ∂ν := by
      rw [← integral_const_mul, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        ((contInt ν hf).const_mul _).integrableOn hm fun y hy => hb y (le_trans hy ht.2)
    have h2 : 0 < f x0 ^ 2 / 2 * ν.real {y | d x0 y ≤ t} := by positivity
    have h3 : ∫ y in {y | d x0 y ≤ t}, f y ∂ν ≠ 0 := by
      intro h; rw [h, mul_zero] at h1; linarith
    positivity
  have hsub : Ioc (0:ℝ) t0 ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht01
  have h5 : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) t0)), False := by
    have := ae_restrict_of_ae_restrict_of_subset hsub hae
    filter_upwards [this, ae_restrict_mem measurableSet_Ioc] with t h1 h2
    exact absurd h1 (hpos t h2).ne'
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h5
  simp at h5
  linarith

theorem lorentz {f k : S → ℝ} (hf : Continuous f) (hdf : ∀ x y, d x y = 0 → f x = f y)
    (hk : Continuous k) (hdk : ∀ x y, d x y = 0 → k x = k y) (hkp : ∀ x, 0 < k x)
    (hne : ∃ x y, d x y ≠ 0)
    (h0 : ∫ z : S × S, f z.1 * k z.2 * d z.1 z.2 ∂(ν.prod ν) = 0) :
    ∫ z : S × S, f z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) ≤ 0 ∧
    (∫ z : S × S, f z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) = 0 → ∀ x, f x = 0) := by
  have hc := hd.cont
  obtain ⟨x1, y1, hxy⟩ := hne
  have hki : 0 < ∫ x, k x ∂ν :=
    hk.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace k)
      (fun x => (hkp x).le) (hkp x1).ne'
  have hkk : 0 < ∫ z : S × S, k z.1 * k z.2 * d z.1 z.2 ∂(ν.prod ν) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (x1, y1)) (by fun_prop)
      (HasCompactSupport.of_compactSpace _) (fun z => ?_) ?_
    · exact mul_nonneg (mul_pos (hkp _) (hkp _)).le (hd.nonneg _ _)
    · exact mul_ne_zero (mul_pos (hkp _) (hkp _)).ne' hxy
  have h0' : ∫ z : S × S, k z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) = 0 := by
    rw [← h0, ← integral_prod_swap]
    congr 1; funext z
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hd.symm]; ring
  set β := (∫ x, f x ∂ν) / ∫ x, k x ∂ν with hβ
  have hg0 : ∫ x, (f x - β * k x) ∂ν = 0 := by
    rw [integral_sub (contInt ν hf) ((contInt ν hk).const_mul β), integral_const_mul, hβ,
      div_mul_cancel₀ _ hki.ne', sub_self]
  have hneg := neg ν hd (f := fun x => f x - β * k x) (by fun_prop)
    (fun x y h => by rw [hdf x y h, hdk x y h]) hg0
  have hexp : ∫ z : S × S, (f z.1 - β * k z.1) * (f z.2 - β * k z.2) * d z.1 z.2 ∂(ν.prod ν) =
      ∫ z : S × S, f z.1 * f z.2 * d z.1 z.2 ∂(ν.prod ν) +
        β ^ 2 * ∫ z : S × S, k z.1 * k z.2 * d z.1 z.2 ∂(ν.prod ν) := by
    have i1 : Integrable (fun z : S × S => f z.1 * f z.2 * d z.1 z.2) (ν.prod ν) := contInt _ (by fun_prop)
    have i2 : Integrable (fun z : S × S => β * (f z.1 * k z.2 * d z.1 z.2)) (ν.prod ν) := contInt _ (by fun_prop)
    have i3 : Integrable (fun z : S × S => β * (k z.1 * f z.2 * d z.1 z.2)) (ν.prod ν) := contInt _ (by fun_prop)
    have i4 : Integrable (fun z : S × S => β ^ 2 * (k z.1 * k z.2 * d z.1 z.2)) (ν.prod ν) := contInt _ (by fun_prop)
    have : ∀ z : S × S, (f z.1 - β * k z.1) * (f z.2 - β * k z.2) * d z.1 z.2 =
        f z.1 * f z.2 * d z.1 z.2 + β ^ 2 * (k z.1 * k z.2 * d z.1 z.2)
         - (β * (f z.1 * k z.2 * d z.1 z.2) + β * (k z.1 * f z.2 * d z.1 z.2)) := by
      intro z; ring
    simp_rw [this]
    have j1 := integral_sub (i1.add i4) (i2.add i3)
    have j2 := integral_add i1 i4
    have j3 := integral_add i2 i3
    simp only [Pi.add_apply] at j1
    rw [j1, j2, j3, integral_const_mul, integral_const_mul, integral_const_mul, h0, h0']
    ring
  rw [hexp] at hneg
  have hb : 0 ≤ β ^ 2 * ∫ z : S × S, k z.1 * k z.2 * d z.1 z.2 ∂(ν.prod ν) := by positivity
  refine ⟨by linarith [hneg.1], fun hz => ?_⟩
  have hb0 : β ^ 2 * ∫ z : S × S, k z.1 * k z.2 * d z.1 z.2 ∂(ν.prod ν) = 0 := by linarith [hneg.1]
  have hβ0 : β = 0 := by
    rcases mul_eq_zero.1 hb0 with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd h hkk.ne'
  intro x
  have := hneg.2 (by linarith) x
  rw [hβ0] at this
  simpa using this
end abs

section padic
open OMA.S_arxiv_2606_25641_c2 Matrix
variable {p : ℕ} [Fact p.Prime]

abbrev V (p : ℕ) [Fact p.Prime] := Fin 3 → ℤ_[p]

lemma prim_open : IsOpen (Prim p) := by
  have : Prim p = ⋃ i, {x | IsUnit (x i)} := by ext; simp [Prim]
  rw [this]
  refine isOpen_iUnion fun i => ?_
  have h : Continuous fun x : V p => x i := continuous_apply i
  exact (Units.isOpen (R := ℤ_[p])).preimage h

lemma prim_closed : IsClosed (Prim p) := by
  have : Prim p = ⋃ i, {x | ‖x i‖ = 1} := by ext; simp [Prim, PadicInt.isUnit_iff]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i).norm continuous_const

/-- minors -/
noncomputable def w (x y : V p) (j k : Fin 3) : ℤ_[p] := x j * y k - x k * y j

/-- the distance -/
noncomputable def D (x y : V p) : ℝ := ‖crossProduct x y‖

lemma D_nonneg (x y : V p) : 0 ≤ D x y := norm_nonneg _

lemma D_le {x y : V p} {r : ℝ} (hr : 0 ≤ r) (h : ∀ j k, ‖w x y j k‖ ≤ r) : D x y ≤ r := by
  unfold D
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [cross_apply]
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

lemma w_le (x y : V p) (j k : Fin 3) : ‖w x y j k‖ ≤ D x y := by
  have h : ∀ i, ‖(crossProduct x y) i‖ ≤ D x y := fun i => norm_le_pi_norm _ i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hz : (0:ℝ) ≤ D x y := norm_nonneg _
  rw [cross_apply] at h0 h1 h2
  simp at h0 h1 h2
  fin_cases j <;> fin_cases k <;> simp only [w]
  · simpa using hz
  · exact h2
  · rw [norm_sub_rev]; exact h1
  · rw [norm_sub_rev]; exact h2
  · simpa using hz
  · exact h0
  · exact h1
  · rw [norm_sub_rev]; exact h0
  · simpa using hz

lemma w_swap (x y : V p) (j k : Fin 3) : w x y j k = - w y x j k := by simp [w]; ring

lemma D_symm (x y : V p) : D x y = D y x := by
  apply le_antisymm
  · exact D_le (norm_nonneg _) fun j k => by rw [w_swap, norm_neg]; exact w_le _ _ _ _
  · exact D_le (norm_nonneg _) fun j k => by rw [w_swap, norm_neg]; exact w_le _ _ _ _

lemma D_tri (x y z : V p) (hz : z ∈ Prim p) : D x y ≤ max (D x z) (D z y) := by
  obtain ⟨i, hi⟩ := hz
  have hi1 := PadicInt.isUnit_iff.1 hi
  have hM : 0 ≤ max (D x z) (D z y) := le_max_of_le_left (norm_nonneg _)
  refine D_le hM fun j k => ?_
  have key : z i ^ 2 * w x y j k = (w x z j i * w y z k i - w x z k i * w y z j i)
      + (z i * y i * w x z j k + z i * x i * w z y j k) := by simp only [w]; ring
  have e : ‖w x y j k‖ = ‖z i ^ 2 * w x y j k‖ := by rw [norm_mul, norm_pow, hi1]; simp
  have m1 : ∀ a b : ℤ_[p], ‖a‖ ≤ max (D x z) (D z y) → ‖a * b‖ ≤ max (D x z) (D z y) := by
    intro a b ha
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one b)).trans ha
  have hx : ∀ j k, ‖w x z j k‖ ≤ max (D x z) (D z y) := fun j k => (w_le x z j k).trans (le_max_left _ _)
  have hy : ∀ j k, ‖w z y j k‖ ≤ max (D x z) (D z y) := fun j k => (w_le z y j k).trans (le_max_right _ _)
  rw [e, key]
  refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [sub_eq_add_neg]
    refine (PadicInt.nonarchimedean _ _).trans (max_le (m1 _ _ (hx _ _)) ?_)
    rw [norm_neg]; exact m1 _ _ (hx _ _)
  · refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [mul_comm]; exact m1 _ _ (hx _ _)
    · rw [mul_comm]; exact m1 _ _ (hy _ _)

lemma D_cont : Continuous fun z : V p × V p => D z.1 z.2 := by
  unfold D
  refine Continuous.norm (continuous_pi fun i => ?_)
  simp only [cross_apply]
  fin_cases i <;> simp <;> fun_prop

lemma D_zero {x y : V p} (hx : x ∈ Prim p) (hy : y ∈ Prim p) (h : D x y = 0) :
    ∃ u : ℤ_[p]ˣ, y = (u : ℤ_[p]) • x := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hw : ∀ a b, x a * y b = x b * y a := by
    intro a b
    have := (w_le x y a b).trans h.le
    have := norm_le_zero_iff.1 this
    exact sub_eq_zero.1 this
  obtain ⟨a, ha⟩ := hi
  have h1 : ∀ b, y b = (↑a⁻¹ * y i) * x b := by
    intro b
    have := hw i b
    rw [← ha] at this
    rw [mul_assoc, mul_comm (y i), ← this, Units.inv_mul_cancel_left]
  have h2 : IsUnit (↑a⁻¹ * y i) := by
    rw [h1 j] at hj
    exact isUnit_of_mul_isUnit_left hj
  exact ⟨h2.unit, funext fun b => by simpa using h1 b⟩

variable [MeasurableSpace (V p)] [BorelSpace (V p)] (μ : Measure (V p)) [μ.IsAddHaarMeasure]

lemma mp (e : V p ≃+ V p) (h1 : Continuous e) (_h2 : Continuous e.symm) : MeasurePreserving e μ μ := by
  exact AddMonoidHom.measurePreserving (f := e.toAddMonoidHom) h1 e.surjective rfl

lemma int_equiv (e : V p ≃+ V p) (h1 : Continuous e) (h2 : Continuous e.symm)
    (hS : ∀ z, e z ∈ Prim p ↔ z ∈ Prim p) (F : V p → ℝ) :
    ∫ z in Prim p, F (e z) ∂μ = ∫ z in Prim p, F z ∂μ := by
  have hemb : MeasurableEmbedding e := (Homeomorph.mk e.toEquiv h1 h2).measurableEmbedding
  have := (mp μ e h1 h2).setIntegral_preimage_emb hemb F (Prim p)
  have hp : e ⁻¹' (Prim p) = Prim p := by ext z; exact hS z
  rwa [hp] at this

/-- swap of coordinates -/
noncomputable def swp (i : Fin 3) : V p ≃+ V p where
  toFun z := fun j => z (Equiv.swap 0 i j)
  invFun z := fun j => z (Equiv.swap 0 i j)
  left_inv z := by ext j; simp
  right_inv z := by ext j; simp
  map_add' x y := rfl

lemma int_coord (i : Fin 3) : ∫ z in Prim p, ‖z i‖ ∂μ = ∫ z in Prim p, ‖z 0‖ ∂μ := by
  have := int_equiv μ (swp i) (continuous_pi fun j => continuous_apply _) (continuous_pi fun j => continuous_apply _)
    (fun z => by
      constructor
      · rintro ⟨j, hj⟩; exact ⟨_, hj⟩
      · rintro ⟨j, hj⟩; exact ⟨Equiv.swap 0 i j, by simpa [swp] using hj⟩) (fun z => ‖z 0‖)
  simpa [swp] using this

/-- shear -/
noncomputable def shear (i : Fin 3) (v : V p) (hv : v i = 1) : V p ≃+ V p where
  toFun z := Function.update z i (∑ j, v j * z j)
  invFun z := Function.update z i (2 * z i - ∑ j, v j * z j)
  left_inv z := by
    ext j
    congr 1
    fin_cases i <;> simp at hv <;> fin_cases j <;> simp [Fin.sum_univ_three, hv, Function.update] <;> ring
  right_inv z := by
    ext j
    congr 1
    fin_cases i <;> simp at hv <;> fin_cases j <;> simp [Fin.sum_univ_three, hv, Function.update] <;> ring
  map_add' x y := by
    ext j
    congr 1
    by_cases h : j = i
    · subst h; simp [mul_add, Finset.sum_add_distrib]
    · simp [h]

lemma shear_prim (i : Fin 3) (v : V p) (hv : v i = 1) (z : V p) : shear i v hv z ∈ Prim p ↔ z ∈ Prim p := by
  have hs : ∀ j, j ≠ i → shear i v hv z j = z j := fun j hj => by simp [shear, hj]
  have hi : shear i v hv z i = z i + ∑ j ∈ Finset.univ.erase i, v j * z j := by
    have : shear i v hv z i = ∑ j, v j * z j := by simp [shear]
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hv, one_mul]
  by_cases h : ∃ j, j ≠ i ∧ IsUnit (z j)
  · obtain ⟨j, hj, hu⟩ := h
    exact ⟨fun _ => ⟨j, hu⟩, fun _ => ⟨j, by rw [hs j hj]; exact hu⟩⟩
  · push Not at h
    have hm : ∑ j ∈ Finset.univ.erase i, v j * z j ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_
      exact (IsLocalRing.mem_maximalIdeal _).2 (h j (Finset.ne_of_mem_erase hj))
    have key : IsUnit (shear i v hv z i) ↔ IsUnit (z i) := by
      rw [hi, ← not_iff_not]
      change _ ∈ nonunits _ ↔ _ ∈ nonunits _
      rw [← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.mem_maximalIdeal]
      exact Ideal.add_mem_iff_left _ hm
    have h' : ∀ x : V p, (∀ j, j ≠ i → ¬ IsUnit (x j)) → (x ∈ Prim p ↔ IsUnit (x i)) := by
      intro x hx
      constructor
      · rintro ⟨j, hj⟩
        by_cases hji : j = i
        · rwa [hji] at hj
        · exact absurd hj (hx j hji)
      · exact fun h => ⟨i, h⟩
    rw [h' z h, h' _ (fun j hj => by rw [hs j hj]; exact h j hj), key]

/-- every vector is a multiple of one with a coordinate equal to 1 -/
lemma factor (v : V p) : ∃ (i : Fin 3) (v' : V p), v' i = 1 ∧ v = v i • v' ∧ ‖v i‖ = ‖v‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨0, Finset.mem_univ _⟩
  have hn : ‖v i‖ = ‖v‖ := le_antisymm (norm_le_pi_norm v i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have hd : ∀ j, ∃ c, v j = v i * c := by
    intro j
    have hj := hi j (Finset.mem_univ j)
    by_cases h0 : v i = 0
    · refine ⟨0, ?_⟩
      rw [h0, norm_zero] at hj
      rw [norm_le_zero_iff.1 hj, mul_zero]
    · have h0' : (v i : ℚ_[p]) ≠ 0 := by simpa using h0
      refine ⟨⟨(v j : ℚ_[p]) / v i, ?_⟩, ?_⟩
      · rw [norm_div]
        exact div_le_one_of_le₀ hj (norm_nonneg _)
      · apply Subtype.ext
        change (v j : ℚ_[p]) = (v i : ℚ_[p]) * ((v j : ℚ_[p]) / v i)
        field_simp
  choose c hc using hd
  by_cases h0 : v i = 0
  · refine ⟨i, fun _ => 1, rfl, ?_, hn⟩
    ext j
    rw [hc j, h0]; simp
  · refine ⟨i, Function.update c i 1, by simp, ?_, hn⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, ← hc j]

lemma int_det (x y : V p) : ∫ z in Prim p, ‖Matrix.det (Matrix.of ![x, y, z])‖ ∂μ =
    D x y * ∫ z in Prim p, ‖z 0‖ ∂μ := by
  have h1 : ∀ z : V p, Matrix.det (Matrix.of ![x, y, z]) = ∑ j, (crossProduct x y) j * z j := by
    intro z
    rw [Matrix.det_fin_three, Fin.sum_univ_three, cross_apply]
    simp; ring
  obtain ⟨i, v', hv, hv2, hn⟩ := factor (crossProduct x y)
  have h2 : ∀ z : V p, ‖Matrix.det (Matrix.of ![x, y, z])‖ = D x y * ‖shear i v' hv z i‖ := by
    intro z
    have : shear i v' hv z i = ∑ j, v' j * z j := by simp [shear]
    rw [h1, this, D, ← hn, ← norm_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hv2]
    simp [mul_assoc]
  simp_rw [h2]
  rw [integral_const_mul]
  congr 1
  rw [int_equiv μ (shear i v' hv) ?_ ?_ (shear_prim i v' hv) (fun z => ‖z i‖), int_coord]
  · change Continuous fun z : V p => Function.update z i (∑ j, v' j * z j)
    fun_prop
  · change Continuous fun z : V p => Function.update z i (2 * z i - ∑ j, v' j * z j)
    fun_prop

instance : CompactSpace (Prim p) := isCompact_iff_compactSpace.1 prim_closed.isCompact

/-- measure on primitive vectors -/
noncomputable def nu : Measure (Prim p) := μ.comap Subtype.val

instance : IsFiniteMeasure (nu μ) := by
  constructor
  rw [nu, comap_subtype_coe_apply prim_open.measurableSet]
  exact measure_lt_top _ _

instance : (nu μ).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rw [nu, comap_subtype_coe_apply prim_open.measurableSet]
  exact ((prim_open.isOpenMap_subtype_val U hU).measure_pos μ (hne.image _)).ne'

omit [MeasurableSpace (V p)] [BorelSpace (V p)] in
lemma D_self (x : V p) : D x x = 0 :=
  le_antisymm (D_le le_rfl fun j k => by rw [w, mul_comm, sub_self, norm_zero]) (D_nonneg _ _)

omit [MeasurableSpace (V p)] [BorelSpace (V p)] in
lemma D_le_one (x y : V p) : D x y ≤ 1 := D_le zero_le_one fun _ _ => PadicInt.norm_le_one _

omit [MeasurableSpace (V p)] [BorelSpace (V p)] in
lemma D_cont' : Continuous fun z : Prim p × Prim p => D (z.1 : V p) (z.2 : V p) := by
  have h : Continuous fun z : Prim p × Prim p => ((z.1 : V p), (z.2 : V p)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact Continuous.comp (g := fun z : V p × V p => D z.1 z.2)
    (f := fun z : Prim p × Prim p => ((z.1 : V p), (z.2 : V p))) D_cont h

omit [MeasurableSpace (V p)] [BorelSpace (V p)] in
lemma ultra : Ultra (fun x y : Prim p => D (x : V p) (y : V p)) :=
  ⟨D_cont', fun _ _ => D_nonneg _ _, fun x y => D_le_one (x : V p) y, fun x => D_self (x : V p),
    fun x y => D_symm (x : V p) y, fun x y z => D_tri (x : V p) y z z.2⟩

lemma triple_eq (f g : V p → ℝ) (hf : Continuous f) (hg : Continuous g) :
    triple p μ f g (fun _ => 1) = (∫ z in Prim p, ‖z 0‖ ∂μ) *
      ∫ z : Prim p × Prim p, f z.1 * g z.2 * D (z.1 : V p) z.2 ∂((nu μ).prod (nu μ)) := by
  have hF : Continuous fun z : Prim p × Prim p => f z.1 * g z.2 * D (z.1 : V p) (z.2 : V p) :=
    ((hf.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hg.comp (continuous_subtype_val.comp continuous_snd))).mul D_cont'
  have hI := integral_prod _ (contInt ((nu μ).prod (nu μ)) hF)
  rw [hI, ← integral_const_mul]
  unfold triple
  rw [← integral_subtype_comap prim_open.measurableSet]
  congr 1; funext x
  rw [← integral_const_mul, ← integral_subtype_comap prim_open.measurableSet]
  congr 1; funext y
  simp_rw [mul_one]
  rw [integral_const_mul, int_det]; ring

lemma c_pos : 0 < ∫ z in Prim p, ‖z 0‖ ∂μ := by
  rw [← integral_subtype_comap prim_open.measurableSet]
  have h1 : (fun _ => 1 : V p) ∈ Prim p := ⟨0, isUnit_one⟩
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := nu μ) (x := ⟨_, h1⟩)
    (f := fun z : Prim p => ‖(z : V p) 0‖) ((continuous_apply 0).comp continuous_subtype_val).norm
    (HasCompactSupport.of_compactSpace _) (fun z => norm_nonneg _) (by simp)

lemma ne : ∃ x y : Prim p, D (x : V p) y ≠ 0 := by
  refine ⟨⟨![1, 0, 0], 0, by simp⟩, ⟨![0, 1, 0], 1, by simp⟩, fun h => ?_⟩
  have := (w_le (![1, 0, 0] : V p) ![0, 1, 0] 0 1).trans h.le
  simp [w] at this
  linarith
end padic
end HR

open HR OMA.S_arxiv_2606_25641_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641_c2.main := by
  intro p _ _ _ μ _ f k hf hk hkp h0
  have hc := c_pos μ
  rw [triple_eq μ f k hf.1 hk.1] at h0
  rw [triple_eq μ f f hf.1 hf.1]
  have h1 := (mul_eq_zero.1 h0).resolve_left hc.ne'
  have inv : ∀ g : V p → ℝ, IsDensity p g → ∀ x y : Prim p, D (x : V p) y = 0 → g x = g y := by
    intro g hg x y h
    obtain ⟨u, hu⟩ := D_zero x.2 y.2 h
    rw [hu, hg.2]
  obtain ⟨a, b⟩ := lorentz (nu μ) ultra (f := fun x => f x) (k := fun x => k x)
    (hf.1.comp continuous_subtype_val) (inv f hf) (hk.1.comp continuous_subtype_val) (inv k hk)
    (fun x => hkp x x.2) ne h1
  have h2 := mul_nonpos_of_nonneg_of_nonpos hc.le a
  refine ⟨neg_nonneg.2 h2, ?_⟩
  rintro ⟨x, hx, hfx⟩
  refine neg_pos.2 (lt_of_le_of_ne h2 fun h => hfx (b ((mul_eq_zero.1 h).resolve_left hc.ne') ⟨x, hx⟩))
