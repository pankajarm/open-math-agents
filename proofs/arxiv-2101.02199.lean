import OMAStatements.S_arxiv_2101_02199
import Mathlib

namespace OMA.W271

def sig {ι : Type*} (p : ι → Prop) [DecidablePred p] : ι ⊕ ι → ι ⊕ ι
  | Sum.inl y => if p y then Sum.inr y else Sum.inl y
  | Sum.inr y => if p y then Sum.inl y else Sum.inr y

theorem sig_sig {ι : Type*} (p : ι → Prop) [DecidablePred p] (k : ι ⊕ ι) :
    sig p (sig p k) = k := by
  rcases k with y | y <;> by_cases h : p y <;> simp [sig, h]

theorem mp {ι : Type*} [Fintype ι] (ν : ι ⊕ ι → MeasureTheory.Measure ℝ)
    [∀ k, MeasureTheory.IsProbabilityMeasure (ν k)] (hν : ∀ y, ν (Sum.inl y) = ν (Sum.inr y))
    (p : ι → Prop) [DecidablePred p] :
    MeasureTheory.MeasurePreserving (fun z : ι ⊕ ι → ℝ => fun k => z (sig p k))
      (MeasureTheory.Measure.pi ν) (MeasureTheory.Measure.pi ν) := by
  have hmeas : Measurable (fun z : ι ⊕ ι → ℝ => fun k => z (sig p k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  refine ⟨hmeas, ?_⟩
  refine (MeasureTheory.Measure.pi_eq (fun s hs => ?_)).symm
  rw [MeasureTheory.Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : ι ⊕ ι → ℝ => fun k => z (sig p k)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => s (sig p j)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j
      have := h (sig p j)
      rwa [sig_sig] at this
    · intro h k
      have := h (sig p k)
      rwa [sig_sig] at this
  rw [hpre, MeasureTheory.Measure.pi_pi]
  have hν' : ∀ j, ν (sig p j) = ν j := by
    intro j
    rcases j with y | y <;> by_cases h : p y <;> simp [sig, h, hν]
  let e : Equiv.Perm (ι ⊕ ι) := Function.Involutive.toPerm (sig p) (sig_sig p)
  calc ∏ j, ν j (s (sig p j)) = ∏ j, ν (sig p j) (s (sig p j)) := by simp_rw [hν']
    _ = ∏ k, ν k (s k) := Equiv.prod_comp e (fun k => ν k (s k))


open MeasureTheory in
theorem memLp_comp {ι : Type*} [Fintype ι] (ν : ι ⊕ ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] (hν : ∀ y, ν (Sum.inl y) = ν (Sum.inr y))
    (p : ι → Prop) [DecidablePred p] (g : (ι ⊕ ι → ℝ) → ℝ) (hg : Measurable g)
    (hL : MemLp g 2 (Measure.pi ν)) :
    MemLp (fun z => g (fun k => z (sig p k))) 2 (Measure.pi ν) := by
  have hm := mp ν hν p
  have h2 : MemLp g 2 (Measure.map (fun z : ι ⊕ ι → ℝ => fun k => z (sig p k)) (Measure.pi ν)) := by
    rw [hm.map_eq]; exact hL
  exact (memLp_map_measure_iff (by rw [hm.map_eq]; exact hg.aestronglyMeasurable)
    hm.measurable.aemeasurable).mp h2

open MeasureTheory in
theorem int_comp {ι : Type*} [Fintype ι] (ν : ι ⊕ ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] (hν : ∀ y, ν (Sum.inl y) = ν (Sum.inr y))
    (p : ι → Prop) [DecidablePred p] (g : (ι ⊕ ι → ℝ) → ℝ) (hg : Measurable g) :
    ∫ z, g (fun k => z (sig p k)) ∂(Measure.pi ν) = ∫ z, g z ∂(Measure.pi ν) := by
  have hm := mp ν hν p
  rw [← integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hg.aestronglyMeasurable),
    hm.map_eq]

open MeasureTheory in
theorem indep {ι : Type*} [Fintype ι] (ν : ι ⊕ ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] (hν : ∀ y, ν (Sum.inl y) = ν (Sum.inr y))
    (f : (ι → ℝ) → ℝ) :
    ∫ z, f (fun y => z (Sum.inl y)) * f (fun y => z (Sum.inr y)) ∂(Measure.pi ν) =
      (∫ z, f (fun y => z (Sum.inl y)) ∂(Measure.pi ν)) ^ 2 := by
  have hm := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ ι => ℝ) ν
  have hemb := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm.measurableEmbedding
  have hlr : (Measure.pi fun i => ν (Sum.inr i)) = Measure.pi fun i => ν (Sum.inl i) := by
    simp_rw [hν]
  rw [← hm.integral_comp hemb, ← hm.integral_comp hemb]
  have e1 : ∀ w : (ι → ℝ) × (ι → ℝ),
      (fun y => ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm w) (Sum.inl y))
        = w.1 := fun w => rfl
  have e2 : ∀ w : (ι → ℝ) × (ι → ℝ),
      (fun y => ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm w) (Sum.inr y))
        = w.2 := fun w => rfl
  simp only [e1, e2]
  rw [integral_prod_mul (fun u => f u) (fun v => f v)]
  have h3 := integral_prod_mul (μ := Measure.pi fun i => ν (Sum.inl i))
    (ν := Measure.pi fun i => ν (Sum.inr i)) (fun u => f u) (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul] at h3
  rw [h3, hlr]
  simp only [probReal_univ, mul_one]
  ring


def Phi {ι : Type*} (p : ι → Prop) [DecidablePred p] (z : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  fun j => z (sig p j)

def Gf {ι : Type*} (f : (ι → ℝ) → ℝ) (z : ι ⊕ ι → ℝ) : ℝ := f (fun y => z (Sum.inl y))

theorem Gf_meas {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (Gf f) :=
  hf.comp (measurable_pi_lambda _ (fun y => measurable_pi_apply _))

theorem Phi_meas {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    Measurable (Phi p) :=
  measurable_pi_lambda _ (fun k => measurable_pi_apply _)

theorem GPhi_meas {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (hf : Measurable f)
    (p : ι → Prop) [DecidablePred p] : Measurable (fun z => Gf f (Phi p z)) :=
  (Gf_meas f hf).comp (Phi_meas p)

open MeasureTheory in
theorem term {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι ⊕ ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] (hν : ∀ y, ν (Sum.inl y) = ν (Sum.inr y))
    (f : (ι → ℝ) → ℝ) (hf : Measurable f)
    (hL : MemLp (Gf f) 2 (Measure.pi ν)) (e : ι ≃ Fin (Fintype.card ι))
    (k : Fin (Fintype.card ι)) :
    ∫ z, Gf f z * (Gf f (Phi (fun y => ((e y : ℕ) < k)) z) -
        Gf f (Phi (fun y => ((e y : ℕ) < k + 1)) z)) ∂(Measure.pi ν) ≤
      (1 / 2) * ∫ z, (Gf f z - Gf f (Phi (fun y => (e y : ℕ) = k) z)) ^ 2 ∂(Measure.pi ν) := by
  set μ := Measure.pi ν with hμ
  set q : ι → Prop := fun y => (e y : ℕ) = k with hq
  set P0 : ι → Prop := fun y => ((e y : ℕ) < k) with hP0
  set P1 : ι → Prop := fun y => ((e y : ℕ) < k + 1) with hP1
  set A := Gf f with hA
  set A' := fun z => Gf f (Phi q z) with hA'
  set Y0 := fun z => Gf f (Phi P0 z) with hY0
  set Y1 := fun z => Gf f (Phi P1 z) with hY1
  have i1 : ∀ z, Y0 (Phi q z) = Y1 z := by
    intro z
    simp only [hY0, hY1, Gf, Phi]
    congr 1; funext y
    simp only [hP0, hP1, hq]
    rcases lt_trichotomy (e y : ℕ) (k : ℕ) with h | h | h
    · have h1 : (e y : ℕ) < k + 1 := by omega
      have h2 : (e y : ℕ) ≠ k := by omega
      simp [sig, h, h1, h2]
    · have h1 : (e y : ℕ) < k + 1 := by omega
      have h2 : ¬ (e y : ℕ) < k := by omega
      simp [sig, h, h1, h2]
    · have h1 : ¬ (e y : ℕ) < k + 1 := by omega
      have h2 : ¬ (e y : ℕ) < k := by omega
      have h3 : (e y : ℕ) ≠ k := by omega
      simp [sig, h1, h2, h3]
  have i2 : ∀ z, Y1 (Phi q z) = Y0 z := by
    intro z
    simp only [hY0, hY1, Gf, Phi]
    congr 1; funext y
    simp only [hP0, hP1, hq]
    rcases lt_trichotomy (e y : ℕ) (k : ℕ) with h | h | h
    · have h1 : (e y : ℕ) < k + 1 := by omega
      have h2 : (e y : ℕ) ≠ k := by omega
      simp [sig, h, h1, h2]
    · have h1 : (e y : ℕ) < k + 1 := by omega
      have h2 : ¬ (e y : ℕ) < k := by omega
      simp [sig, h, h1, h2]
    · have h1 : ¬ (e y : ℕ) < k + 1 := by omega
      have h2 : ¬ (e y : ℕ) < k := by omega
      have h3 : (e y : ℕ) ≠ k := by omega
      simp [sig, h1, h2, h3]
  have i3 : ∀ z, A (Phi q z) = A' z := fun z => rfl
  have i4 : ∀ z, A' (Phi q z) = A z := by
    intro z
    simp only [hA', hA, Gf, Phi]
    congr 1; funext y
    simp only [sig_sig]
  have i5 : ∀ z, Y0 (Phi P0 z) = A z := by
    intro z
    simp only [hY0, hA, Gf, Phi]
    congr 1; funext y
    simp only [sig_sig]
  have i6 : ∀ z, Y1 (Phi P0 z) = A' z := by
    intro z
    simp only [hY1, hA', Gf, Phi]
    congr 1; funext y
    simp only [hP0, hP1, hq]
    rcases lt_trichotomy (e y : ℕ) (k : ℕ) with h | h | h
    · have h1 : (e y : ℕ) < k + 1 := by omega
      have h2 : (e y : ℕ) ≠ k := by omega
      simp [sig, h, h1, h2]
    · have h1 : (e y : ℕ) < k + 1 := by omega
      have h2 : ¬ (e y : ℕ) < k := by omega
      simp [sig, h, h1, h2]
    · have h1 : ¬ (e y : ℕ) < k + 1 := by omega
      have h2 : ¬ (e y : ℕ) < k := by omega
      have h3 : (e y : ℕ) ≠ k := by omega
      simp [sig, h1, h2, h3]
  have mA : MemLp A 2 μ := hL
  have mA' : MemLp A' 2 μ := memLp_comp ν hν q (Gf f) (Gf_meas f hf) hL
  have mY0 : MemLp Y0 2 μ := memLp_comp ν hν P0 (Gf f) (Gf_meas f hf) hL
  have mY1 : MemLp Y1 2 μ := memLp_comp ν hν P1 (Gf f) (Gf_meas f hf) hL
  have meA := Gf_meas f hf
  have meA' := GPhi_meas f hf q
  have meY0 := GPhi_meas f hf P0
  have meY1 := GPhi_meas f hf P1
  set U := fun z => Y0 z - Y1 z with hU
  have mU : MemLp U 2 μ := mY0.sub mY1
  have mD : MemLp (fun z => A z - A' z) 2 μ := mA.sub mA'
  -- symmetry under the swap at x
  have s1 : ∫ z, A z * U z ∂μ = - ∫ z, A' z * U z ∂μ := by
    have := int_comp ν hν q (fun z => A z * U z) (meA.mul (meY0.sub meY1))
    rw [← this, ← integral_neg]
    congr 1; funext z
    simp only [hU]
    change A (Phi q z) * (Y0 (Phi q z) - Y1 (Phi q z)) = _
    rw [i1, i2, i3]; ring
  have s2 : ∫ z, U z ^ 2 ∂μ = ∫ z, (A z - A' z) ^ 2 ∂μ := by
    have := int_comp ν hν P0 (fun z => U z ^ 2) ((meY0.sub meY1).pow_const 2)
    rw [← this]
    congr 1; funext z
    simp only [hU]
    change (Y0 (Phi P0 z) - Y1 (Phi P0 z)) ^ 2 = _
    rw [i5, i6]
  have iAU : Integrable (fun z => A z * U z) μ := mA.integrable_mul mU
  have iA'U : Integrable (fun z => A' z * U z) μ := mA'.integrable_mul mU
  have iDU : Integrable (fun z => (A z - A' z) * U z) μ := mD.integrable_mul mU
  have hsum : ∫ z, (A z - A' z) * U z ∂μ = 2 * ∫ z, A z * U z ∂μ := by
    have : (fun z => (A z - A' z) * U z) = fun z => A z * U z - A' z * U z := by
      funext z; ring
    rw [this, integral_sub iAU iA'U, s1]; ring
  have hle : ∫ z, (A z - A' z) * U z ∂μ ≤
      ∫ z, ((A z - A' z) ^ 2 + U z ^ 2) / 2 ∂μ := by
    apply integral_mono iDU ((mD.integrable_sq.add mU.integrable_sq).div_const 2)
    intro z
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (A z - A' z - U z)]
  have hval : ∫ z, ((A z - A' z) ^ 2 + U z ^ 2) / 2 ∂μ = ∫ z, (A z - A' z) ^ 2 ∂μ := by
    rw [integral_div, integral_add mD.integrable_sq mU.integrable_sq, s2]; ring
  change ∫ z, A z * U z ∂μ ≤ (1 / 2) * ∫ z, (A z - A' z) ^ 2 ∂μ
  linarith


theorem phi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (e : ι ≃ Fin (Fintype.card ι)) (x : ι) (z : ι ⊕ ι → ℝ) :
    Gf f (Phi (fun y => (e y : ℕ) = (e x : ℕ)) z) = Gf f (Phi (fun y => y = x) z) := by
  have h : ∀ y, ((e y : ℕ) = (e x : ℕ)) ↔ y = x := by
    intro y
    rw [Fin.val_inj, e.injective.eq_iff]
  simp only [Gf, Phi]
  congr 1; funext y
  by_cases hy : y = x
  · have := (h y).mpr hy
    simp [sig, hy, this]
  · have : ¬ ((e y : ℕ) = (e x : ℕ)) := fun hh => hy ((h y).mp hh)
    simp [sig, hy, this]

open MeasureTheory in
theorem core {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι ⊕ ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (ν k)] (hν : ∀ y, ν (Sum.inl y) = ν (Sum.inr y))
    (f : (ι → ℝ) → ℝ) (hf : Measurable f)
    (hL : MemLp (Gf f) 2 (Measure.pi ν)) :
    ∫ z, Gf f z ^ 2 ∂(Measure.pi ν) - (∫ z, Gf f z ∂(Measure.pi ν)) ^ 2 ≤
      (1 / 2) * ∑ x, ∫ z, (Gf f z - Gf f (Phi (fun y => y = x) z)) ^ 2 ∂(Measure.pi ν) := by
  set μ := Measure.pi ν with hμ
  set n := Fintype.card ι with hn
  let e : ι ≃ Fin n := Fintype.equivFin ι
  set Y : ℕ → (ι ⊕ ι → ℝ) → ℝ := fun k z => Gf f (Phi (fun y => (e y : ℕ) < k) z) with hY
  have mY : ∀ k, MemLp (Y k) 2 μ := fun k =>
    memLp_comp ν hν (fun y => (e y : ℕ) < k) (Gf f) (Gf_meas f hf) hL
  have hY0 : ∀ z, Y 0 z = Gf f z := by
    intro z
    simp only [hY, Gf, Phi]
    congr 1
  have hYn : ∀ z, Y n z = f (fun y => z (Sum.inr y)) := by
    intro z
    simp only [hY, Gf, Phi]
    congr 1; funext y
    simp [sig, (e y).isLt]
  have tele : ∀ z, Gf f z - Y n z = ∑ k ∈ Finset.range n, (Y k z - Y (k + 1) z) := by
    intro z
    rw [Finset.sum_range_sub' (fun k => Y k z) n, hY0]
  have step1 : ∫ z, Gf f z ^ 2 ∂μ - (∫ z, Gf f z ∂μ) ^ 2 =
      ∫ z, Gf f z * (Gf f z - Y n z) ∂μ := by
    have h1 : (fun z => Gf f z * (Gf f z - Y n z)) =
        fun z => Gf f z ^ 2 - Gf f z * Y n z := by
      funext z; ring
    rw [h1, integral_sub hL.integrable_sq
      (by exact hL.integrable_mul (mY n) : Integrable (fun z => Gf f z * Y n z) μ)]
    congr 1
    rw [show (∫ z, Gf f z ∂μ) = ∫ z, f (fun y => z (Sum.inl y)) ∂(Measure.pi ν) from rfl,
      ← indep ν hν f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hYn]; rfl
  have step2 : ∫ z, Gf f z * (Gf f z - Y n z) ∂μ =
      ∑ k ∈ Finset.range n, ∫ z, Gf f z * (Y k z - Y (k + 1) z) ∂μ := by
    have h1 : (fun z => Gf f z * (Gf f z - Y n z)) =
        fun z => ∑ k ∈ Finset.range n, Gf f z * (Y k z - Y (k + 1) z) := by
      funext z; rw [tele, Finset.mul_sum]
    rw [h1, integral_finsetSum]
    intro k _
    exact hL.integrable_mul ((mY k).sub (mY (k + 1)))
  have step3 : ∑ k ∈ Finset.range n, ∫ z, Gf f z * (Y k z - Y (k + 1) z) ∂μ =
      ∑ k : Fin n, ∫ z, Gf f z * (Y k z - Y (k + 1) z) ∂μ :=
    (Fin.sum_univ_eq_sum_range (fun k => ∫ z, Gf f z * (Y k z - Y (k + 1) z) ∂μ) n).symm
  have step4 : ∑ k : Fin n, ∫ z, Gf f z * (Y k z - Y (k + 1) z) ∂μ ≤
      ∑ k : Fin n, (1 / 2) *
        ∫ z, (Gf f z - Gf f (Phi (fun y => (e y : ℕ) = k) z)) ^ 2 ∂μ :=
    Finset.sum_le_sum (fun k _ => term ν hν f hf hL e k)
  have step5 : ∑ k : Fin n, (1 / 2) *
        ∫ z, (Gf f z - Gf f (Phi (fun y => (e y : ℕ) = k) z)) ^ 2 ∂μ =
      (1 / 2) * ∑ x, ∫ z, (Gf f z - Gf f (Phi (fun y => y = x) z)) ^ 2 ∂μ := by
    rw [Finset.mul_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 2; funext z
    rw [phi_eq f e x z]
  rw [step1, step2, step3, ← step5]
  exact step4


theorem upd_eq {ι : Type*} [DecidableEq ι] (z : ι ⊕ ι → ℝ) (x : ι) :
    Function.update (fun y => z (Sum.inl y)) x (z (Sum.inr x)) =
      fun y => Phi (fun y => y = x) z (Sum.inl y) := by
  funext y
  by_cases h : y = x
  · subst h; simp [Phi, sig]
  · simp [Phi, sig, h, Function.update]

open MeasureTheory ProbabilityTheory in
theorem aux : ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (η η' : Ω → ι → ℝ) (f : (ι → ℝ) → ℝ),
    Measurable η → Measurable η' → Measurable f →
    iIndepFun (fun k : ι ⊕ ι => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k) P →
    (∀ x, IdentDistrib (fun ω => η ω x) (fun ω => η' ω x) P P) →
    MemLp (fun ω => f (η ω)) 2 P →
    variance (fun ω => f (η ω)) P ≤
      (1 / 2) * ∑ x, ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P := by
  intro Ω ι _ _ _ P _ η η' f hη hη' hf hind hid hL
  set F : ι ⊕ ι → Ω → ℝ := fun k => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k with hF
  have hFm : ∀ k, Measurable (F k) := by
    intro k
    rcases k with x | x
    · exact (measurable_pi_apply x).comp hη
    · exact (measurable_pi_apply x).comp hη'
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hFm k).aemeasurable)).mp hind
  set ν : ι ⊕ ι → Measure ℝ := fun k => P.map (F k) with hν
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k =>
    Measure.isProbabilityMeasure_map (hFm k).aemeasurable
  have hνeq : ∀ y, ν (Sum.inl y) = ν (Sum.inr y) := fun y => (hid y).map_eq
  set Z : Ω → ι ⊕ ι → ℝ := fun ω k => F k ω with hZ
  have hZm : Measurable Z := measurable_pi_lambda _ hFm
  have tr : ∀ g : (ι ⊕ ι → ℝ) → ℝ, Measurable g →
      ∫ ω, g (Z ω) ∂P = ∫ z, g z ∂(Measure.pi ν) := by
    intro g hg
    rw [← hmap, integral_map hZm.aemeasurable hg.aestronglyMeasurable]
  have hL' : MemLp (Gf f) 2 (Measure.pi ν) := by
    rw [← hmap]
    exact (memLp_map_measure_iff (Gf_meas f hf).aestronglyMeasurable hZm.aemeasurable).mpr hL
  have hc := core ν hνeq f hf hL'
  rw [variance_eq_sub hL]
  have e1 : P[(fun ω => f (η ω)) ^ 2] = ∫ z, Gf f z ^ 2 ∂(Measure.pi ν) :=
    tr (fun z => Gf f z ^ 2) ((Gf_meas f hf).pow_const 2)
  have e2 : P[fun ω => f (η ω)] = ∫ z, Gf f z ∂(Measure.pi ν) :=
    tr (Gf f) (Gf_meas f hf)
  have e3 : ∀ x, ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P =
      ∫ z, (Gf f z - Gf f (Phi (fun y => y = x) z)) ^ 2 ∂(Measure.pi ν) := by
    intro x
    have h := tr (fun z => (Gf f z - Gf f (Phi (fun y => y = x) z)) ^ 2)
      (((Gf_meas f hf).sub (GPhi_meas f hf (fun y => y = x))).pow_const 2)
    beta_reduce at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    congr 3
    exact upd_eq (Z ω) x
  rw [e1, e2]
  simp_rw [e3]
  exact hc

end OMA.W271

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := OMA.W271.aux
