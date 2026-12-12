import OMAStatements.S_mo_107468
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_107468

namespace OMA.X107468

lemma J_re {n : ℕ} (v : Fin n → ℂ) (j : Fin n) : (stdJ v j).re = -(v j).im := by
  simp [stdJ]

lemma J_im {n : ℕ} (v : Fin n → ℂ) (j : Fin n) : (stdJ v j).im = (v j).re := by
  simp [stdJ]

lemma JJ {n : ℕ} (v : Fin n → ℂ) : stdJ (stdJ v) = -v := by
  funext j
  apply Complex.ext <;> simp [J_re, J_im]

lemma metric_comm {n : ℕ} (x y : Fin n → ℂ) : stdMetric x y = stdMetric y x := by
  unfold stdMetric
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma normSq_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ stdNormSq x := by
  unfold stdNormSq stdMetric
  exact Finset.sum_nonneg (fun j _ => by nlinarith [sq_nonneg (x j).re, sq_nonneg (x j).im])

lemma normSq_eq_zero {n : ℕ} (x : Fin n → ℂ) (h : stdNormSq x = 0) : x = 0 := by
  unfold stdNormSq stdMetric at h
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => by nlinarith [sq_nonneg (x j).re, sq_nonneg (x j).im])] at h
  funext j
  have := h j (Finset.mem_univ _)
  have h1 : (x j).re = 0 := by nlinarith [sq_nonneg (x j).re, sq_nonneg (x j).im]
  have h2 : (x j).im = 0 := by nlinarith [sq_nonneg (x j).re, sq_nonneg (x j).im]
  apply Complex.ext <;> simp [h1, h2]

lemma normSq_J {n : ℕ} (x : Fin n → ℂ) : stdNormSq (stdJ x) = stdNormSq x := by
  unfold stdNormSq stdMetric
  exact Finset.sum_congr rfl (fun j _ => by rw [J_re, J_im]; ring)

lemma metric_J_self {n : ℕ} (x : Fin n → ℂ) : stdMetric x (stdJ x) = 0 := by
  unfold stdMetric
  exact Finset.sum_eq_zero (fun j _ => by rw [J_re, J_im]; ring)

lemma symp_eq {n : ℕ} (x y : Fin n → ℂ) : stdSymp x y = -stdMetric x (stdJ y) := by
  unfold stdSymp stdMetric
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => by rw [J_re, J_im]; ring)

lemma bessel {n : ℕ} (x y : Fin n → ℂ) :
    stdMetric x y ^ 2 + stdMetric x (stdJ y) ^ 2 ≤ stdNormSq x * stdNormSq y := by
  set s := stdMetric x y with hs
  set t := stdMetric x (stdJ y) with ht
  set M := stdNormSq y with hM
  set N := stdNormSq x with hN
  have key : 0 ≤ ∑ j, ((M * (x j).re - s * (y j).re + t * (y j).im) ^ 2 +
      (M * (x j).im - s * (y j).im - t * (y j).re) ^ 2) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hs' : s = ∑ j, ((x j).re * (y j).re + (x j).im * (y j).im) := rfl
  have ht' : t = ∑ j, ((x j).re * (-(y j).im) + (x j).im * (y j).re) := by
    rw [ht]; unfold stdMetric; exact Finset.sum_congr rfl (fun j _ => by rw [J_re, J_im])
  have hM' : M = ∑ j, ((y j).re * (y j).re + (y j).im * (y j).im) := rfl
  have hN' : N = ∑ j, ((x j).re * (x j).re + (x j).im * (x j).im) := rfl
  clear_value s t M N
  have expand : ∑ j, ((M * (x j).re - s * (y j).re + t * (y j).im) ^ 2 +
      (M * (x j).im - s * (y j).im - t * (y j).re) ^ 2) =
      M ^ 2 * N - 2 * M * s * s - 2 * M * t * t + (s ^ 2 + t ^ 2) * M := by
    have e : ∑ j, ((M * (x j).re - s * (y j).re + t * (y j).im) ^ 2 +
      (M * (x j).im - s * (y j).im - t * (y j).re) ^ 2) =
      M ^ 2 * (∑ j, ((x j).re * (x j).re + (x j).im * (x j).im))
      - 2 * M * s * (∑ j, ((x j).re * (y j).re + (x j).im * (y j).im))
      - 2 * M * t * (∑ j, ((x j).re * (-(y j).im) + (x j).im * (y j).re))
      + (s ^ 2 + t ^ 2) * (∑ j, ((y j).re * (y j).re + (y j).im * (y j).im)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, ← hs', ← ht', ← hM', ← hN']
  rw [expand] at key
  rcases (normSq_nonneg y).lt_or_eq with hpos | hzero
  · rw [← hM] at hpos
    have h3 : 0 ≤ M * (M * N - s ^ 2 - t ^ 2) := by nlinarith
    have h4 : 0 ≤ M * N - s ^ 2 - t ^ 2 := nonneg_of_mul_nonneg_right (by linarith) hpos
    nlinarith
  · have hy : y = 0 := normSq_eq_zero y hzero.symm
    have h1 : s = 0 := by rw [hs', hy]; simp
    have h2 : t = 0 := by rw [ht', hy]; simp
    rw [h1, h2, hM, ← hzero]; simp

lemma metric_eq_symp {n : ℕ} (x y : Fin n → ℂ) : stdMetric x y = stdSymp x (stdJ y) := by
  unfold stdMetric stdSymp
  exact Finset.sum_congr rfl (fun j _ => by rw [J_re, J_im]; ring)

lemma energy_eq {n : ℕ} (x y : Fin n → ℂ) :
    energyDensity x y = stdSymp x y + stdNormSq (x + stdJ y) / 2 := by
  have h : stdNormSq (x + stdJ y) = stdNormSq x + stdNormSq y - 2 * stdSymp x y := by
    unfold stdNormSq stdMetric stdSymp
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im, J_re, J_im]; ring)
  unfold energyDensity; rw [h]; ring

lemma sq_le_area {n : ℕ} (x y : Fin n → ℂ) :
    stdSymp x y ^ 2 ≤ stdNormSq x * stdNormSq y - stdMetric x y ^ 2 := by
  have := bessel x y
  rw [symp_eq]; nlinarith

lemma symp_le_area {n : ℕ} (x y : Fin n → ℂ) : stdSymp x y ≤ areaDensity x y := by
  unfold areaDensity
  calc stdSymp x y ≤ |stdSymp x y| := le_abs_self _
    _ = Real.sqrt (stdSymp x y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (sq_le_area x y)

lemma area_le_energy {n : ℕ} (x y : Fin n → ℂ) : areaDensity x y ≤ energyDensity x y := by
  unfold areaDensity energyDensity
  have h1 := normSq_nonneg x
  have h2 := normSq_nonneg y
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (stdNormSq x - stdNormSq y), sq_nonneg (stdMetric x y)]

lemma eq_iff {n : ℕ} (x y : Fin n → ℂ) :
    (stdSymp x y = areaDensity x y ∧ areaDensity x y = energyDensity x y) ↔
      x + stdJ y = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have := energy_eq x y
    apply normSq_eq_zero
    linarith
  · intro h
    have he := energy_eq x y
    rw [h] at he
    have h0 : stdNormSq (0 : Fin n → ℂ) = 0 := by simp [stdNormSq, stdMetric]
    rw [h0] at he
    have a1 := symp_le_area x y
    have a2 := area_le_energy x y
    constructor <;> linarith

lemma part1 : ∀ (n : ℕ) (v₁ v₂ : Fin n → ℂ),
      stdMetric v₁ v₂ = stdSymp v₁ (stdJ v₂) ∧
      stdJ (stdJ v₁) = -v₁ ∧
      energyDensity v₁ v₂ = stdSymp v₁ v₂ + stdNormSq (v₁ + stdJ v₂) / 2 ∧
      stdSymp v₁ v₂ ≤ areaDensity v₁ v₂ ∧
      areaDensity v₁ v₂ ≤ energyDensity v₁ v₂ ∧
      ((stdSymp v₁ v₂ = areaDensity v₁ v₂ ∧ areaDensity v₁ v₂ = energyDensity v₁ v₂) ↔
        v₁ + stdJ v₂ = 0) := fun n v₁ v₂ =>
  ⟨metric_eq_symp _ _, JJ _, energy_eq _ _, symp_le_area _ _, area_le_energy _ _, eq_iff _ _⟩

lemma holo_area {n : ℕ} (x y : Fin n → ℂ) (h : x + stdJ y = 0) :
    areaDensity x y = stdSymp x y := ((eq_iff x y).2 h).1.symm

lemma part2 : ∀ (n : ℕ) (ι : Type*) (s : Finset ι) (w : ι → ℝ) (pts : ι → ℝ × ℝ)
      (u v : ℝ × ℝ → Fin n → ℂ),
      IsJHolomorphic u Set.univ →
      (∀ i ∈ s, 0 ≤ w i) →
      (∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) =
        ∑ i ∈ s, w i * stdSymp (partialS v (pts i)) (partialT v (pts i))) →
      (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
        ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i))) ∧
      (∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) ≤
        ∑ i ∈ s, w i * areaDensity (partialS v (pts i)) (partialT v (pts i))) := by
  intro n ι s w pts u v hu hw heq
  have e1 : ∑ i ∈ s, w i * areaDensity (partialS u (pts i)) (partialT u (pts i)) =
      ∑ i ∈ s, w i * stdSymp (partialS u (pts i)) (partialT u (pts i)) :=
    Finset.sum_congr rfl (fun i _ => by rw [holo_area _ _ (hu _ (Set.mem_univ _))])
  refine ⟨e1, ?_⟩
  rw [e1, heq]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (symp_le_area _ _) (hw i hi))

lemma holo_T {n : ℕ} (s t : Fin n → ℂ) (h : s + stdJ t = 0) : t = stdJ s := by
  funext j
  have hj := congrFun h j
  simp only [stdJ, Pi.add_apply, Pi.zero_apply] at hj ⊢
  linear_combination (-Complex.I) * hj + (t j) * Complex.I_sq

lemma area_J {n : ℕ} (x : Fin n → ℂ) : areaDensity x (stdJ x) = stdNormSq x := by
  unfold areaDensity
  rw [normSq_J, metric_J_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact Real.sqrt_mul_self (normSq_nonneg x)

lemma J_eq_smul {n : ℕ} (x : Fin n → ℂ) : stdJ x = Complex.I • x := by
  funext j; simp [stdJ]

lemma cdAt {n : ℕ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → Fin n → ℂ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) : ContDiffAt ℝ 2 u p :=
  hu.contDiffAt (hΩ.mem_nhds hp)

lemma diffAt_partial {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (v : ℝ × ℝ) :
    HasFDerivAt (fun q => fderiv ℝ u q v) ((fderiv ℝ (fderiv ℝ u) p).flip v) p := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p := hf.differentiableAt (by norm_num)
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  simpa using this

lemma fderiv_partial {n : ℕ} {u : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ u q v) p w = fderiv ℝ (fderiv ℝ u) p w v := by
  rw [(diffAt_partial hu v).fderiv]; rfl

lemma fderiv_J {n : ℕ} {f : ℝ × ℝ → Fin n → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (w : ℝ × ℝ) : fderiv ℝ (fun q => stdJ (f q)) p w = stdJ (fderiv ℝ f p w) := by
  have e : (fun q => stdJ (f q)) = fun q => Complex.I • f q := by
    funext q; exact J_eq_smul _
  rw [e, fderiv_fun_const_smul hf, FunLike.coe_smul, Pi.smul_apply, J_eq_smul]

lemma T_eventually {n : ℕ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → Fin n → ℂ} (hΩ : IsOpen Ω)
    (hh : IsJHolomorphic u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialT u =ᶠ[nhds p] fun q => stdJ (partialS u q) := by
  filter_upwards [hΩ.mem_nhds hp] with q hq
  exact holo_T _ _ (hh q hq)

lemma lap_zero {n : ℕ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → Fin n → ℂ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hh : IsJHolomorphic u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    laplacian u p = 0 := by
  have hc := cdAt hΩ hu hp
  have hsymm := hc.isSymmSndFDerivAt (by simp)
  have hdS : DifferentiableAt ℝ (partialS u) p := (diffAt_partial hc (1, 0)).differentiableAt
  have hT := (T_eventually hΩ hh hp).fderiv_eq (𝕜 := ℝ)
  unfold laplacian
  have e1 : partialT (partialT u) p = stdJ (stdJ (partialS (partialS u) p)) := by
    show fderiv ℝ (partialT u) p ((0 : ℝ), (1 : ℝ)) = _
    rw [hT, fderiv_J hdS]
    congr 1
    show fderiv ℝ (fun q => fderiv ℝ u q ((1 : ℝ), (0 : ℝ))) p ((0 : ℝ), (1 : ℝ)) =
      stdJ (fderiv ℝ (fun q => fderiv ℝ u q ((1 : ℝ), (0 : ℝ))) p ((1 : ℝ), (0 : ℝ)))
    rw [fderiv_partial hc, hsymm, ← fderiv_partial hc ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))]
    change fderiv ℝ (partialT u) p ((1 : ℝ), (0 : ℝ)) = _
    rw [hT, fderiv_J hdS]
    rfl
  rw [e1, JJ, add_neg_cancel]

lemma part3 : ∀ (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ),
      IsOpen Ω →
      ContDiffOn ℝ 2 u Ω →
      IsJHolomorphic u Ω →
      ∀ p ∈ Ω,
        laplacian u p = 0 ∧
        stdNormSq (partialS u p) = stdNormSq (partialT u p) ∧
        stdMetric (partialS u p) (partialT u p) = 0 ∧
        (fderiv ℝ u p ≠ 0 →
          Function.Injective (fderiv ℝ u p) ∧ 0 < stdNormSq (partialS u p)) := by
  intro n Ω u hΩ hu hh p hp
  have hT : partialT u p = stdJ (partialS u p) := holo_T _ _ (hh p hp)
  refine ⟨lap_zero hΩ hu hh hp, by rw [hT, normSq_J], by rw [hT, metric_J_self], ?_⟩
  intro hne
  have hL : ∀ x y : ℝ, fderiv ℝ u p (x, y) = (x : ℂ) • partialS u p + (y : ℂ) • stdJ (partialS u p) := by
    intro x y
    have : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, ← hT]
    unfold partialS partialT
    funext j
    simp [Complex.real_smul]
  have hS : partialS u p ≠ 0 := by
    intro h0
    apply hne
    refine ContinuousLinearMap.ext (fun q => ?_)
    obtain ⟨x, y⟩ := q
    rw [hL, h0]
    funext j; simp [stdJ]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    rw [hL] at hxy
    obtain ⟨j, hj⟩ : ∃ j, partialS u p j ≠ 0 := by
      by_contra hc; push Not at hc; exact hS (funext hc)
    have h1 := congrFun hxy j
    simp only [stdJ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    have h2 : ((x : ℂ) + (y : ℂ) * Complex.I) * partialS u p j = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have hx := congrArg Complex.re h3
      have hy := congrArg Complex.im h3
      simp at hx hy
      simp [hx, hy]
    · exact absurd h3 hj
  · rcases (normSq_nonneg (partialS u p)).lt_or_eq with h | h
    · exact h
    · exact absurd (normSq_eq_zero _ h.symm) hS

lemma metric_add_left {n : ℕ} (x y z : Fin n → ℂ) :
    stdMetric (x + y) z = stdMetric x z + stdMetric y z := by
  unfold stdMetric
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.add_apply, Complex.add_re, Complex.add_im]; ring)

lemma metric_smul_left {n : ℕ} (c : ℝ) (x z : Fin n → ℂ) :
    stdMetric (c • x) z = c * stdMetric x z := by
  unfold stdMetric
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring)

lemma metric_add_right {n : ℕ} (x y z : Fin n → ℂ) :
    stdMetric z (x + y) = stdMetric z x + stdMetric z y := by
  rw [metric_comm, metric_add_left, metric_comm x, metric_comm y]

lemma metric_smul_right {n : ℕ} (c : ℝ) (x z : Fin n → ℂ) :
    stdMetric z (c • x) = c * stdMetric z x := by
  rw [metric_comm, metric_smul_left, metric_comm]

noncomputable def Bl (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ stdMetric metric_add_left metric_smul_left
    (fun m a b => metric_add_right a b m) (fun c m a => metric_smul_right c a m)

noncomputable def Bc (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fin n → ℂ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ Bl n)

lemma Bc_apply {n : ℕ} (x y : Fin n → ℂ) : Bc n x y = stdMetric x y := by
  simp [Bc, Bl]

lemma key_deriv {n : ℕ} (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ) (f h : ℝ × ℝ → Fin n → ℂ)
    (p : ℝ × ℝ) (f' h' : ℝ × ℝ →L[ℝ] Fin n → ℂ) (hf : HasFDerivAt f f' p)
    (hh : HasFDerivAt h h' p) (w : ℝ × ℝ) :
    fderiv ℝ (fun q => χ (stdNormSq (h q)) * stdMetric (f q) (h q)) p w =
      deriv χ (stdNormSq (h p)) * (2 * stdMetric (h' w) (h p)) * stdMetric (f p) (h p) +
      χ (stdNormSq (h p)) * (stdMetric (f p) (h' w) + stdMetric (f' w) (h p)) := by
  have hN := (Bc n).hasFDerivAt_of_bilinear hh hh
  have hB := (Bc n).hasFDerivAt_of_bilinear hf hh
  have hχN := (hχ (Bc n (h p) (h p))).hasDerivAt.comp_hasFDerivAt p hN
  have hall := hχN.mul hB
  have hall2 := hall.congr_of_eventuallyEq (f₁ := fun q => χ (stdNormSq (h q)) * stdMetric (f q) (h q))
    (Filter.Eventually.of_forall (fun q => by
      simp only [Pi.mul_apply, Function.comp_apply, Bc_apply]; rfl))
  rw [hall2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply, Function.comp_apply,
    Bc_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_comp']
  rw [metric_comm (h p) (h' w)]
  unfold stdNormSq
  ring

lemma part4 : ∀ (n : ℕ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → Fin n → ℂ) (χ : ℝ → ℝ),
      IsOpen Ω →
      ContDiffOn ℝ 2 u Ω →
      IsJHolomorphic u Ω →
      ContDiff ℝ 1 χ →
      (∀ τ : ℝ, deriv χ τ ≤ 0) →
      let Fs : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialS u q) (u q)
      let Ft : ℝ × ℝ → ℝ := fun q => χ (stdNormSq (u q)) * stdMetric (partialT u q) (u q)
      ∀ p ∈ Ω,
        scalarPartialS Fs p + scalarPartialT Ft p =
          2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
          2 * deriv χ (stdNormSq (u p)) *
            ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2) ∧
        2 * (χ (stdNormSq (u p)) + stdNormSq (u p) * deriv χ (stdNormSq (u p))) *
            areaDensity (partialS u p) (partialT u p) ≤
          scalarPartialS Fs p + scalarPartialT Ft p := by
  intro n Ω u χ hΩ hu hh hχ hχ' Fs Ft p hp
  have hc := cdAt hΩ hu hp
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hud : HasFDerivAt u (fderiv ℝ u p) p := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have eS : scalarPartialS Fs p = deriv χ (stdNormSq (u p)) * (2 * stdMetric (partialS u p) (u p)) *
      stdMetric (partialS u p) (u p) + χ (stdNormSq (u p)) *
      (stdMetric (partialS u p) (partialS u p) + stdMetric (partialS (partialS u) p) (u p)) := by
    have := key_deriv χ hχd (partialS u) u p _ _ (diffAt_partial hc ((1 : ℝ), (0 : ℝ))) hud ((1 : ℝ), (0 : ℝ))
    rw [ContinuousLinearMap.flip_apply, ← fderiv_partial hc] at this
    exact this
  have eT : scalarPartialT Ft p = deriv χ (stdNormSq (u p)) * (2 * stdMetric (partialT u p) (u p)) *
      stdMetric (partialT u p) (u p) + χ (stdNormSq (u p)) *
      (stdMetric (partialT u p) (partialT u p) + stdMetric (partialT (partialT u) p) (u p)) := by
    have := key_deriv χ hχd (partialT u) u p _ _ (diffAt_partial hc ((0 : ℝ), (1 : ℝ))) hud ((0 : ℝ), (1 : ℝ))
    rw [ContinuousLinearMap.flip_apply, ← fderiv_partial hc] at this
    exact this
  have hlap := lap_zero hΩ hu hh hp
  unfold laplacian at hlap
  have h0 : stdMetric (partialS (partialS u) p) (u p) + stdMetric (partialT (partialT u) p) (u p) = 0 := by
    rw [← metric_add_left, hlap]; simp [stdMetric]
  have hT : partialT u p = stdJ (partialS u p) := holo_T _ _ (hh p hp)
  have hA : areaDensity (partialS u p) (partialT u p) = stdNormSq (partialS u p) := by
    rw [hT, area_J]
  have hNT : stdMetric (partialT u p) (partialT u p) = stdNormSq (partialS u p) := by
    rw [hT]; exact normSq_J _
  have hNS : stdMetric (partialS u p) (partialS u p) = stdNormSq (partialS u p) := rfl
  have hid : scalarPartialS Fs p + scalarPartialT Ft p =
          2 * χ (stdNormSq (u p)) * areaDensity (partialS u p) (partialT u p) +
          2 * deriv χ (stdNormSq (u p)) *
            ((stdMetric (partialS u p) (u p)) ^ 2 + (stdMetric (partialT u p) (u p)) ^ 2) := by
    rw [eS, eT, hA, hNT, hNS]
    linear_combination χ (stdNormSq (u p)) * h0
  refine ⟨hid, ?_⟩
  rw [hid, hA]
  have hb := bessel (u p) (partialS u p)
  rw [metric_comm (u p) (partialS u p), metric_comm (u p) (stdJ (partialS u p)), ← hT] at hb
  have hd := hχ' (stdNormSq (u p))
  have := mul_le_mul_of_nonpos_left hb hd
  nlinarith

noncomputable def Lz : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma Lz_apply (p : ℝ × ℝ) : Lz p = (⟨p.1, p.2⟩ : ℂ) := by
  apply Complex.ext <;> simp [Lz]

lemma Lz10 : Lz ((1 : ℝ), (0 : ℝ)) = 1 := by
  rw [Lz_apply]; apply Complex.ext <;> simp

lemma Lz01 : Lz ((0 : ℝ), (1 : ℝ)) = Complex.I := by
  rw [Lz_apply]; apply Complex.ext <;> simp

noncomputable def cuspD (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] Fin 2 → ℂ :=
  ContinuousLinearMap.pi (fun j : Fin 2 =>
    if j = 0 then (2 * Lz p) • Lz else (3 * Lz p ^ 2) • Lz)

lemma cusp_eq : cuspCurve = fun p j => if j = 0 then Lz p ^ 2 else Lz p ^ 3 := by
  funext p j; simp only [cuspCurve, Lz_apply]

lemma cusp_hasFDeriv (p : ℝ × ℝ) : HasFDerivAt cuspCurve (cuspD p) p := by
  rw [cusp_eq]
  unfold cuspD
  rw [hasFDerivAt_pi]
  intro j
  by_cases hj : j = 0
  · simp only [hj, if_true]
    have h1 := (hasDerivAt_pow 2 (Lz p)).comp_hasFDerivAt p Lz.hasFDerivAt
    have e : (((2 : ℕ) : ℂ) * Lz p ^ (2 - 1)) = 2 * Lz p  := by norm_num
    rw [e] at h1
    exact h1
  · simp only [hj, if_false]
    have h1 := (hasDerivAt_pow 3 (Lz p)).comp_hasFDerivAt p Lz.hasFDerivAt
    have e : (((3 : ℕ) : ℂ) * Lz p ^ (3 - 1)) = 3 * Lz p ^ 2 := by norm_num
    rw [e] at h1
    exact h1

lemma cuspS (p : ℝ × ℝ) : partialS cuspCurve p =
    fun j => if j = 0 then 2 * Lz p else 3 * Lz p ^ 2 := by
  unfold partialS
  rw [(cusp_hasFDeriv p).fderiv]
  funext j
  by_cases hj : j = 0 <;> simp [cuspD, hj, Lz10]

lemma cuspT (p : ℝ × ℝ) : partialT cuspCurve p = stdJ (partialS cuspCurve p) := by
  rw [cuspS]
  unfold partialT
  rw [(cusp_hasFDeriv p).fderiv]
  funext j
  by_cases hj : j = 0 <;> simp [cuspD, hj, Lz01, stdJ] <;> ring

lemma part5 : (ContDiff ℝ 2 cuspCurve ∧
      IsJHolomorphic cuspCurve Set.univ ∧
      cuspCurve (0, 0) = 0 ∧
      fderiv ℝ cuspCurve (0, 0) = 0 ∧
      (∀ p : ℝ × ℝ,
        areaDensity (partialS cuspCurve p) (partialT cuspCurve p) =
          4 * (p.1 ^ 2 + p.2 ^ 2) + 9 * (p.1 ^ 2 + p.2 ^ 2) ^ 2 ∧
        stdNormSq (cuspCurve p) = (p.1 ^ 2 + p.2 ^ 2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) ^ 3) ∧
      (∃ A : ℝ → ℝ,
        A 0 = 0 ∧
        (∀ r : ℝ, HasDerivAt A (2 * r * (4 * r ^ 2 + 9 * r ^ 4)) r) ∧
        (∀ R : ℝ, 0 < R →
          A R = 2 * R ^ 4 + 3 * R ^ 6 ∧
          2 * (R ^ 4 + R ^ 6) ≤ A R ∧
          R ^ 4 + R ^ 6 < A R))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cusp_eq]
    rw [contDiff_pi]
    intro j
    by_cases hj : j = 0
    · simp only [hj, if_true]; exact Lz.contDiff.pow 2
    · simp only [hj, if_false]; exact Lz.contDiff.pow 3
  · intro p _
    rw [cuspT, JJ, add_neg_cancel]
  · funext j; by_cases hj : j = 0 <;> simp [cuspCurve, hj, Complex.ext_iff]
  · rw [(cusp_hasFDeriv (0, 0)).fderiv]
    refine ContinuousLinearMap.ext (fun q => ?_)
    funext j
    by_cases hj : j = 0 <;> simp [cuspD, hj, Lz_apply, Complex.ext_iff]
  · intro p
    constructor
    · rw [cuspT, area_J, cuspS]
      simp only [stdNormSq, stdMetric, Fin.sum_univ_two, Fin.isValue, if_true,
        show ((1 : Fin 2) = 0) = False by decide, if_false, Lz_apply]
      simp only [Complex.mul_re, Complex.mul_im, pow_two, Complex.re_ofNat, Complex.im_ofNat]
      ring
    · simp only [stdNormSq, stdMetric, Fin.sum_univ_two, cuspCurve, Fin.isValue, if_true,
        show ((1 : Fin 2) = 0) = False by decide, if_false]
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      ring
  · refine ⟨fun R => 2 * R ^ 4 + 3 * R ^ 6, by norm_num, ?_, ?_⟩
    · intro r
      have h := ((hasDerivAt_pow 4 r).const_mul 2).add ((hasDerivAt_pow 6 r).const_mul 3)
      exact h.congr_deriv (by norm_num; ring)
    · intro R hR
      refine ⟨rfl, ?_, ?_⟩
      · nlinarith [pow_pos hR 6]
      · nlinarith [pow_pos hR 6, pow_pos hR 4]

end OMA.X107468

theorem OMA.solution : type_of% @OMA.S_mo_107468.main :=
  ⟨OMA.X107468.part1, OMA.X107468.part2, OMA.X107468.part3, OMA.X107468.part4,
    OMA.X107468.part5⟩
