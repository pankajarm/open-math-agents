import OMAStatements.S_mo_139806
import Mathlib

namespace OMA.W3016

open MeasureTheory Filter Topology OMA.S_mo_139806

-- Sections and the derivatives pdx, pdy

theorem pdx_eq {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (x y : ℝ) :
    pdx φ (x, y) = deriv (fun t => φ (t, y)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h2 := (hφ (x, y)).hasFDerivAt.comp_hasDerivAt x h1
  exact h2.deriv.symm

theorem pdy_eq {φ : ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) (x y : ℝ) :
    pdy φ (x, y) = deriv (fun t => φ (x, t)) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h2 := (hφ (x, y)).hasFDerivAt.comp_hasDerivAt y h1
  exact h2.deriv.symm

theorem pdx_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (pdx φ) := by
  unfold pdx
  exact (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem pdy_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (pdy φ) := by
  unfold pdy
  exact (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem pdx_cs {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) : HasCompactSupport (pdx φ) := by
  unfold pdx
  exact (hφ.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (by simp)

theorem pdy_cs {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) : HasCompactSupport (pdy φ) := by
  unfold pdy
  exact (hφ.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (by simp)

theorem test_pdx {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) : IsTestFunction (pdx φ) :=
  ⟨pdx_contDiff hφ.1, pdx_cs hφ.2⟩

theorem test_pdy {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) : IsTestFunction (pdy φ) :=
  ⟨pdy_contDiff hφ.1, pdy_cs hφ.2⟩

theorem test_pdx_iter {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) (i : ℕ) :
    IsTestFunction (pdx^[i] φ) := by
  induction i with
  | zero => simpa using hφ
  | succ i ih => rw [Function.iterate_succ_apply']; exact test_pdx ih

theorem test_pdy_iter {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) (j : ℕ) :
    IsTestFunction (pdy^[j] φ) := by
  induction j with
  | zero => simpa using hφ
  | succ j ih => rw [Function.iterate_succ_apply']; exact test_pdy ih

theorem test_mixed {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) (i j : ℕ) :
    IsTestFunction (mixedDeriv i j φ) :=
  test_pdx_iter (test_pdy_iter hφ j) i

theorem pdx_iter_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : ℕ) (x y : ℝ) :
    pdx^[i] φ (x, y) = deriv^[i] (fun t => φ (t, y)) x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have hc : ContDiff ℝ (⊤ : ℕ∞) (pdx^[i] φ) := by
      clear ih
      induction i with
      | zero => simpa using hφ
      | succ i ih2 => rw [Function.iterate_succ_apply']; exact pdx_contDiff ih2
    rw [Function.iterate_succ_apply', pdx_eq (hc.differentiable (by simp)),
      Function.iterate_succ_apply']
    congr 1
    funext t
    exact ih t

theorem pdy_iter_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : ℕ) (x y : ℝ) :
    pdy^[j] φ (x, y) = deriv^[j] (fun t => φ (x, t)) y := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have hc : ContDiff ℝ (⊤ : ℕ∞) (pdy^[j] φ) := by
      clear ih
      induction j with
      | zero => simpa using hφ
      | succ j ih2 => rw [Function.iterate_succ_apply']; exact pdy_contDiff ih2
    rw [Function.iterate_succ_apply', pdy_eq (hc.differentiable (by simp)),
      Function.iterate_succ_apply']
    congr 1
    funext t
    exact ih t

theorem sec1_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (t, y)) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

theorem sec2_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (x, t)) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

theorem sec1_cs {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport (fun t => φ (t, y)) := by
  refine HasCompactSupport.intro (K := Prod.fst '' tsupport φ) (hφ.image continuous_fst) ?_
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact ht ⟨(t, y), h, rfl⟩

theorem sec2_cs {φ : ℝ × ℝ → ℝ} (hφ : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport (fun t => φ (x, t)) := by
  refine HasCompactSupport.intro (K := Prod.snd '' tsupport φ) (hφ.image continuous_snd) ?_
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact ht ⟨(x, t), h, rfl⟩

-- One-dimensional integration by parts

theorem iter_cs {h : ℝ → ℝ} (hh : HasCompactSupport h) (i : ℕ) :
    HasCompactSupport (deriv^[i] h) := by
  induction i with
  | zero => simpa using hh
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.deriv

theorem ibp1 {a h : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) :
    ∫ x, a x * deriv h x = -∫ x, deriv a x * h x := by
  have hda : Differentiable ℝ a := ha.differentiable (by simp)
  have hdh : Differentiable ℝ h := hh.differentiable (by simp)
  have hca : Continuous (deriv a) := (ha.continuous_deriv (by simp))
  have hch : Continuous (deriv h) := (hh.continuous_deriv (by simp))
  apply integral_mul_deriv_eq_deriv_mul_of_integrable
  · intro x _; exact (hda x).hasDerivAt
  · intro x _; exact (hdh x).hasDerivAt
  · exact (ha.continuous.mul hch).integrable_of_hasCompactSupport hc.deriv.mul_left
  · exact (hca.mul hh.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (ha.continuous.mul hh.continuous).integrable_of_hasCompactSupport hc.mul_left

theorem ibp_iter (i : ℕ) : ∀ {a h : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) a → ContDiff ℝ (⊤ : ℕ∞) h →
    HasCompactSupport h →
    ∫ x, a x * deriv^[i] h x = (-1) ^ i * ∫ x, deriv^[i] a x * h x := by
  induction i with
  | zero => intro a h _ _ _; simp
  | succ i ih =>
    intro a h ha hh hc
    have had : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := by simpa using ha.iterate_deriv 1
    rw [Function.iterate_succ_apply', ibp1 ha (hh.iterate_deriv i) (iter_cs hc i),
      ih had hh hc, Function.iterate_succ_apply]
    ring


-- The functions `B_m(y) = y_+^m / m!`

noncomputable def Bf (m : ℕ) (y : ℝ) : ℝ :=
  Set.indicator (Set.Ioi 0) (fun y : ℝ => y ^ m / (m.factorial : ℝ)) y

theorem Bf_pos {m : ℕ} {y : ℝ} (hy : 0 < y) : Bf m y = y ^ m / (m.factorial : ℝ) := by
  unfold Bf; rw [Set.indicator_of_mem (show y ∈ Set.Ioi 0 from hy)]

theorem Bf_nonpos {m : ℕ} {y : ℝ} (hy : y ≤ 0) : Bf m y = 0 := by
  unfold Bf; rw [Set.indicator_of_notMem (show y ∉ Set.Ioi 0 from fun h => absurd h (not_lt.mpr hy))]

theorem bound_supp {h : ℝ → ℝ} (hc : HasCompactSupport h) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ y → h y = 0 ∧ deriv h y = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, by positivity, fun y hy => ⟨?_, ?_⟩⟩
  · apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have h1 : R < y := by linarith [le_max_left R 0]
    have h2 : |y| = y := abs_of_pos (by linarith [le_max_right R 0])
    linarith
  · apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR (tsupport_deriv_subset hm)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have h1 : R < y := by linarith [le_max_left R 0]
    have h2 : |y| = y := abs_of_pos (by linarith [le_max_right R 0])
    linarith

theorem int_eq_interval {f g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ y, y ∉ Set.Ioc 0 R → f y = 0) (hfg : ∀ y ∈ Set.Ioc 0 R, f y = g y) :
    ∫ y, f y = ∫ y in (0 : ℝ)..R, g y := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf, intervalIntegral.integral_of_le hR.le]
  exact setIntegral_congr_fun measurableSet_Ioc hfg

theorem hasDeriv_pw (m : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (m + 1) / ((m + 1).factorial : ℝ))
      (y ^ m / (m.factorial : ℝ)) y := by
  have h := (hasDerivAt_pow (m + 1) y).div_const ((m + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem ibpB (m : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    ∫ y, Bf (m + 1) y * deriv h y = -∫ y, Bf m y * h y := by
  obtain ⟨R, hR, hRh⟩ := bound_supp hc
  have e1 : ∫ y, Bf (m + 1) y * deriv h y =
      ∫ y in (0 : ℝ)..R, y ^ (m + 1) / ((m + 1).factorial : ℝ) * deriv h y := by
    apply int_eq_interval hR
    · intro y hy
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with hy | hy
      · rw [Bf_nonpos hy, zero_mul]
      · rw [(hRh y hy.le).2, mul_zero]
    · intro y hy; rw [Bf_pos hy.1]
  have e2 : ∫ y, Bf m y * h y =
      ∫ y in (0 : ℝ)..R, y ^ m / (m.factorial : ℝ) * h y := by
    apply int_eq_interval hR
    · intro y hy
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with hy | hy
      · rw [Bf_nonpos hy, zero_mul]
      · rw [(hRh y hy.le).1, mul_zero]
    · intro y hy; rw [Bf_pos hy.1]
  rw [e1, e2]
  have hdh : Differentiable ℝ h := hh.differentiable (by simp)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ => hasDeriv_pw m y)
    (fun y _ => (hdh y).hasDerivAt)
    ((by fun_prop : Continuous fun y : ℝ => y ^ m / (m.factorial : ℝ)).intervalIntegrable _ _)
    ((hh.continuous_deriv (by simp)).intervalIntegrable _ _)]
  rw [(hRh R le_rfl).1]
  simp

theorem ibpB_iter (j : ℕ) : ∀ (m : ℕ), j ≤ m → ∀ {h : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h →
    HasCompactSupport h →
    ∫ y, Bf m y * deriv^[j] h y = (-1) ^ j * ∫ y, Bf (m - j) y * h y := by
  induction j with
  | zero => intro m _ h _ _; simp
  | succ j ih =>
    intro m hm h hh hc
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply', ibpB m' (hh.iterate_deriv j) (iter_cs hc j),
      ih m' (by omega) hh hc]
    rw [show m' + 1 - (j + 1) = m' - j by omega]
    ring

theorem intH {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    ∫ y, Bf 0 y * deriv h y = -h 0 := by
  obtain ⟨R, hR, hRh⟩ := bound_supp hc
  have e1 : ∫ y, Bf 0 y * deriv h y = ∫ y in (0 : ℝ)..R, deriv h y := by
    apply int_eq_interval hR
    · intro y hy
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with hy | hy
      · rw [Bf_nonpos hy, zero_mul]
      · rw [(hRh y hy.le).2, mul_zero]
    · intro y hy; rw [Bf_pos hy.1]; simp
  have hdh : Differentiable ℝ h := hh.differentiable (by simp)
  rw [e1, intervalIntegral.integral_deriv_eq_sub (fun y _ => hdh y)
    ((hh.continuous_deriv (by simp)).intervalIntegrable _ _), (hRh R le_rfl).1]
  ring


-- Two-dimensional integrals of `a(x) B_m(y)` against test functions

noncomputable def gfun (A : ℝ → ℝ) (m : ℕ) : ℝ × ℝ → ℝ := fun z => A z.1 * Bf m z.2

theorem gfun_eq_ind (A : ℝ → ℝ) (m : ℕ) :
    gfun A m = Set.indicator {z : ℝ × ℝ | 0 < z.2}
      (fun z => A z.1 * (z.2 ^ m / (m.factorial : ℝ))) := by
  funext z
  by_cases hz : 0 < z.2
  · rw [Set.indicator_of_mem (show z ∈ {z : ℝ × ℝ | 0 < z.2} from hz)]
    simp only [gfun, Bf_pos hz]
  · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ × ℝ | 0 < z.2} from hz)]
    simp only [gfun, Bf_nonpos (not_lt.mp hz), mul_zero]

theorem gfun_locInt {A : ℝ → ℝ} (hA : Continuous A) (m : ℕ) :
    LocallyIntegrable (gfun A m) volume := by
  rw [gfun_eq_ind]
  exact (Continuous.locallyIntegrable (by fun_prop)).indicator
    (measurableSet_lt measurable_const measurable_snd)

theorem gfun_meas {A : ℝ → ℝ} (hA : Continuous A) (m : ℕ) : Measurable (gfun A m) := by
  rw [gfun_eq_ind]
  exact (Continuous.measurable (by fun_prop)).indicator
    (measurableSet_lt measurable_const measurable_snd)

theorem int_g_test {A : ℝ → ℝ} (hA : Continuous A) (m : ℕ) {T : ℝ × ℝ → ℝ}
    (hT : IsTestFunction T) : Integrable (fun z => gfun A m z * T z) volume :=
  (gfun_locInt hA m).integrable_smul_right_of_hasCompactSupport hT.1.continuous hT.2

theorem stepX {A : ℝ → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (m i : ℕ) {ψ : ℝ × ℝ → ℝ}
    (hψ : IsTestFunction ψ) :
    ∫ z, gfun A m z * pdx^[i] ψ z = (-1) ^ i * ∫ z, gfun (deriv^[i] A) m z * ψ z := by
  have hdA : ContDiff ℝ (⊤ : ℕ∞) (deriv^[i] A) := hA.iterate_deriv i
  have i1 := int_g_test hA.continuous m (test_pdx_iter hψ i)
  have i2 := int_g_test hdA.continuous m hψ
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_const_mul]
  congr 1
  funext y
  have e1 : (fun x => gfun A m (x, y) * pdx^[i] ψ (x, y)) =
      fun x => Bf m y * (A x * deriv^[i] (fun t => ψ (t, y)) x) := by
    funext x; rw [pdx_iter_eq hψ.1]; simp only [gfun]; ring
  have e2 : (fun x => gfun (deriv^[i] A) m (x, y) * ψ (x, y)) =
      fun x => Bf m y * (deriv^[i] A x * ψ (x, y)) := by
    funext x; simp only [gfun]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul,
    ibp_iter i hA (sec1_contDiff hψ.1 y) (sec1_cs hψ.2 y)]
  ring

theorem stepY {A : ℝ → ℝ} (hA : Continuous A) (m j : ℕ) (hj : j ≤ m) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTestFunction φ) :
    ∫ z, gfun A m z * pdy^[j] φ z = (-1) ^ j * ∫ z, gfun A (m - j) z * φ z := by
  have i1 := int_g_test hA m (test_pdy_iter hφ j)
  have i2 := int_g_test hA (m - j) hφ
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
  congr 1
  funext x
  have e1 : (fun y => gfun A m (x, y) * pdy^[j] φ (x, y)) =
      fun y => A x * (Bf m y * deriv^[j] (fun t => φ (x, t)) y) := by
    funext y; rw [pdy_iter_eq hφ.1]; simp only [gfun]; ring
  have e2 : (fun y => gfun A (m - j) (x, y) * φ (x, y)) =
      fun y => A x * (Bf (m - j) y * φ (x, y)) := by
    funext y; simp only [gfun]; ring
  rw [e1, e2, integral_const_mul, integral_const_mul,
    ibpB_iter j m hj (sec2_contDiff hφ.1 x) (sec2_cs hφ.2 x)]
  ring

theorem weak_g {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) {m i j : ℕ} (hj : j ≤ m) :
    HasWeakDeriv i j (gfun a m) (gfun (deriv^[i] a) (m - j)) := by
  refine ⟨gfun_locInt ha.continuous m, gfun_locInt (ha.iterate_deriv i).continuous _, ?_⟩
  intro φ hφ
  unfold mixedDeriv
  rw [stepX ha m i (test_pdy_iter hφ j), stepY (ha.iterate_deriv i).continuous m j hj hφ]
  ring


-- Product test functions

noncomputable def tensor (α β : ℝ → ℝ) : ℝ × ℝ → ℝ := fun z => α z.1 * β z.2

theorem test_tensor {α β : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hαc : HasCompactSupport α)
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβc : HasCompactSupport β) : IsTestFunction (tensor α β) := by
  refine ⟨(hα.comp contDiff_fst).mul (hβ.comp contDiff_snd), ?_⟩
  refine HasCompactSupport.intro (K := tsupport α ×ˢ tsupport β) (hαc.prod hβc) ?_
  intro z hz
  simp only [tensor]
  rw [Set.mem_prod, not_and_or] at hz
  rcases hz with hz | hz
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem tensor_diff {α β : ℝ → ℝ} (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) :
    Differentiable ℝ (tensor α β) :=
  (hα.comp differentiable_fst).mul (hβ.comp differentiable_snd)

theorem pdx_tensor {α β : ℝ → ℝ} (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) :
    pdx (tensor α β) = tensor (deriv α) β := by
  funext z
  obtain ⟨x, y⟩ := z
  rw [pdx_eq (tensor_diff hα hβ)]
  simp only [tensor]
  exact deriv_mul_const (hα x) (β y)

theorem pdy_tensor {α β : ℝ → ℝ} (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) :
    pdy (tensor α β) = tensor α (deriv β) := by
  funext z
  obtain ⟨x, y⟩ := z
  rw [pdy_eq (tensor_diff hα hβ)]
  simp only [tensor]
  exact deriv_const_mul _ (hβ y)

theorem mixed_tensor {α β : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (i j : ℕ) : mixedDeriv i j (tensor α β) = tensor (deriv^[i] α) (deriv^[j] β) := by
  have hy : ∀ j : ℕ, pdy^[j] (tensor α β) = tensor α (deriv^[j] β) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih,
        pdy_tensor (hα.differentiable (by simp)) ((hβ.iterate_deriv j).differentiable (by simp)),
        Function.iterate_succ_apply']
  have hx : ∀ i : ℕ, pdx^[i] (tensor α (deriv^[j] β)) = tensor (deriv^[i] α) (deriv^[j] β) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih,
        pdx_tensor ((hα.iterate_deriv i).differentiable (by simp))
          ((hβ.iterate_deriv j).differentiable (by simp)),
        Function.iterate_succ_apply']
  unfold mixedDeriv
  rw [hy, hx]

theorem int_gfun_tensor (A : ℝ → ℝ) (m : ℕ) (α β : ℝ → ℝ) :
    ∫ z, gfun A m z * tensor α β z = (∫ x, A x * α x) * ∫ y, Bf m y * β y := by
  have e : (fun z : ℝ × ℝ => gfun A m z * tensor α β z) =
      fun z => (A z.1 * α z.1) * (Bf m z.2 * β z.2) := by
    funext z; simp only [gfun, tensor]; ring
  rw [e, Measure.volume_eq_prod]
  exact integral_prod_mul (fun x => A x * α x) (fun y => Bf m y * β y)

-- Weighted bounds

theorem exp_fin {ω : ℝ × ℝ → ℝ} {k p : ℕ} (hey : MemW k p ω (fun z => Real.exp z.2)) :
    ∫⁻ z, ENNReal.ofReal (Real.exp z.2 ^ p * ω z) < ⊤ := by
  obtain ⟨g0, hg0, hfin⟩ := hey 0 0 (by omega)
  have hloc : LocallyIntegrable (fun z : ℝ × ℝ => Real.exp z.2) volume :=
    Continuous.locallyIntegrable (by fun_prop)
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), Real.exp z.2 = g0 z := by
    refine ae_eq_of_integral_contDiff_smul_eq hloc hg0.2.1 ?_
    intro φ hφ hφc
    have h := hg0.2.2 φ ⟨hφ, hφc⟩
    simp only [mixedDeriv, Function.iterate_zero, id, pow_zero, one_mul, add_zero] at h
    simp only [smul_eq_mul]
    rw [show (fun x : ℝ × ℝ => φ x * Real.exp x.2) = fun x => Real.exp x.2 * φ x from
      funext fun x => mul_comm _ _, h]
    congr 1; funext x; ring
  unfold weightedInt at hfin
  rw [← lintegral_congr_ae (hae.mono fun z hz => by
    show ENNReal.ofReal (|g0 z| ^ p * ω z) = ENNReal.ofReal (Real.exp z.2 ^ p * ω z)
    rw [← hz, abs_of_pos (Real.exp_pos _)])]
  exact hfin

theorem Bf_bound (m q p : ℕ) (hq : 1 ≤ q) (hp : 1 ≤ p) (y : ℝ) :
    |Bf m y| ^ q ≤ ((m * q).factorial : ℝ) * Real.exp y ^ p := by
  rcases le_or_gt y 0 with hy | hy
  · rw [Bf_nonpos hy, abs_zero, zero_pow (by omega)]
    positivity
  · rw [Bf_pos hy]
    have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h1 : |y ^ m / (m.factorial : ℝ)| ≤ y ^ m := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (by positivity) hf
    have h2 : |y ^ m / (m.factorial : ℝ)| ^ q ≤ (y ^ m) ^ q :=
      pow_le_pow_left₀ (abs_nonneg _) h1 q
    have h3 : (y ^ m) ^ q ≤ ((m * q).factorial : ℝ) * Real.exp y := by
      rw [← pow_mul]
      have := Real.pow_div_factorial_le_exp y hy.le (m * q)
      have hfp : (0 : ℝ) < ((m * q).factorial : ℝ) := by positivity
      rw [div_le_iff₀ hfp] at this
      linarith
    have h4 : Real.exp y ≤ Real.exp y ^ p :=
      le_self_pow₀ (Real.one_le_exp hy.le) (by omega)
    have hfp : (0 : ℝ) ≤ ((m * q).factorial : ℝ) := by positivity
    nlinarith

theorem weighted_g {A : ℝ → ℝ} (hA : Continuous A) (hAc : HasCompactSupport A) (m q p : ℕ)
    (hq : 1 ≤ q) (hp : 1 ≤ p) {ω : ℝ × ℝ → ℝ} (hω : ∀ z, 0 ≤ ω z)
    (hI : ∫⁻ z, ENNReal.ofReal (Real.exp z.2 ^ p * ω z) < ⊤) :
    weightedInt q ω (gfun A m) < ⊤ := by
  obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuous hA
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  set C : ℝ := M ^ q * ((m * q).factorial : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ z : ℝ × ℝ, ENNReal.ofReal (|gfun A m z| ^ q * ω z) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp z.2 ^ p * ω z) := by
    intro z
    rw [← ENNReal.ofReal_mul hC0]
    apply ENNReal.ofReal_le_ofReal
    simp only [gfun]
    rw [abs_mul, mul_pow]
    have h1 : |A z.1| ^ q ≤ M ^ q := pow_le_pow_left₀ (abs_nonneg _) (by simpa using hM z.1) q
    have h2 := Bf_bound m q p hq hp z.2
    have h3 : |A z.1| ^ q * |Bf m z.2| ^ q ≤ M ^ q * (((m * q).factorial : ℝ) * Real.exp z.2 ^ p) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (hω z)
    rw [hC]
    nlinarith [hω z]
  unfold weightedInt
  calc ∫⁻ z, ENNReal.ofReal (|gfun A m z| ^ q * ω z)
      ≤ ∫⁻ z, ENNReal.ofReal C * ENNReal.ofReal (Real.exp z.2 ^ p * ω z) := lintegral_mono hpt
    _ = ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (Real.exp z.2 ^ p * ω z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI


-- Bump functions

noncomputable def bp1 : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def bp2 : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

noncomputable def bseq (n : ℕ) : ℝ → ℝ := fun y => bp1 (((n : ℝ) + 1) * y)

theorem bseq_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bseq n) :=
  bp1.contDiff.comp (contDiff_const.mul contDiff_id)

theorem bseq_cs (n : ℕ) : HasCompactSupport (bseq n) := by
  have := bp1.hasCompactSupport.comp_smul (show ((n : ℝ) + 1) ≠ 0 by positivity)
  show HasCompactSupport (fun y : ℝ => bp1 (((n : ℝ) + 1) * y))
  simpa [smul_eq_mul] using this

theorem bp1_zero : bp1 (0 : ℝ) = 1 :=
  bp1.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_self]; exact bp1.rIn_pos.le)

theorem bseq_zero (n : ℕ) : bseq n 0 = 1 := by
  simp only [bseq, mul_zero]; exact bp1_zero

theorem bp1_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : bp1 x = 0 := by
  apply Function.notMem_support.mp
  rw [bp1.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
  show ¬ |x| < 2
  linarith

theorem bseq_le (n : ℕ) (y : ℝ) : |bseq n y| ≤ bp2 y := by
  by_cases h : 2 ≤ |((n : ℝ) + 1) * y|
  · simp only [bseq, bp1_eq_zero h, abs_zero]; exact bp2.nonneg
  · rw [not_le] at h
    have h1 : |y| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at h
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
      nlinarith [abs_nonneg y]
    have h2 : bp2 y = 1 := bp2.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact h1)
    rw [h2]
    show |bp1 (((n : ℝ) + 1) * y)| ≤ 1
    rw [abs_of_nonneg bp1.nonneg]
    exact bp1.le_one

theorem bseq_ev {y : ℝ} (hy : y ≠ 0) : ∀ᶠ n : ℕ in atTop, bseq n y = 0 := by
  have hy' : 0 < |y| := abs_pos.mpr hy
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |y|)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  apply bp1_eq_zero
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hy'] at hN
  nlinarith

-- The contradiction

theorem final (ω : ℝ × ℝ → ℝ) (k p q : ℕ) (hω : ∀ z, 0 ≤ ω z) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hey : MemW k p ω (fun z => Real.exp z.2))
    (hsurj : ∀ g : ℝ × ℝ → ℝ, MemW (k - 1) q ω g →
      ∃ v : ℝ × ℝ → ℝ, MemW k p ω v ∧ HasWeakDeriv 1 0 v g) : False := by
  set a : ℝ → ℝ := ⇑bp1 with ha_def
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := bp1.contDiff
  have hac : HasCompactSupport a := bp1.hasCompactSupport
  have hI := exp_fin hey
  have hg : MemW (k - 1) q ω (gfun a (k - 1)) := by
    intro i j hij
    refine ⟨gfun (deriv^[i] a) (k - 1 - j), weak_g ha (by omega), ?_⟩
    exact weighted_g (ha.iterate_deriv i).continuous (iter_cs hac i) _ q p hq hp hω hI
  obtain ⟨v, hv, hvd⟩ := hsurj _ hg
  obtain ⟨w, hw, -⟩ := hv 0 k (by omega)
  have ha' : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := by simpa using ha.iterate_deriv 1
  have hac' : HasCompactSupport (deriv a) := hac.deriv
  set I : ℝ := ∫ x, a x * a x with hI_def
  have key : ∀ n : ℕ, ∫ z, w z * tensor (deriv a) (bseq n) z = -I := by
    intro n
    have hb := bseq_contDiff n
    have hbc := bseq_cs n
    have hbk : ContDiff ℝ (⊤ : ℕ∞) (deriv^[k] (bseq n)) := hb.iterate_deriv k
    have hbkc := iter_cs hbc k
    have E1 := hw.2.2 _ (test_tensor ha' hac' hb hbc)
    have E2 := hvd.2.2 _ (test_tensor ha hac hbk hbkc)
    rw [mixed_tensor ha' hb] at E1
    rw [mixed_tensor ha hbk] at E2
    simp only [Function.iterate_zero, id, Function.iterate_one] at E1 E2
    rw [int_gfun_tensor] at E2
    have hB : ∫ y, Bf (k - 1) y * deriv^[k] (bseq n) y = (-1) ^ k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hb' : ContDiff ℝ (⊤ : ℕ∞) (deriv (bseq n)) := by simpa using hb.iterate_deriv 1
      rw [Function.iterate_succ_apply, Nat.add_sub_cancel,
        ibpB_iter k' k' le_rfl hb' hbc.deriv, Nat.sub_self, intH hb hbc, bseq_zero]
      ring
    rw [hB] at E2
    have h := E1.symm.trans E2
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [zero_add, add_zero, pow_one] at h
    linear_combination ((-1 : ℝ) ^ k) * h -
      ((∫ z, w z * tensor (deriv a) (bseq n) z) + I) * hsq
  have hIpos : 0 < I := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (ha.continuous.mul ha.continuous) hac.mul_left (fun x => mul_self_nonneg (a x))
    simp [ha_def, bp1_zero]
  have hnull : (volume : Measure (ℝ × ℝ)) {z | z.2 = 0} = 0 := by
    have : {z : ℝ × ℝ | z.2 = 0} = Set.univ ×ˢ {0} := by ext z; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.2 ≠ 0 := by
    rw [ae_iff]; simpa using hnull
  have T2 := test_tensor ha' hac' bp2.contDiff bp2.hasCompactSupport
  have hlim : Tendsto (fun n : ℕ => ∫ z, w z * tensor (deriv a) (bseq n) z) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun n z => w z * tensor (deriv a) (bseq n) z) (f := fun _ => (0 : ℝ))
      (fun z => |w z * tensor (deriv a) bp2 z|) ?_ ?_ ?_ ?_
    · simpa using this
    · intro n
      exact hw.2.1.aestronglyMeasurable.mul
        (test_tensor ha' hac' (bseq_contDiff n) (bseq_cs n)).1.continuous.aestronglyMeasurable
    · have := (hw.2.1.integrable_smul_right_of_hasCompactSupport T2.1.continuous T2.2).abs
      simpa [smul_eq_mul] using this
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      simp only [tensor, Real.norm_eq_abs, abs_mul]
      have h1 := bseq_le n z.2
      have h2 : |bp2 z.2| = bp2 z.2 := abs_of_nonneg bp2.nonneg
      rw [h2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (abs_nonneg _)
    · filter_upwards [hae] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [bseq_ev hz] with n hn
      simp [tensor, hn]
  have hlim2 : Tendsto (fun n : ℕ => ∫ z, w z * tensor (deriv a) (bseq n) z) atTop (𝓝 (-I)) := by
    simp only [key]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hlim2 hlim
  linarith

end OMA.W3016

open OMA.S_mo_139806 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139806.main) := by
  rintro ⟨ω, k, p, q, hω, hk, hp, hq, ⟨-, -, -, hey, -⟩, -, hsurj⟩
  exact OMA.W3016.final ω k p q hω hk hp hq hey hsurj
