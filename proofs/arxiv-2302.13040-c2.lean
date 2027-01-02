import OMAStatements.S_arxiv_2302_13040_c2
import Mathlib

namespace DiracScale

open MeasureTheory OMA.S_arxiv_2302_13040_c2
open scoped ContDiff Pointwise

/-- dilation -/
def dil (s : ℝ) (u : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun x => u (s • x)

variable {a b s : ℝ}

lemma tri_smul (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) : s • triangle a b = triangle (s*a) (s*b) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  simp only [triangle, Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 : s⁻¹ * x.1 / a = x.1 / (s*a) := by field_simp
  have h2 : s⁻¹ * x.2 / b = x.2 / (s*b) := by field_simp
  rw [h1, h2, mul_pos_iff_of_pos_left (inv_pos.2 hs), mul_pos_iff_of_pos_left (inv_pos.2 hs)]

lemma int_tri (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (f : ℝ × ℝ → ℝ) :
    ∫ x in triangle a b, f (s • x) = (s^2)⁻¹ * ∫ x in triangle (s*a) (s*b), f x := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f (triangle a b) hs, tri_smul ha hb hs]
  simp

lemma mass_dil (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (u v : ℝ × ℝ → ℂ) :
    massSq a b (dil s u) (dil s v) = (s^2)⁻¹ * massSq (s*a) (s*b) u v :=
  int_tri ha hb hs (fun x => ‖u x‖ ^ 2 + ‖v x‖ ^ 2)

lemma grad_dil (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (u v : ℝ × ℝ → ℂ) :
    gradSq a b (dil s u) (dil s v) = gradSq (s*a) (s*b) u v := by
  have h := int_tri ha hb hs (fun x => ‖fderiv ℝ u x (1, 0)‖ ^ 2 + ‖fderiv ℝ u x (0, 1)‖ ^ 2 +
    ‖fderiv ℝ v x (1, 0)‖ ^ 2 + ‖fderiv ℝ v x (0, 1)‖ ^ 2)
  have h2 : ∀ (w : ℝ × ℝ → ℂ) x, fderiv ℝ (dil s w) x = s • fderiv ℝ w (s • x) := by
    intro w x
    exact fderiv_comp_smul (f := w) s
  have h3 : gradSq a b (dil s u) (dil s v) = ∫ x in triangle a b, s^2 * (‖fderiv ℝ u (s • x) (1, 0)‖ ^ 2 +
      ‖fderiv ℝ u (s • x) (0, 1)‖ ^ 2 +
      ‖fderiv ℝ v (s • x) (1, 0)‖ ^ 2 + ‖fderiv ℝ v (s • x) (0, 1)‖ ^ 2) := by
    unfold gradSq
    congr 1; funext x
    simp only [h2, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h3, integral_const_mul, h, gradSq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma bdry_dil (hs : 0 < s) (u v : ℝ × ℝ → ℂ) :
    bdrySq a b (dil s u) (dil s v) = s⁻¹ * bdrySq (s*a) (s*b) u v := by
  unfold bdrySq dil
  have h1 : ∫ x in (0 : ℝ)..a, (‖u (s • (x, (0:ℝ)))‖ ^ 2 + ‖v (s • (x, (0:ℝ)))‖ ^ 2) =
      s⁻¹ * ∫ x in (0 : ℝ)..(s*a), (‖u (x, 0)‖ ^ 2 + ‖v (x, 0)‖ ^ 2) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := a)
      (fun x : ℝ => ‖u (x, 0)‖ ^ 2 + ‖v (x, 0)‖ ^ 2) hs.ne'
    simpa using this
  have h2 : ∫ x in (0 : ℝ)..b, (‖u (s • ((0:ℝ), x))‖ ^ 2 + ‖v (s • ((0:ℝ), x))‖ ^ 2) =
      s⁻¹ * ∫ x in (0 : ℝ)..(s*b), (‖u (0, x)‖ ^ 2 + ‖v (0, x)‖ ^ 2) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := b)
      (fun x : ℝ => ‖u (0, x)‖ ^ 2 + ‖v (0, x)‖ ^ 2) hs.ne'
    simpa using this
  have h3 : Real.sqrt ((s*a)^2 + (s*b)^2) = s * Real.sqrt (a^2 + b^2) := by
    rw [← mul_pow_add_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  rw [h1, h2, h3]
  simp only [Prod.smul_mk, smul_eq_mul, mul_assoc]
  field_simp
where
  mul_pow_add_sq : s^2 * (a^2 + b^2) = (s*a)^2 + (s*b)^2 := by ring

lemma core_dil (hs : 0 < s) {u v : ℝ × ℝ → ℂ} (h : Core (s*a) (s*b) u v) :
    Core a b (dil s u) (dil s v) := by
  obtain ⟨hu, hv, cu, cv, hd, e1, e2, e3⟩ := h
  have hsm : ContDiff ℝ ∞ (fun x : ℝ × ℝ => s • x) := contDiff_const_smul s
  have hts : ∀ w : ℝ × ℝ → ℂ, tsupport (dil s w) ⊆ (fun x => s • x) ⁻¹' tsupport w := by
    intro w
    refine closure_minimal ?_ ((isClosed_tsupport w).preimage (continuous_const_smul s))
    intro x hx
    exact subset_closure hx
  refine ⟨hu.comp hsm, hv.comp hsm, cu.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne'),
    cv.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne'), ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left] at hd ⊢
    intro x hx hx2
    have hx' : s • x ∈ tsupport u ∪ tsupport v := hx.imp (fun h => hts u h) (fun h => hts v h)
    apply hd hx'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2 ⊢
    rcases hx2 with rfl | rfl | rfl <;> simp
  · intro x hx
    have := e1 (s*x) ⟨mul_pos hs hx.1, mul_lt_mul_of_pos_left hx.2 hs⟩
    simpa [dil] using this
  · intro x hx
    have := e2 (s*x) ⟨mul_pos hs hx.1, mul_lt_mul_of_pos_left hx.2 hs⟩
    simpa [dil] using this
  · intro t ht
    have := e3 t ht
    have h3 : Real.sqrt ((s*a)^2 + (s*b)^2) = s * Real.sqrt (a^2 + b^2) := by
      rw [show (s*a)^2 + (s*b)^2 = s^2 * (a^2 + b^2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hs.le]
    have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have h4 : (-((s*a : ℝ) : ℂ) + Complex.I * ((s*b : ℝ) : ℂ)) / (Real.sqrt ((s*a)^2 + (s*b)^2) : ℂ)
        = (-(a : ℂ) + Complex.I * (b : ℂ)) / (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) := by
      rw [h3]; push_cast
      rw [show (-((s:ℂ) * a) + Complex.I * (s * b)) = s * (-(a : ℂ) + Complex.I * (b : ℂ)) by ring,
        mul_div_mul_left _ _ hsc]
    rw [h4] at this
    simpa [dil, mul_assoc] using this

/-- the set of Rayleigh quotients -/
def RS (m a b : ℝ) : Set ℝ := {r | ∃ u v : ℝ × ℝ → ℂ, Core a b u v ∧ 0 < massSq a b u v ∧
    r = (gradSq a b u v + m ^ 2 * massSq a b u v + m * bdrySq a b u v) / massSq a b u v}

lemma grad_nonneg (u v : ℝ × ℝ → ℂ) : 0 ≤ gradSq a b u v := integral_nonneg fun x => by positivity

lemma bdry_nonneg (ha : 0 < a) (hb : 0 < b) (u v : ℝ × ℝ → ℂ) : 0 ≤ bdrySq a b u v := by
  unfold bdrySq
  have h1 := intervalIntegral.integral_nonneg (μ := volume) (f := fun x : ℝ => ‖u (x, 0)‖ ^ 2 + ‖v (x, 0)‖ ^ 2)
    ha.le (fun x _ => by positivity)
  have h2 := intervalIntegral.integral_nonneg (μ := volume) (f := fun x : ℝ => ‖u (0, x)‖ ^ 2 + ‖v (0, x)‖ ^ 2)
    hb.le (fun x _ => by positivity)
  have h3 := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun t : ℝ => ‖u (a * (1 - t), b * t)‖ ^ 2 + ‖v (a * (1 - t), b * t)‖ ^ 2)
    zero_le_one (fun x _ => by positivity)
  have := mul_nonneg (Real.sqrt_nonneg (a^2+b^2)) h3
  linarith

lemma rs_nonneg {m : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) : ∀ r ∈ RS m a b, 0 ≤ r := by
  rintro r ⟨u, v, -, hM, rfl⟩
  have := grad_nonneg (a := a) (b := b) u v
  have := bdry_nonneg ha hb u v
  positivity

lemma rs_scale {m : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) {r : ℝ} (hr : r ∈ RS m (s*a) (s*b)) :
    s^2 * r ∈ RS (s*m) a b := by
  obtain ⟨u, v, hc, hM, rfl⟩ := hr
  refine ⟨dil s u, dil s v, core_dil hs hc, ?_, ?_⟩
  · rw [mass_dil ha hb hs]; positivity
  · rw [mass_dil ha hb hs, grad_dil ha hb hs, bdry_dil hs]
    field_simp

lemma rs_eq {m : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    RS (s*m) a b = (s^2) • RS m (s*a) (s*b) := by
  ext r
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity)]
  constructor
  · intro h
    have h' := rs_scale (a := s*a) (b := s*b) (s := s⁻¹) (m := s*m) (r := r)
      (mul_pos hs ha) (mul_pos hs hb) (inv_pos.2 hs)
      (by rwa [inv_mul_cancel_left₀ hs.ne', inv_mul_cancel_left₀ hs.ne'])
    rwa [inv_mul_cancel_left₀ hs.ne', inv_pow] at h'
  · intro h
    have := rs_scale ha hb hs h
    rwa [smul_eq_mul, mul_inv_cancel_left₀ (by positivity)] at this

lemma scaling (m : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    eigSq m (s*a) (s*b) = eigSq (s*m) a b / s^2 := by
  change sInf (RS m (s*a) (s*b)) = sInf (RS (s*m) a b) / s^2
  rw [rs_eq ha hb hs, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]
  field_simp

lemma mono {m : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) :
    eigSq m (s*a) (s*b) ≤ eigSq m a b := by
  have hs0 : 0 < s := by linarith
  change sInf (RS m (s*a) (s*b)) ≤ sInf (RS m a b)
  have hbd : BddBelow (RS m (s*a) (s*b)) := ⟨0, rs_nonneg hm (mul_pos hs0 ha) (mul_pos hs0 hb)⟩
  have hmem : ∀ r ∈ RS m a b, ∃ r' ∈ RS m (s*a) (s*b), r' ≤ r := by
    rintro r ⟨u, v, hc, hM, rfl⟩
    have ea : a = s⁻¹ * (s*a) := by field_simp
    have eb : b = s⁻¹ * (s*b) := by field_simp
    have hsi : 0 < s⁻¹ := inv_pos.2 hs0
    have hc' : Core (s*a) (s*b) (dil s⁻¹ u) (dil s⁻¹ v) := core_dil hsi (by rwa [← ea, ← eb])
    have m1 := mass_dil (mul_pos hs0 ha) (mul_pos hs0 hb) hsi u v
    have m2 := grad_dil (mul_pos hs0 ha) (mul_pos hs0 hb) hsi u v
    have m3 := bdry_dil (a := s*a) (b := s*b) hsi u v
    rw [← ea, ← eb] at m1 m2 m3
    refine ⟨_, ⟨dil s⁻¹ u, dil s⁻¹ v, hc', by rw [m1]; positivity, rfl⟩, ?_⟩
    rw [m1, m2, m3]
    have hA := grad_nonneg (a := a) (b := b) u v
    have hB := bdry_nonneg ha hb u v
    generalize gradSq a b u v = A at *
    generalize bdrySq a b u v = B at *
    generalize massSq a b u v = M at *
    have e1 : (A + m^2 * (((s⁻¹)^2)⁻¹ * M) + m * ((s⁻¹)⁻¹ * B)) / (((s⁻¹)^2)⁻¹ * M)
        = A / M * (s^2)⁻¹ + m^2 + m * B / M * s⁻¹ := by field_simp
    have e2 : (A + m^2 * M + m * B) / M = A / M * 1 + m^2 + m * B / M * 1 := by field_simp
    rw [e1, e2]
    have i1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    have i2 : (s^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
    gcongr
  rcases (RS m a b).eq_empty_or_nonempty with he | hne
  · have : RS m (s*a) (s*b) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r hr
      obtain ⟨u, v, hc, hM, -⟩ := hr
      have : (gradSq a b (dil s u) (dil s v) + m ^ 2 * massSq a b (dil s u) (dil s v) +
          m * bdrySq a b (dil s u) (dil s v)) / massSq a b (dil s u) (dil s v) ∈ RS m a b :=
        ⟨dil s u, dil s v, core_dil hs0 hc, by rw [mass_dil ha hb hs0]; positivity, rfl⟩
      rw [he] at this; exact this
    rw [he, this]
  · refine le_csInf hne fun r hr => ?_
    obtain ⟨r', h1, h2⟩ := hmem r hr
    exact (csInf_le hbd h1).trans h2

lemma area_to_perim {m : ℝ} (hm : 0 ≤ m) (h : AreaConjecture m) : PerimeterConjecture m := by
  intro a b k ha hb hk hp
  set j := Real.sqrt (a*b) with hj
  have hab : 0 < a*b := mul_pos ha hb
  have hj0 : 0 < j := Real.sqrt_pos.2 hab
  have hj2 : j^2 = a*b := Real.sq_sqrt hab.le
  have h1 : 2*j ≤ a + b := by nlinarith [sq_nonneg (a-b)]
  have h2 : Real.sqrt 2 * j ≤ Real.sqrt (a^2+b^2) := by
    rw [hj, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a-b)])
  have h3 : j ≤ k := by
    have h0 : 0 < 2 + Real.sqrt 2 := by positivity
    have : (2 + Real.sqrt 2) * j ≤ (2 + Real.sqrt 2) * k := by rw [← hp]; linarith
    exact le_of_mul_le_mul_left this h0
  have h4 := mono hm hj0 hj0 ((one_le_div hj0).2 h3)
  rw [div_mul_cancel₀ _ hj0.ne'] at h4
  exact h4.trans (h a b j ha hb hj0 hj2.symm)

end DiracScale

open DiracScale OMA.S_arxiv_2302_13040_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13040_c2.main := by
  refine ⟨fun m a b s ha hb hs => scaling m ha hb hs, fun m a b s hm ha hb hs => mono hm ha hb hs,
    fun m hm h => area_to_perim hm h, ?_, ?_⟩
  · intro h m t hm ht
    exact (h m hm).1 t (1/t) 1 ht (by positivity) one_pos (by field_simp)
  · intro h m hm
    have hA : AreaConjecture m := by
      intro a b k ha hb hk hab
      have h1 := h (k*m) (a/k) (by positivity) (by positivity)
      have e1 := scaling (a := 1) (b := 1) m one_pos one_pos hk
      have e2 := scaling (a := a/k) (b := 1/(a/k)) m (by positivity) (by positivity) hk
      have e3 : k * (a/k) = a := by field_simp
      have e4 : k * (1/(a/k)) = b := by field_simp; linarith
      rw [mul_one] at e1
      rw [e3, e4] at e2
      rw [e1, e2]
      gcongr
    exact ⟨hA, area_to_perim hm hA⟩
