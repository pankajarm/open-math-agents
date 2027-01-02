import OMAStatements.S_arxiv_2608_22730_c2
import Mathlib

namespace EdgeTensor

open MeasureTheory Matrix OMA.S_arxiv_2608_22730_c2

/-- Comparison of bilinear forms on a finite-dimensional space. -/
lemma cmp {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (B1 B2 : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h2 : ∀ v, v ≠ 0 → 0 < B2 v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * B1 v v ≤ B2 v v := by
  let e := (Module.finBasis ℝ V).equivFun
  have hcont : ∀ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, Continuous fun x => B (e.symm x) (e.symm x) := by
    intro B
    let B' : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] ℝ :=
      B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
    have h : ∀ x, B (e.symm x) (e.symm x) =
        ∑ i, x i • (B'.flip (fun j => if i = j then 1 else 0)) x := by
      intro x
      exact LinearMap.pi_apply_eq_sum_univ (B' x) x
    simp_rw [h]
    refine continuous_finsetSum _ fun i _ => (continuous_apply i).smul ?_
    exact LinearMap.continuous_of_finiteDimensional _
  have hscale : ∀ (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (r : ℝ) (v : V), B (r • v) (r • v) = r ^ 2 * B v v := by
    intro B r v; simp; ring
  have hunit : ∀ v : V, v ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ e (r • v) ∈ Metric.sphere (0 : Fin _ → ℝ) 1 := by
    intro v hv
    have : ‖e v‖ ≠ 0 := by simpa using hv
    refine ⟨‖e v‖⁻¹, inv_ne_zero this, ?_⟩
    simp [norm_smul, this]
  have hred : ∀ c : ℝ, (∀ x ∈ Metric.sphere (0 : Fin _ → ℝ) 1,
      c * B1 (e.symm x) (e.symm x) ≤ B2 (e.symm x) (e.symm x)) → ∀ v, c * B1 v v ≤ B2 v v := by
    intro c hc v
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨r, hr, hs⟩ := hunit v hv
    have := hc _ hs
    rw [LinearEquiv.symm_apply_apply, hscale, hscale] at this
    have hr2 : 0 < r ^ 2 := by positivity
    nlinarith
  have hK : IsCompact (Metric.sphere (0 : Fin (Module.finrank ℝ V) → ℝ) 1) := isCompact_sphere _ _
  rcases (Metric.sphere (0 : Fin (Module.finrank ℝ V) → ℝ) 1).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, hred 1 ?_⟩
    rw [h0]; intro x hx; exact absurd hx (Set.notMem_empty x)
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn h0 (hcont B2).continuousOn
  obtain ⟨x1, hx1, hmax⟩ := hK.exists_isMaxOn h0 (hcont B1).abs.continuousOn
  have hpos : 0 < B2 (e.symm x0) (e.symm x0) := by
    apply h2
    intro h
    have : x0 = 0 := by simpa using h
    rw [this] at hx0; simp at hx0
  set μ := B2 (e.symm x0) (e.symm x0)
  set M := |B1 (e.symm x1) (e.symm x1)|
  have hM : 0 ≤ M := abs_nonneg _
  refine ⟨μ / (M + 1), by positivity, hred _ fun x hx => ?_⟩
  have a1 : μ ≤ B2 (e.symm x) (e.symm x) := hmin hx
  have a2 : |B1 (e.symm x) (e.symm x)| ≤ M := hmax hx
  have a3 := (le_abs_self _).trans a2
  refine le_trans ?_ a1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

variable {d : ℕ} (T : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))

/-- Gradients of the barycentric coordinates. -/
noncomputable def grad : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  fun i k => T.coord i (Pi.single k 1) - T.coord i 0

lemma grad_dot (i : Fin (d + 1)) (v w : Fin d → ℝ) :
    ∑ k, grad T i k * (v - w) k = T.coord i v - T.coord i w := by
  have h1 : ∀ v w, T.coord i v - T.coord i w = (T.coord i).linear (v - w) := fun v w =>
    ((T.coord i).linearMap_vsub v w).symm
  rw [h1, LinearMap.pi_apply_eq_sum_univ (T.coord i).linear (v - w)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [grad, h1, sub_zero, smul_eq_mul, mul_comm]
  congr 2
  ext j; simp [Pi.single_apply, eq_comm]

lemma sum_grad (k : Fin d) : ∑ i, grad T i k = 0 := by
  simp only [grad, Finset.sum_sub_distrib, T.sum_coord_apply_eq_one, sub_self]

lemma sum_grad_mul (k p : Fin d) : ∑ i, T i p * grad T i k = if p = k then 1 else 0 := by
  have h := fun v => congrFun (T.linear_combination_coord_eq_self v) p
  have h1 := h (Pi.single k 1)
  have h0 := h 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h0
  calc ∑ i, T i p * grad T i k
      = ∑ i, T.coord i (Pi.single k 1) * T i p - ∑ i, T.coord i 0 * T i p := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [grad]; ring
    _ = _ := by rw [h1, h0]; simp [Pi.single_apply]

/-- Every symmetric matrix is an explicit combination of the edge tensors. -/
lemma expand (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (p q : Fin d) :
    ∑ i, ∑ j, (grad T * A * (grad T)ᵀ) i j * ((T i - T j) p * (T i - T j) q) = -2 * A p q := by
  set P : Matrix (Fin (d + 1)) (Fin d) ℝ := fun i p => T i p with hP
  set H := grad T * A * (grad T)ᵀ with hH
  have hPG : Pᵀ * grad T = 1 := by
    ext p k
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact sum_grad_mul T k p
  have hGP : (grad T)ᵀ * P = 1 := by
    have := congrArg Matrix.transpose hPG
    simpa [Matrix.transpose_mul] using this
  have hPHP : Pᵀ * H * P = A := by
    calc Pᵀ * H * P = (Pᵀ * grad T) * A * ((grad T)ᵀ * P) := by
          rw [hH]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hPG, hGP, Matrix.one_mul, Matrix.mul_one]
  have hsym : Hᵀ = H := by
    rw [hH]; simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
  have hrow : ∀ i, ∑ j, H i j = 0 := by
    intro i
    simp only [hH, Matrix.mul_apply (M := grad T * A), Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_grad, mul_zero, Finset.sum_const_zero]
  have hcol : ∀ j, ∑ i, H i j = 0 := by
    intro j
    rw [← hrow j]
    exact Finset.sum_congr rfl fun i _ => congrFun (congrFun hsym j) i
  have hc : ∀ p q, ∑ i, ∑ j, H i j * (T i p * T j q) = A p q := by
    intro p q
    conv_rhs => rw [← hPHP]
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, hP]; ring
  have h1 : ∑ i, ∑ j, H i j * (T i p * T i q) = 0 := by
    simp only [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have h2 : ∑ i, ∑ j, H i j * (T j p * T j q) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  have hs : A q p = A p q := congrFun (congrFun hA.eq p) q
  calc _ = ∑ i, ∑ j, H i j * (T i p * T i q) - ∑ i, ∑ j, H i j * (T i p * T j q)
        - ∑ i, ∑ j, H i j * (T i q * T j p) + ∑ i, ∑ j, H i j * (T j p * T j q) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h1, h2, hc p q, hc q p, hs]; ring

lemma dot_pos (e : Edge d) : 0 < (T e.1.1 - T e.1.2) ⬝ᵥ (T e.1.1 - T e.1.2) := by
  have h0 : T e.1.1 - T e.1.2 ≠ 0 := sub_ne_zero.mpr fun h => e.2.ne (T.ind.injective h)
  have h1 : 0 ≤ (T e.1.1 - T e.1.2) ⬝ᵥ (T e.1.1 - T e.1.2) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h1 fun h => h0 (dotProduct_self_eq_zero.mp h.symm)

lemma exists_scale (e : Edge d) : ∃ r : ℝ, r ≠ 0 ∧ tangent T e = r • (T e.1.1 - T e.1.2) :=
  ⟨_, inv_ne_zero (Real.sqrt_ne_zero'.mpr (dot_pos T e)), rfl⟩

lemma span_eq (A : Matrix (Fin d) (Fin d) ℝ) :
    A ∈ Submodule.span ℝ (Set.range fun e : Edge d => vecMulVec (tangent T e) (tangent T e)) ↔
      A.IsSymm := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      ext i j; simp [vecMulVec_apply, mul_comm]
    | zero => exact Matrix.isSymm_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => exact hx.smul a
  · intro hA
    set S := Submodule.span ℝ (Set.range fun e : Edge d => vecMulVec (tangent T e) (tangent T e))
    have hlt : ∀ e : Edge d, vecMulVec (T e.1.1 - T e.1.2) (T e.1.1 - T e.1.2) ∈ S := by
      intro e
      obtain ⟨r, hr, h⟩ := exists_scale T e
      have h1 : vecMulVec (T e.1.1 - T e.1.2) (T e.1.1 - T e.1.2) =
          (r⁻¹ * r⁻¹) • vecMulVec (tangent T e) (tangent T e) := by
        rw [h]; ext i j; simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [h1]
      exact S.smul_mem _ (Submodule.subset_span ⟨e, rfl⟩)
    have hall : ∀ i j, vecMulVec (T i - T j) (T i - T j) ∈ S := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · exact hlt ⟨(i, j), h⟩
      · subst h; simp
      · have h1 : vecMulVec (T i - T j) (T i - T j) = vecMulVec (T j - T i) (T j - T i) := by
          ext a b; simp only [vecMulVec_apply, Pi.sub_apply]; ring
        rw [h1]; exact hlt ⟨(j, i), h⟩
    have : A = (-(1 / 2) : ℝ) • ∑ i, ∑ j, (grad T * A * (grad T)ᵀ) i j •
        vecMulVec (T i - T j) (T i - T j) := by
      ext p q
      rw [Matrix.smul_apply, Matrix.sum_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      rw [expand T A hA p q]; ring
    rw [this]
    exact S.smul_mem _ (S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hall i j))

lemma quad_eq (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ A *ᵥ v = ∑ p, ∑ q, v p * v q * A p q := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma linInd : LinearIndependent ℝ
    (fun e : Edge d => vecMulVec (tangent T e) (tangent T e)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg f
  let φ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun B =>
    ∑ p, ∑ q, grad T f.1.1 p * B p q * grad T f.1.2 q
  have hφ : φ (∑ e, g e • vecMulVec (tangent T e) (tangent T e)) =
      ∑ e, g e * ((∑ p, grad T f.1.1 p * tangent T e p) * ∑ q, grad T f.1.2 q * tangent T e q) := by
    simp only [φ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by ring
  have hz : φ (∑ e, g e • vecMulVec (tangent T e) (tangent T e)) = 0 := by rw [hg]; simp [φ]
  have hdot : ∀ (i : Fin (d + 1)) (e : Edge d), ∃ r : ℝ, r ≠ 0 ∧ ∀ i,
      ∑ p, grad T i p * tangent T e p =
        r * ((if i = e.1.1 then 1 else 0) - (if i = e.1.2 then 1 else 0)) := by
    intro _ e
    obtain ⟨r, hr, h⟩ := exists_scale T e
    refine ⟨r, hr, fun i => ?_⟩
    rw [h, ← T.coord_apply, ← T.coord_apply, ← grad_dot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hz, Finset.sum_eq_single f] at hφ
  · obtain ⟨r, hr, h⟩ := hdot 0 f
    rw [h, h] at hφ
    have n1 := f.2.ne
    have n2 := f.2.ne'
    simp [n1, n2, hr] at hφ
    exact hφ
  · intro e _ hne
    obtain ⟨r, hr, h⟩ := hdot 0 e
    rw [h, h]
    have hf := f.2
    have he := e.2
    have hne' : ¬ (f.1.1 = e.1.1 ∧ f.1.2 = e.1.2) := fun h =>
      hne (Subtype.ext (Prod.ext h.1.symm h.2.symm))
    split_ifs with a b c c b c c <;> first | (exfalso; omega) | (exfalso; exact hne' ⟨by assumption, by assumption⟩) | simp
  · simp

/-! ### Integrals over the simplex -/

/-- The simplex. -/
abbrev hull : Set (Fin d → ℝ) := convexHull ℝ (Set.range T)

lemma hull_compact : IsCompact (hull T) := (Set.finite_range T).isCompact_convexHull ℝ

lemma int_on {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f (hull T) :=
  hf.continuousOn.integrableOn_compact (hull_compact T)

lemma zero_of_int {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (h0 : ∀ x ∈ hull T, 0 ≤ g x)
    (hi : ∫ x in hull T, g x = 0) : ∀ x ∈ interior (hull T), g x = 0 := by
  have hm : MeasurableSet (hull T) := (hull_compact T).measurableSet
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall h0)) (int_on T hg)).mp hi
  have h2 : g =ᵐ[volume.restrict (interior (hull T))] fun _ => 0 :=
    ae_restrict_of_ae_restrict_of_subset interior_subset h1
  exact Measure.eqOn_open_of_ae_eq h2 isOpen_interior hg.continuousOn continuousOn_const

lemma poly_zero (p : MvPolynomial (Fin d) ℝ)
    (h : ∀ x ∈ interior (hull T), MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior _ T.centroid_mem_interior_convexHull
  set x0 := Finset.univ.centroid ℝ T
  refine MvPolynomial.funext_set (fun i => Metric.ball (x0 i) ε) (fun i => ?_) fun x hx => ?_
  · rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)
  · rw [map_zero]
    apply h; apply hb
    rw [ball_pi _ hε]; exact hx

lemma tri_cont {w : (Fin d → ℝ) → ℝ} (hw : Continuous w) (p q : MvPolynomial (Fin d) ℝ) :
    Continuous fun x => w x * (MvPolynomial.eval x p * MvPolynomial.eval x q) :=
  hw.mul ((MvPolynomial.continuous_eval p).mul (MvPolynomial.continuous_eval q))

/-- Weighted `L²` form on polynomials. -/
noncomputable def bil (w : (Fin d → ℝ) → ℝ) (hw : Continuous w) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x in hull T, w x * (MvPolynomial.eval x p * MvPolynomial.eval x q))
    (fun p p' q => by
      rw [← integral_add (int_on T (tri_cont hw _ _)) (int_on T (tri_cont hw _ _))]
      congr 1; ext x; rw [map_add]; ring)
    (fun c p q => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; ext x; rw [MvPolynomial.smul_eval]; ring)
    (fun p q q' => by
      rw [← integral_add (int_on T (tri_cont hw _ _)) (int_on T (tri_cont hw _ _))]
      congr 1; ext x; rw [map_add]; ring)
    (fun c p q => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; ext x; rw [MvPolynomial.smul_eval]; ring)

lemma coord_cont (i : Fin (d + 1)) : Continuous (T.coord i) :=
  (T.coord i).continuous_of_finiteDimensional

lemma bubble_cont (e : Edge d) : Continuous (bubble T e) :=
  (coord_cont T _).mul (coord_cont T _)

lemma bubble_nonneg (e : Edge d) : ∀ x ∈ hull T, 0 ≤ bubble T e x := by
  intro x hx
  rw [hull, T.convexHull_eq_nonneg_coord] at hx
  exact mul_nonneg (hx _) (hx _)

lemma bubble_pos (e : Edge d) : ∀ x ∈ interior (hull T), 0 < bubble T e x := by
  intro x hx
  rw [hull, T.interior_convexHull] at hx
  exact mul_pos (hx _) (hx _)

/-! ### The scalar estimate on one simplex -/

lemma ref_one (m : ℕ) (e : Edge d) : ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m →
    c * ∫ x in hull T, MvPolynomial.eval x p ^ 2 ≤ ∫ x in hull T, bubble T e x * MvPolynomial.eval x p ^ 2 := by
  let V := MvPolynomial.restrictTotalDegree (Fin d) ℝ m
  have hB : ∀ (w : (Fin d → ℝ) → ℝ) (hw : Continuous w) (v : V),
      (bil T w hw).compl₁₂ V.subtype V.subtype v v = ∫ x in hull T, w x * MvPolynomial.eval x (v : MvPolynomial _ ℝ) ^ 2 := by
    intro w hw v
    change ∫ x in hull T, _ = _
    congr 1; ext x; rw [sq]; rfl
  obtain ⟨c, hc, h⟩ := cmp ((bil T (fun _ => 1) continuous_const).compl₁₂ V.subtype V.subtype)
    ((bil T (bubble T e) (bubble_cont T e)).compl₁₂ V.subtype V.subtype) (by
      intro v hv
      rw [hB]
      have hcont : Continuous fun x => bubble T e x * MvPolynomial.eval x (v : MvPolynomial _ ℝ) ^ 2 :=
        (bubble_cont T e).mul ((MvPolynomial.continuous_eval _).pow 2)
      have hn : ∀ x ∈ hull T, 0 ≤ bubble T e x * MvPolynomial.eval x (v : MvPolynomial _ ℝ) ^ 2 :=
        fun x hx => mul_nonneg (bubble_nonneg T e x hx) (sq_nonneg _)
      refine lt_of_le_of_ne (setIntegral_nonneg (hull_compact T).measurableSet hn) fun h0 => hv ?_
      refine Subtype.ext (poly_zero T _ fun x hx => ?_)
      have h2 := zero_of_int T hcont hn h0.symm x hx
      simpa [(bubble_pos T e x hx).ne'] using h2)
  refine ⟨c, hc, fun p hp => ?_⟩
  have := h ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩
  rw [hB, hB] at this
  simpa using this

lemma low_all {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  have h0 : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, by positivity, fun i => ?_⟩
  rw [inv_le_comm₀ (by positivity) (hf i)]
  have : (f i)⁻¹ ≤ ∑ i, (f i)⁻¹ := Finset.single_le_sum (f := fun i => (f i)⁻¹) (fun i _ => (inv_pos.2 (hf i)).le) (Finset.mem_univ i)
  linarith

lemma ref_all (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (e : Edge d) (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ m →
    c * ∫ x in hull T, MvPolynomial.eval x p ^ 2 ≤ ∫ x in hull T, bubble T e x * MvPolynomial.eval x p ^ 2 := by
  choose f hf h using ref_one T m
  obtain ⟨c, hc, hcf⟩ := low_all f hf
  exact ⟨c, hc, fun e p hp => (mul_le_mul_of_nonneg_right (hcf e) (integral_nonneg fun x => sq_nonneg _)).trans (h e p hp)⟩

/-! ### Transfer to another simplex -/

/-- The linear part of the affine map taking the simplex `T` to the simplex `T'`. -/
noncomputable def lin (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of fun p q => ∑ i, T' i p * grad T i q))

/-- The affine map taking the simplex `T` to the simplex `T'`. -/
noncomputable def aff (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (x : Fin d → ℝ) : Fin d → ℝ :=
  lin T T' x + ∑ i, T.coord i 0 • T' i

lemma lin_apply (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (x : Fin d → ℝ) (p : Fin d) :
    lin T T' x p = ∑ q, (∑ i, T' i p * grad T i q) * x q := rfl

lemma aff_eq (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    aff T T' x = ∑ i, T.coord i x • T' i := by
  ext p
  rw [aff, Pi.add_apply, lin_apply, Finset.sum_apply, Finset.sum_apply]
  have h : ∀ i, T.coord i x = ∑ q, grad T i q * x q + T.coord i 0 := fun i => by
    have := grad_dot T i x 0
    rw [sub_zero] at this; linarith
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [h, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring

lemma coord_aff (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (x : Fin d → ℝ) (i : Fin (d + 1)) :
    T'.coord i (aff T T' x) = T.coord i x := by
  have h1 : Finset.univ.sum (fun i => T.coord i x) = 1 := T.sum_coord_apply_eq_one x
  have h2 := T'.coord_apply_combination_of_mem (Finset.mem_univ i) h1
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ h1, ← aff_eq] at h2

lemma image_aff (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) : aff T T' '' hull T = hull T' := by
  rw [hull, hull, T.convexHull_eq_nonneg_coord, T'.convexHull_eq_nonneg_coord]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [coord_aff]; exact hx i
  · intro hy
    have h : aff T T' (aff T' T y) = y := T'.ext_elem fun i => by rw [coord_aff, coord_aff]
    exact ⟨_, fun i => by rw [coord_aff]; exact hy i, h⟩

lemma inj_aff (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) : Function.Injective (aff T T') := fun x y h =>
  T.ext_elem fun i => by rw [← coord_aff T T', ← coord_aff T T', h]

lemma cov (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    ∫ y in hull T', g y = |(lin T T').det| * ∫ x in hull T, g (aff T T' x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (hull_compact T).measurableSet
    (f := aff T T') (f' := fun _ => lin T T') (fun x _ => ((lin T T').hasFDerivAt.add_const _).hasFDerivWithinAt)
    (inj_aff T T').injOn g
  rw [← image_aff T T', h, ← integral_const_mul]
  rfl

/-- Polynomials stay polynomials of the same degree under the affine map. -/
lemma pull (T' : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (p : MvPolynomial (Fin d) ℝ) :
    ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ p.totalDegree ∧
      ∀ x, MvPolynomial.eval x q = MvPolynomial.eval (aff T T' x) p := by
  let F : Fin d → MvPolynomial (Fin d) ℝ := fun r =>
    ∑ q, MvPolynomial.C (∑ i, T' i r * grad T i q) * MvPolynomial.X q + MvPolynomial.C ((∑ i, T.coord i 0 • T' i) r)
  have hF : ∀ r, (F r).totalDegree ≤ 1 := by
    intro r
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one))
    refine MvPolynomial.totalDegree_finsetSum_le fun q _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨MvPolynomial.aeval F p, ?_, fun x => ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs => (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (algebraMap ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial.coeff s p)).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    rw [h1, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hs))
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun r _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc s r * (F r).totalDegree ≤ s r * 1 := Nat.mul_le_mul_left _ (hF r)
      _ = s r := mul_one _
  · have h1 : (fun r => MvPolynomial.eval x (F r)) = aff T T' x := by
      ext r
      simp only [F, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl
    rw [← h1]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

/-- The scalar estimate with one constant for all simplices. -/
lemma uniform (d m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (T : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (e : Edge d)
    (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ m →
    c * ∫ x in hull T, MvPolynomial.eval x p ^ 2 ≤ ∫ x in hull T, bubble T e x * MvPolynomial.eval x p ^ 2 := by
  by_cases hne : Nonempty (AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
  · obtain ⟨T₀⟩ := hne
    obtain ⟨c, hc, h⟩ := ref_all T₀ m
    refine ⟨c, hc, fun T e p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := pull T₀ T p
    have h1 := h e q (hq.trans hp)
    rw [cov T₀ T, cov T₀ T]
    have h2 : ∀ x, bubble T e (aff T₀ T x) = bubble T₀ e x := fun x => by
      rw [bubble, coord_aff, coord_aff, bubble]
    simp only [h2, ← hpq]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · exact ⟨1, one_pos, fun T => absurd ⟨T⟩ hne⟩

/-! ### The pointwise estimate -/

lemma cs (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    (∑ p, ∑ q, u p * v q * A p q) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) * ∑ p, ∑ q, A p q ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) (fun x => u x.1 * v x.2)
    (fun x => A x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

lemma hull_coord {x : Fin d → ℝ} (hx : x ∈ hull T) (i : Fin (d + 1)) : 0 ≤ T.coord i x ∧ T.coord i x ≤ 1 := by
  rw [hull, T.convexHull_eq_nonneg_coord] at hx
  refine ⟨hx i, ?_⟩
  rw [← T.sum_coord_apply_eq_one x]
  exact Finset.single_le_sum (f := fun i => T.coord i x) (fun i _ => hx i) (Finset.mem_univ i)

lemma grad_le {x : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ y, (y - x) ⬝ᵥ (y - x) ≤ ρ ^ 2 → y ∈ hull T)
    (i : Fin (d + 1)) : ρ ^ 2 * (grad T i ⬝ᵥ grad T i) ≤ 1 := by
  set G := grad T i ⬝ᵥ grad T i with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rcases hG0.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hs : 0 < √G := Real.sqrt_pos.2 h0
  have hs2 : √G * √G = G := Real.mul_self_sqrt hG0
  have hy : ((x + (ρ / √G) • grad T i) - x) ⬝ᵥ ((x + (ρ / √G) • grad T i) - x) = ρ ^ 2 := by
    rw [add_sub_cancel_left, smul_dotProduct, dotProduct_smul, ← hG, smul_eq_mul, smul_eq_mul]
    field_simp
    rw [sq, hs2]
  have h1 := hull_coord T (h _ hy.le) i
  have h2 := hull_coord T (h x (by simp; positivity)) i
  have h3 := grad_dot T i (x + (ρ / √G) • grad T i) x
  have h4 : ∑ k, grad T i k * ((x + (ρ / √G) • grad T i) - x) k = ρ * √G := by
    rw [add_sub_cancel_left]
    change grad T i ⬝ᵥ ((ρ / √G) • grad T i) = _
    rw [dotProduct_smul, ← hG, smul_eq_mul]
    nth_rewrite 2 [← hs2]
    field_simp
  rw [h4] at h3
  have h5 : ρ * √G ≤ 1 := by linarith [h1.2, h2.1]
  calc ρ ^ 2 * G = (ρ * √G) ^ 2 := by rw [mul_pow, sq (√G), hs2]
    _ ≤ 1 := pow_le_one₀ (by positivity) h5

lemma tangent_unit (e : Edge d) : tangent T e ⬝ᵥ tangent T e = 1 := by
  have h := dot_pos T e
  rw [tangent, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hs := Real.mul_self_sqrt h.le
  have hs0 := Real.sqrt_pos.2 h
  nth_rewrite 3 [← hs]
  field_simp

/-- The edge components control a symmetric matrix, by shape regularity only. -/
lemma control {κ : ℝ} (hT : ShapeRegular κ T) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    ∑ p, ∑ q, A p q ^ 2 ≤ ((d : ℝ) + 1) ^ 4 * κ ^ 4 * ∑ e : Edge d, (tangent T e ⬝ᵥ A *ᵥ tangent T e) ^ 2 := by
  obtain ⟨x, ρ, hρ, hball, hedge⟩ := hT
  set N := ∑ p, ∑ q, A p q ^ 2 with hN
  set Q := ∑ e : Edge d, (tangent T e ⬝ᵥ A *ᵥ tangent T e) ^ 2 with hQ
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun e _ => sq_nonneg _
  let H := grad T * A * (grad T)ᵀ
  let D : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j => (T i - T j) ⬝ᵥ A *ᵥ (T i - T j)
  have hH : ∀ i j, H i j = ∑ p, ∑ q, grad T i p * grad T j q * A p q := by
    intro i j
    simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hHb : ∀ i j, ρ ^ 4 * H i j ^ 2 ≤ N := by
    intro i j
    have h1 := cs A (grad T i) (grad T j)
    rw [← hH] at h1
    have h2 := grad_le T hρ hball i
    have h3 := grad_le T hρ hball j
    have h4 : 0 ≤ grad T i ⬝ᵥ grad T i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have h5 : 0 ≤ grad T j ⬝ᵥ grad T j := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    calc ρ ^ 4 * H i j ^ 2 ≤ ρ ^ 4 * ((grad T i ⬝ᵥ grad T i) * (grad T j ⬝ᵥ grad T j) * N) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ρ ^ 2 * (grad T i ⬝ᵥ grad T i)) * (ρ ^ 2 * (grad T j ⬝ᵥ grad T j)) * N := by ring
      _ ≤ 1 * 1 * N := by gcongr
      _ = N := by ring
  have hlt : ∀ e : Edge d, D e.1.1 e.1.2 ^ 2 ≤ (κ * ρ) ^ 4 * Q := by
    intro e
    have h0 := dot_pos T e
    set w := (T e.1.1 - T e.1.2) ⬝ᵥ (T e.1.1 - T e.1.2) with hw
    have hs := Real.mul_self_sqrt h0.le
    have hs0 : 0 < √w := Real.sqrt_pos.2 h0
    have h1 : D e.1.1 e.1.2 = √w ^ 2 * (tangent T e ⬝ᵥ A *ᵥ tangent T e) := by
      have h2 : T e.1.1 - T e.1.2 = √w • tangent T e := by
        rw [tangent, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
      change (T e.1.1 - T e.1.2) ⬝ᵥ A *ᵥ (T e.1.1 - T e.1.2) = _
      rw [h2, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h3 : (tangent T e ⬝ᵥ A *ᵥ tangent T e) ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun e => (tangent T e ⬝ᵥ A *ᵥ tangent T e) ^ 2) (fun e _ => sq_nonneg _) (Finset.mem_univ e)
    have h4 : √w ^ 4 ≤ (κ * ρ) ^ 4 := pow_le_pow_left₀ hs0.le (hedge _ _) 4
    rw [h1]
    calc _ = √w ^ 4 * (tangent T e ⬝ᵥ A *ᵥ tangent T e) ^ 2 := by ring
      _ ≤ _ := mul_le_mul h4 h3 (sq_nonneg _) (by positivity)
  have hD : ∀ i j, D i j ^ 2 ≤ (κ * ρ) ^ 4 * Q := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hlt ⟨(i, j), h⟩
    · subst h
      have : D i i = 0 := by simp [D]
      rw [this]; simp; positivity
    · have h1 : D i j = D j i := by
        change (T i - T j) ⬝ᵥ A *ᵥ (T i - T j) = (T j - T i) ⬝ᵥ A *ᵥ (T j - T i)
        rw [← neg_sub (T j) (T i), mulVec_neg, neg_dotProduct_neg]
      rw [h1]; exact hlt ⟨(j, i), h⟩
  have hexp : ∑ i, ∑ j, H i j * D i j = -2 * N := by
    have h1 : ∀ i j, H i j * D i j = ∑ p, ∑ q, A p q * (H i j * ((T i - T j) p * (T i - T j) q)) := by
      intro i j
      simp only [D, quad_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    calc ∑ i, ∑ j, H i j * D i j
        = ∑ p, ∑ q, A p q * ∑ i, ∑ j, H i j * ((T i - T j) p * (T i - T j) q) := by
          simp only [h1, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      _ = ∑ p, ∑ q, A p q * (-2 * A p q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [expand T A hA p q]
      _ = -2 * N := by
          simp only [hN, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hterm : ∀ i j, (H i j * D i j) ^ 2 ≤ κ ^ 4 * (N * Q) := by
    intro i j
    have h1 := hHb i j
    have h2 := hD i j
    have h3 : ρ ^ 4 * (H i j * D i j) ^ 2 ≤ ρ ^ 4 * (κ ^ 4 * (N * Q)) := by
      calc _ = (ρ ^ 4 * H i j ^ 2) * D i j ^ 2 := by ring
        _ ≤ N * ((κ * ρ) ^ 4 * Q) := mul_le_mul h1 h2 (sq_nonneg _) hN0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hsq : (∑ i, ∑ j, H i j * D i j) ^ 2 ≤ ((d : ℝ) + 1) ^ 4 * (κ ^ 4 * (N * Q)) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))))
      (f := fun x => H x.1 x.2 * D x.1 x.2)
    rw [Fintype.sum_prod_type] at h1
    refine h1.trans ?_
    have h2 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1)))
      (fun x => (H x.1 x.2 * D x.1 x.2) ^ 2) _ fun x _ => hterm x.1 x.2
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    simp; ring
  rw [hexp] at hsq
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

lemma shape_exists : ∃ κ : ℝ, ShapeRegular κ T := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior _ T.centroid_mem_interior_convexHull
  set x0 := Finset.univ.centroid ℝ T
  set S := ∑ i, ∑ j, √((T i - T j) ⬝ᵥ (T i - T j)) with hS
  refine ⟨S / (ε / 2), x0, ε / 2, by positivity, fun y hy => interior_subset (hb ?_), fun i j => ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).2 fun k => ?_) (by linarith)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine le_trans ?_ hy
    rw [sq]
    exact Finset.single_le_sum (f := fun k => (y - x0) k * (y - x0) k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
  · rw [div_mul_cancel₀ _ (by positivity)]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, √((T i - T j) ⬝ᵥ (T i - T j)))
      (fun i _ => Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => √((T i - T j) ⬝ᵥ (T i - T j))) (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ j)

/-- The tangential component as a polynomial. -/
lemma tang (e : Edge d) {m : ℕ} (E : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℝ))
    (hd : ∀ i j, (E i j).totalDegree ≤ m) : ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ m ∧
      ∀ x, MvPolynomial.eval x p = tangent T e ⬝ᵥ value E x *ᵥ tangent T e := by
  refine ⟨∑ p, ∑ q, MvPolynomial.C (tangent T e p * tangent T e q) * E p q, ?_, fun x => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p _ => MvPolynomial.totalDegree_finsetSum_le fun q _ =>
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hd p q
  · rw [quad_eq]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    rfl

end EdgeTensor

open EdgeTensor MeasureTheory Matrix OMA.S_arxiv_2608_22730_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730_c2.main := by
  intro d
  refine ⟨fun T => ⟨linInd T, span_eq T⟩, fun m κ => ?_, shape_exists⟩
  obtain ⟨c, hc, hu⟩ := uniform d m
  refine ⟨c / (((d : ℝ) + 1) ^ 4 * κ ^ 4 + 1), Fintype.card (Edge d) + 1, by positivity, by positivity, fun T hT E hE hd => ?_⟩
  set K := ((d : ℝ) + 1) ^ 4 * κ ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hm : MeasurableSet (hull T) := (hull_compact T).measurableSet
  have hcN : Continuous fun x => ∑ i, ∑ j, value E x i j ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval (E i j)).pow 2
  have hct : ∀ e, Continuous fun x => (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 := fun e => by
    obtain ⟨p, -, hp⟩ := tang T e E hd
    simp_rw [← hp]; exact (MvPolynomial.continuous_eval _).pow 2
  have hsymm : ∀ x, (value E x).IsSymm := fun x => by
    ext i j
    have := congrFun (congrFun hE.eq i) j
    rw [Matrix.transpose_apply] at this
    change MvPolynomial.eval x (E j i) = MvPolynomial.eval x (E i j)
    rw [this]
  have hI0 : ∀ e, 0 ≤ ∫ x in hull T, (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 :=
    fun e => integral_nonneg fun x => sq_nonneg _
  constructor
  · have h1 : ∫ x in hull T, ∑ i, ∑ j, value E x i j ^ 2 ≤
        K * ∑ e : Edge d, ∫ x in hull T, (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 := by
      rw [← integral_finsetSum _ fun e _ => int_on T (hct e), ← integral_const_mul]
      exact integral_mono (int_on T hcN) (int_on T (continuous_const.mul (continuous_finsetSum _ fun e _ => hct e)))
        fun x => control T hT _ (hsymm x)
    have h2 : c * ∑ e : Edge d, ∫ x in hull T, (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 ≤
        ∑ e : Edge d, ∫ x in hull T, bubble T e x * (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      obtain ⟨p, hp1, hp⟩ := tang T e E hd
      have := hu T e p hp1
      simpa only [hp] using this
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hc.le
    have : 0 ≤ ∑ e : Edge d, ∫ x in hull T, (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 :=
      Finset.sum_nonneg fun e _ => hI0 e
    linarith
  · have hN0 : 0 ≤ ∫ x in hull T, ∑ i, ∑ j, value E x i j ^ 2 :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 : ∀ e : Edge d, ∫ x in hull T, bubble T e x * (tangent T e ⬝ᵥ value E x *ᵥ tangent T e) ^ 2 ≤
        ∫ x in hull T, ∑ i, ∑ j, value E x i j ^ 2 := by
      intro e
      refine setIntegral_mono_on (int_on T ((bubble_cont T e).mul (hct e))) (int_on T hcN) hm fun x hx => ?_
      have h2 := cs (value E x) (tangent T e) (tangent T e)
      rw [tangent_unit, one_mul, one_mul, ← quad_eq] at h2
      have h3 : bubble T e x ≤ 1 :=
        mul_le_one₀ (hull_coord T hx _).2 (hull_coord T hx _).1 (hull_coord T hx _).2
      exact (mul_le_of_le_one_left (sq_nonneg _) h3).trans h2
    refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => h1 e).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by linarith) hN0
