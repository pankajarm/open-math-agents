import OMAStatements.S_mo_311595_c2
import Mathlib
open Matrix
open scoped Pointwise
namespace W311595
open OMA.S_mo_311595_c2

abbrev Mt (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

instance : LocallyConvexSpace ℝ (Mt n) := inferInstanceAs (LocallyConvexSpace ℝ (Fin n → Fin n → ℝ))

lemma psd_iff (X : Mt n) : X.PosSemidef ↔ Xᵀ = X ∧ ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (X *ᵥ v) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]

lemma isClosed_psd : IsClosed {X : Mt n | X.PosSemidef} := by
  have : {X : Mt n | X.PosSemidef} = {X | Xᵀ = X} ∩ ⋂ v : Fin n → ℝ, {X | 0 ≤ v ⬝ᵥ (X *ᵥ v)} := by
    ext X; simp [psd_iff]
  rw [this]
  refine IsClosed.inter (isClosed_eq (continuous_id.matrix_transpose) continuous_id)
    (isClosed_iInter fun v => ?_)
  exact isClosed_le continuous_const
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

lemma psd_offdiag {X : Mt n} (hX : X.PosSemidef) (i j : Fin n) : |X i j| ≤ (X i i + X j j) / 2 := by
  have hs : X j i = X i j := by
    have := congrFun (congrFun ((psd_iff X).1 hX).1 i) j
    simpa [transpose_apply] using this
  have hN := hX.submatrix ![i, j]
  have h1 := ((psd_iff _).1 (by simpa using hN)).2
  have a := h1 ![1, 1]
  have b := h1 ![1, -1]
  simp [dotProduct, mulVec, Fin.sum_univ_two, hs] at a b
  rw [abs_le]; constructor <;> linarith

def Cc (n : ℕ) : Set (Mt n) := {X | X.PosSemidef ∧ ((1 / 2 : ℝ) • (1 : Mt n) - X).PosSemidef}

lemma Cc_entry (X : Mt n) (h1 : X.PosSemidef) (h2 : ((1 / 2 : ℝ) • (1 : Mt n) - X).PosSemidef)
    (i j : Fin n) : X i j ∈ Set.Icc (-1:ℝ) 1 := by
  have := psd_offdiag h1 i j
  have a := h2.diag_nonneg (i := i)
  have b := h2.diag_nonneg (i := j)
  have a' : ((1 / 2 : ℝ) • (1 : Mt n) - X) i i = 1 / 2 - X i i := by
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have b' : ((1 / 2 : ℝ) • (1 : Mt n) - X) j j = 1 / 2 - X j j := by
    simp [Matrix.sub_apply, Matrix.smul_apply]
  rw [a'] at a; rw [b'] at b
  rw [Set.mem_Icc, ← abs_le]; linarith

lemma Cc_compact : IsCompact (Cc n) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-1:ℝ) 1 : Set (Mt n)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · exact IsClosed.inter isClosed_psd
      (isClosed_psd.preimage (continuous_const.sub continuous_id))
  · rintro X ⟨h1, h2⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    intro i j
    exact Cc_entry X h1 h2 i j

lemma convex_psd : Convex ℝ {X : Mt n | X.PosSemidef} := by
  intro x hx y hy a b ha hb _
  exact (hx.smul ha).add (hy.smul hb)

lemma Cc_convex : Convex ℝ (Cc n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  have e : (1 / 2 : ℝ) • (1 : Mt n) - (a • x + b • y)
      = a • ((1 / 2 : ℝ) • (1 : Mt n) - x) + b • ((1 / 2 : ℝ) • (1 : Mt n) - y) := by
    have : b = 1 - a := by linarith
    subst this; module
  rw [e]
  exact (hx.2.smul ha).add (hy.2.smul hb)

noncomputable def Tl (A : Mt n) : Mt n →ₗ[ℝ] Mt n := LinearMap.mulLeft ℝ A + LinearMap.mulRight ℝ Aᵀ

noncomputable def Ll (A : Mt n) : Mt n →ₗ[ℝ] Mt n × ℝ :=
  (Tl A).prod ((traceLinearMap (Fin n) ℝ ℝ).comp (Tl A))

lemma Ll_apply (A X : Mt n) : Ll A X = (A * X + X * Aᵀ, (A * X + X * Aᵀ).trace) := by
  simp [Ll, Tl]

lemma exists_le (A : Mt n) (hA : A.trace = -1) :
    ∃ X ∈ Cc n, (-(A * X + X * Aᵀ)).PosSemidef ∧ (A * X + X * Aᵀ).trace ≤ -1 := by
  by_contra hne
  push Not at hne
  set t : Set (Mt n × ℝ) := Ll A '' Cc n + ({P : Mt n | P.PosSemidef} ×ˢ Set.Ici (0:ℝ)) with ht
  have hconv : Convex ℝ t := (Cc_convex.linear_image (Ll A)).add (convex_psd.prod (convex_Ici 0))
  have hclosed : IsClosed t :=
    IsClosed.add_left_of_isCompact (isClosed_psd.prod isClosed_Ici)
      (Cc_compact.image (Ll A).continuous_of_finiteDimensional)
  have hnot : ((0 : Mt n), (-1 : ℝ)) ∉ t := by
    rintro ⟨_, ⟨X, hX, rfl⟩, ⟨P, s⟩, ⟨hP, hs⟩, heq⟩
    rw [Ll_apply] at heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [Prod.mk_add_mk] at h1 h2
    have e : -(A * X + X * Aᵀ) = P := neg_eq_of_add_eq_zero_right h1
    have hs' : (0:ℝ) ≤ s := hs
    have := hne X hX (by rw [e]; exact hP)
    linarith
  obtain ⟨f, u, hfx, hb⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  have hmem : ∀ X ∈ Cc n, ∀ P : Mt n, P.PosSemidef → ∀ s : ℝ, 0 ≤ s →
      u < f (A * X + X * Aᵀ + P, (A * X + X * Aᵀ).trace + s) := by
    intro X hX P hP s hs
    have := hb _ (Set.add_mem_add ⟨X, hX, rfl⟩ (Set.mk_mem_prod hP hs))
    rwa [Ll_apply] at this
  have hf : ∀ (P : Mt n) (s : ℝ), f (P, s) = f (P, 0) + s * f (0, 1) := by
    intro P s
    have : ((P, s) : Mt n × ℝ) = (P, 0) + s • ((0 : Mt n), (1 : ℝ)) := by
      refine Prod.ext (by simp) (by simp)
    rw [this, map_add, map_smul, smul_eq_mul]
  have hf0 : f ((0 : Mt n), (0 : ℝ)) = 0 := by
    rw [show ((0 : Mt n), (0 : ℝ)) = 0 from rfl, map_zero]
  have hzero : (0 : Mt n) ∈ Cc n :=
    ⟨PosSemidef.zero, by simpa using (PosSemidef.one (n := Fin n) (R := ℝ)).smul (by norm_num : (0:ℝ) ≤ 1 / 2)⟩
  have h0 : u < 0 := by
    have := hmem 0 hzero 0 PosSemidef.zero 0 le_rfl
    simpa [hf0] using this
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = f (0, 1) := ⟨_, rfl⟩
  have hβ : 0 < β := by
    have := hf 0 (-1)
    rw [this] at hfx
    simp at hfx
    rw [hf0] at hfx
    rw [hβdef]; linarith
  have hv : ∀ P : Mt n, P.PosSemidef → 0 ≤ f (P, 0) := by
    intro P hP
    by_contra neg
    push Not at neg
    have hc : 0 < u / f (P, 0) := div_pos_of_neg_of_neg h0 neg
    have := hmem 0 hzero ((u / f (P, 0)) • P) (hP.smul hc.le) 0 le_rfl
    have key : f ((u / f (P, 0)) • P, 0) = (u / f (P, 0)) * f (P, 0) := by
      rw [show (((u / f (P, 0)) • P, (0:ℝ)) : Mt n × ℝ) = (u / f (P, 0)) • (P, 0) by simp [Prod.smul_mk],
        map_smul, smul_eq_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add, trace_zero] at this
    rw [key, div_mul_cancel₀ u (ne_of_lt neg)] at this
    exact lt_irrefl _ this
  let g : Mt n →ₗ[ℝ] ℝ := f.toLinearMap ∘ₗ LinearMap.inl ℝ (Mt n) ℝ
  have hg : ∀ P, g P = f (P, 0) := fun P => rfl
  have hrep : ∀ P : Mt n, g P = ∑ i, ∑ j, P i j * g (single i j 1) := by
    intro P
    conv_lhs => rw [matrix_eq_sum_single P]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (P i j) = P i j • single i j (1:ℝ) by
      rw [smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  obtain ⟨Wm, hWm⟩ : ∃ Wm : Mt n, ∀ i j, Wm i j = g (single i j 1) := ⟨of fun i j => g (single i j 1), fun i j => rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : Mt n, Y = (1 / 2 : ℝ) • (Wm + Wmᵀ) := ⟨_, rfl⟩
  have hYsym : Yᵀ = Y := by rw [hYdef]; simp [transpose_add, add_comm]
  have hgY : ∀ P : Mt n, Pᵀ = P → g P = (P * Y).trace := by
    intro P hP
    have e1 : (P * Wmᵀ).trace = g P := by
      rw [hrep]; simp [trace, mul_apply, hWm]
    have e2 : (P * Wm).trace = (P * Wmᵀ).trace := by
      rw [← trace_transpose, transpose_mul, hP, trace_mul_comm]
    rw [hYdef]
    simp only [Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, smul_eq_mul]
    rw [e2, e1]; ring
  have hYpsd : Y.PosSemidef := by
    rw [psd_iff]
    refine ⟨hYsym, fun x => ?_⟩
    have hP : (vecMulVec x x).PosSemidef := by simpa using posSemidef_vecMulVec_self_star x
    have h1 := hv _ hP
    rw [← hg, hgY _ ((psd_iff _).1 hP).1] at h1
    have : (vecMulVec x x * Y).trace = x ⬝ᵥ (Y *ᵥ x) := by
      rw [trace_mul_comm]
      simp [trace, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
    rw [← this]; exact h1
  obtain ⟨V, hVdef⟩ : ∃ V : Mt n, V = Y + β • (1 : Mt n) := ⟨_, rfl⟩
  have hVpd : V.PosDef := by
    rw [hVdef]; exact Matrix.PosDef.posSemidef_add hYpsd (PosDef.one.smul hβ)
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det _).1 hVpd.isUnit
  have hY' : Y = V - β • (1 : Mt n) := by rw [hVdef]; simp
  have hXmem : (β / 2) • V⁻¹ ∈ Cc n := by
    refine ⟨hVpd.inv.posSemidef.smul (by positivity), ?_⟩
    have hYV : (Y * V).PosSemidef := by
      have h1 := posSemidef_conjTranspose_mul_self Y
      rw [conjTranspose_eq_transpose_of_trivial, hYsym] at h1
      have := h1.add (hYpsd.smul hβ.le)
      convert this using 1
      rw [hVdef]; simp [Matrix.mul_add]
    have hc := hYV.conjTranspose_mul_mul_same V⁻¹
    rw [hVpd.isHermitian.inv.eq] at hc
    have e : V⁻¹ * (Y * V) * V⁻¹ = 1 - β • V⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one, hY',
        Matrix.mul_sub, nonsing_inv_mul _ hdet, Matrix.mul_smul, Matrix.mul_one]
    rw [e] at hc
    have e' : (1 / 2 : ℝ) • (1 : Mt n) - (β / 2) • V⁻¹ = (1 / 2 : ℝ) • (1 - β • V⁻¹) := by module
    rw [e']
    exact hc.smul (by norm_num)
  have hXs : (V⁻¹)ᵀ = V⁻¹ := by
    have := hVpd.isHermitian.inv.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hVY : ∀ Z : Mt n, (Z * V).trace = (Z * Y).trace + β * Z.trace := by
    intro Z
    rw [hVdef, Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  have hfin := hmem _ hXmem 0 PosSemidef.zero 0 le_rfl
  simp only [add_zero] at hfin
  rw [hf, ← hg, hgY, ← hβdef] at hfin
  · have e : (A * (β / 2) • V⁻¹ + (β / 2) • V⁻¹ * Aᵀ) = (β / 2) • (A * V⁻¹ + V⁻¹ * Aᵀ) := by
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_add]
    have t1 : (A * V⁻¹ * V).trace = -1 := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one, hA]
    have t2 : (V⁻¹ * Aᵀ * V).trace = -1 := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul, trace_transpose, hA]
    have t3 : ((A * V⁻¹ + V⁻¹ * Aᵀ) * Y).trace + (A * V⁻¹ + V⁻¹ * Aᵀ).trace * β = -2 := by
      have : ((A * V⁻¹ + V⁻¹ * Aᵀ) * V).trace = -2 := by
        rw [Matrix.add_mul, trace_add, t1, t2]; norm_num
      rw [hVY] at this
      linarith
    rw [e, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at hfin
    have hfx' := hfx
    rw [hf 0 (-1)] at hfx'
    simp at hfx'
    rw [← hβdef, hf0] at hfx'
    have e3 : β / 2 * ((A * V⁻¹ + V⁻¹ * Aᵀ) * Y).trace + β / 2 * (A * V⁻¹ + V⁻¹ * Aᵀ).trace * β
        = β / 2 * (((A * V⁻¹ + V⁻¹ * Aᵀ) * Y).trace + (A * V⁻¹ + V⁻¹ * Aᵀ).trace * β) := by ring
    rw [e3, t3] at hfin
    linarith
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_smul, hXs]
    abel

/-- PART 2 (attainment): needs only `trace A = -1`. -/
theorem attain (A : Mt n) (hA : A.trace = -1) :
    ∃ X : Mt n, Feasible A X ∧ (A * X).trace = -1 / 2 := by
  obtain ⟨X0, ⟨hX1, hX2⟩, hM, htr⟩ := exists_le A hA
  have hsym : X0ᵀ = X0 := ((psd_iff _).1 hX1).1
  have e : (A * X0 + X0 * Aᵀ).trace = 2 * (A * X0).trace := by
    have : (X0 * Aᵀ).trace = (A * X0).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose, hsym]
    rw [trace_add, this]; ring
  have hτ : (A * X0).trace ≤ -1 / 2 := by linarith
  have hτ0 : (A * X0).trace < 0 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (-1 / 2) / (A * X0).trace := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg_of_nonpos (by norm_num) hτ0.le
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one_of_neg hτ0]; exact hτ
  refine ⟨c • X0, ⟨hX1.smul hc0, ?_, ?_⟩, ?_⟩
  · have : -(A * c • X0 + c • X0 * Aᵀ) = c • (-(A * X0 + X0 * Aᵀ)) := by
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [this]; exact hM.smul hc0
  · have : (1 / 2 : ℝ) • (1 : Mt n) - c • X0
        = c • ((1 / 2 : ℝ) • (1 : Mt n) - X0) + (1 - c) • ((1 / 2 : ℝ) • (1 : Mt n)) := by module
    rw [this]
    exact (hX2.smul hc0).add ((PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1 / 2)).smul (by linarith))
  · rw [Matrix.mul_smul, trace_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hτ0.ne]

lemma msum_re_nonpos (s : Multiset ℂ) (h : ∀ μ ∈ s, μ.re ≤ 0) : s.sum.re ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ))
    linarith

/-- Lemma R: trace of `Aᵀ` on an `Aᵀ`-invariant range of an idempotent is `≤ 0`. -/
lemma trace_proj_nonpos (A P : Mt n) (hH : IsHurwitz A) (hP : P * P = P)
    (hinv : P * Aᵀ * P = Aᵀ * P) : (Aᵀ * P).trace ≤ 0 := by
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hmap : ∀ M N : Mt n, (M * N).map φ = M.map φ * N.map φ := fun M N => Matrix.map_mul
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Matrix (Fin n) (Fin n) ℂ, Bc = (Aᵀ * P).map φ := ⟨_, rfl⟩
  have htr : (((Aᵀ * P).trace : ℝ) : ℂ) = Bc.charpoly.roots.sum := by
    rw [← trace_eq_sum_roots_charpoly, hBc]
    simp [trace, φ]
  have hroot : ∀ μ ∈ Bc.charpoly.roots, μ.re ≤ 0 := by
    intro μ hμ
    by_cases h0 : μ = 0
    · simp [h0]
    have hr : Bc.charpoly.IsRoot μ := (Polynomial.mem_roots (Bc.charpoly_monic.ne_zero)).1 hμ
    have hdet : (scalar (Fin n) μ - Bc).det = 0 := by
      rw [← eval_charpoly]; exact hr
    obtain ⟨w, hw0, hw⟩ := (exists_mulVec_eq_zero_iff).2 hdet
    have hBw : Bc *ᵥ w = μ • w := by
      rw [sub_mulVec] at hw
      have : (scalar (Fin n) μ) *ᵥ w = μ • w := by
        ext i; simp [scalar_apply, mulVec, dotProduct, diagonal_apply]
      rw [this] at hw
      exact (sub_eq_zero.1 hw).symm
    have hPB : P.map φ * Bc = Bc := by
      rw [hBc, ← hmap, ← Matrix.mul_assoc, hinv]
    have hBP : Bc = (Aᵀ).map φ * P.map φ := by rw [hBc, hmap]
    have hPw : P.map φ *ᵥ w = w := by
      have h1 : P.map φ *ᵥ (Bc *ᵥ w) = Bc *ᵥ w := by rw [mulVec_mulVec, hPB]
      rw [hBw, mulVec_smul] at h1
      exact smul_right_injective _ h0 h1
    have hAw : (Aᵀ).map φ *ᵥ w = μ • w := by
      rw [← hBw, hBP, ← mulVec_mulVec, hPw]
    have hdet2 : (scalar (Fin n) μ - (Aᵀ).map φ).det = 0 := by
      apply (exists_mulVec_eq_zero_iff).1
      refine ⟨w, hw0, ?_⟩
      rw [sub_mulVec, hAw]
      have : (scalar (Fin n) μ) *ᵥ w = μ • w := by
        ext i; simp [scalar_apply, mulVec, dotProduct, diagonal_apply]
      rw [this, sub_self]
    rw [← eval_charpoly, charpoly_map, charpoly_transpose] at hdet2
    exact (hH μ hdet2).le
  have := msum_re_nonpos _ hroot
  rw [← htr] at this
  simpa using this

lemma spec_psd (X : Mt n) (hX : X.PosSemidef) : ∃ (U : Mt n) (d : Fin n → ℝ),
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ X = U * diagonal d * Uᵀ ∧ ∀ i, 0 ≤ d i := by
  have hH := hX.isHermitian
  have hu := Unitary.mem_iff.1 hH.eigenvectorUnitary.2
  have h1 : ((hH.eigenvectorUnitary : Mt n))ᵀ * (hH.eigenvectorUnitary : Mt n) = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hu.1
  have h2 : (hH.eigenvectorUnitary : Mt n) * ((hH.eigenvectorUnitary : Mt n))ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hu.2
  have h3 : X = (hH.eigenvectorUnitary : Mt n) * diagonal hH.eigenvalues *
      ((hH.eigenvectorUnitary : Mt n))ᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  exact ⟨_, _, h1, h2, h3, fun i => hX.eigenvalues_nonneg i⟩

lemma exists_sq (M : Mt n) (hM : M.PosSemidef) : ∃ B : Mt n, M = Bᵀ * B := by
  obtain ⟨U, d, h1, h2, h3, hd⟩ := spec_psd M hM
  refine ⟨diagonal (fun i => Real.sqrt (d i)) * Uᵀ, ?_⟩
  rw [transpose_mul, transpose_transpose, diagonal_transpose, h3]
  have : diagonal (fun i => Real.sqrt (d i)) * diagonal (fun i => Real.sqrt (d i)) = diagonal d := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hd i)
  rw [← this]; simp only [Matrix.mul_assoc]

lemma trace_psd_mul (M G : Mt n) (hM : M.PosSemidef) (hG : G.PosSemidef) : 0 ≤ (M * G).trace := by
  obtain ⟨B, rfl⟩ := exists_sq M hM
  have h := (hG.mul_mul_conjTranspose_same B).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.mul_assoc, trace_mul_comm]; exact h

lemma psd_kill (M P : Mt n) (hM : M.PosSemidef) (h : Pᵀ * M * P = 0) : M * P = 0 := by
  obtain ⟨B, rfl⟩ := exists_sq M hM
  have h1 : ((B * P)ᴴ * (B * P)).trace = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]
    have : Pᵀ * Bᵀ * (B * P) = Pᵀ * (Bᵀ * B) * P := by simp only [Matrix.mul_assoc]
    rw [this, h, trace_zero]
  have h2 := trace_conjTranspose_mul_self_eq_zero_iff.1 h1
  rw [Matrix.mul_assoc, h2, Matrix.mul_zero]

/-- PART 1 (lower bound). -/
theorem lower (A : Mt n) (hH : IsHurwitz A) (hA : A.trace = -1) (X : Mt n) (hF : Feasible A X) :
    -1 / 2 ≤ (A * X).trace := by
  obtain ⟨hX, hM, hHX⟩ := hF
  obtain ⟨U, d, hU1, hU2, hXe, hd⟩ := spec_psd X hX
  have cm : ∀ a b : Fin n → ℝ, (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ)
      = U * diagonal (fun i => a i * b i) * Uᵀ := by
    intro a b
    have : U * diagonal a * Uᵀ * (U * diagonal b * Uᵀ) = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hU1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  have hd2 : ∀ i, d i ≤ 1 / 2 := by
    intro i
    have h := (hHX.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    rw [conjTranspose_eq_transpose_of_trivial] at h
    have e : Uᵀ * ((1 / 2 : ℝ) • (1 : Mt n) - X) * U = (1 / 2 : ℝ) • (1 : Mt n) - diagonal d := by
      rw [hXe, Matrix.mul_sub, Matrix.sub_mul]
      have e1 : Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
        simp only [Matrix.mul_assoc]
      rw [e1, hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
    rw [e] at h
    simp [Matrix.sub_apply, Matrix.smul_apply] at h
    linarith
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, p = fun i => if d i = 0 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℝ, q = fun i => if d i = 0 then 0 else (d i)⁻¹ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, g = fun i => q i / 2 - (1 - p i) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Mt n, Pm = U * diagonal p * Uᵀ := ⟨_, rfl⟩
  obtain ⟨Xp, hXp⟩ : ∃ Xp : Mt n, Xp = U * diagonal q * Uᵀ := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : Mt n, G = U * diagonal g * Uᵀ := ⟨_, rfl⟩
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    rw [hg, hq, hp]
    by_cases h0 : d i = 0
    · simp [h0]
    · simp only [h0, if_false]
      have hpos : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm h0)
      have : 2 ≤ (d i)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hpos]; have := hd2 i; linarith
      linarith
  have hGpsd : G.PosSemidef := by
    have := (PosSemidef.diagonal (n := Fin n) (R := ℝ) (d := g) (fun i => hg0 i)).mul_mul_conjTranspose_same U
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rw [hGdef]; exact this
  have hGs : Gᵀ = G := ((psd_iff G).1 hGpsd).1
  have hXs : Xᵀ = X := ((psd_iff X).1 hX).1
  have hPs : Pmᵀ = Pm := by
    rw [hPm]; simp [transpose_mul, Matrix.mul_assoc]
  have hPP : Pm * Pm = Pm := by
    have hpp : (fun i => p i * p i) = p := by
      funext i; simp only [hp]; by_cases h0 : d i = 0 <;> simp [h0]
    rw [hPm, cm, hpp]
  have hXP : X * Pm = 0 := by
    rw [hXe, hPm, cm]
    have : (fun i => d i * p i) = fun _ => 0 := by
      funext i; rw [hp]; by_cases h0 : d i = 0 <;> simp [h0]
    rw [this]; simp
  have hPX : Pm * X = 0 := by
    have := congrArg transpose hXP
    rwa [transpose_mul, hPs, hXs, transpose_zero] at this
  have hXpX : Xp * X = 1 - Pm := by
    rw [hXe, hXp, cm, hPm, eq_sub_iff_add_eq, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    have : (fun i => q i * d i + p i) = fun _ => 1 := by
      funext i; simp only [hp, hq]; by_cases h0 : d i = 0
      · simp [h0]
      · simp only [h0, if_false]; field_simp; ring
    rw [this]
    have : diagonal (fun _ : Fin n => (1:ℝ)) = 1 := diagonal_one
    rw [this, Matrix.mul_one, hU2]
  have hXG : X * G = (1 / 2 : ℝ) • (1 : Mt n) - X - (1 / 2 : ℝ) • Pm := by
    have e1 : X * G + X + (1 / 2 : ℝ) • Pm = U * diagonal (fun _ => (1 / 2 : ℝ)) * Uᵀ := by
      have e2 : X * G = U * diagonal (fun i => d i * g i) * Uᵀ := by rw [hXe, hGdef, cm]
      have e3 : (1 / 2 : ℝ) • Pm = U * diagonal (fun i => (1 / 2 : ℝ) * p i) * Uᵀ := by
        rw [hPm, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2
        ext i j; simp [diagonal_apply]
      rw [e2, e3, hXe]
      rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      congr 3; funext i; rw [hg, hq, hp]
      by_cases h0 : d i = 0
      · simp [h0]
      · simp only [h0, if_false]; field_simp; ring
    have e4 : U * diagonal (fun _ => (1 / 2 : ℝ)) * Uᵀ = (1 / 2 : ℝ) • (1 : Mt n) := by
      have : diagonal (fun _ : Fin n => (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (1 : Mt n) := by
        ext i j; simp [diagonal_apply, one_apply]
      rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2]
    rw [e4] at e1
    rw [← e1]; abel
  -- kernel invariance
  have hMP : (-(A * X + X * Aᵀ)) * Pm = 0 := by
    apply psd_kill _ _ hM
    rw [hPs, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
    have a1 : Pm * (A * X) * Pm = Pm * A * (X * Pm) := by simp only [Matrix.mul_assoc]
    have a2 : Pm * (X * Aᵀ) * Pm = (Pm * X) * Aᵀ * Pm := by simp only [Matrix.mul_assoc]
    rw [a1, a2, hXP, hPX]; simp
  have hXAP : X * (Aᵀ * Pm) = 0 := by
    rw [Matrix.neg_mul, neg_eq_zero, Matrix.add_mul] at hMP
    have a1 : A * X * Pm = 0 := by rw [Matrix.mul_assoc, hXP, Matrix.mul_zero]
    rw [a1, zero_add, Matrix.mul_assoc] at hMP
    exact hMP
  have hinv : Pm * Aᵀ * Pm = Aᵀ * Pm := by
    have : (1 - Pm) * (Aᵀ * Pm) = 0 := by
      rw [← hXpX, Matrix.mul_assoc, hXAP, Matrix.mul_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    rw [Matrix.mul_assoc]; exact this.symm
  have hR := trace_proj_nonpos A Pm hH hPP hinv
  have hAP : (A * Pm).trace = (Aᵀ * Pm).trace := by
    rw [← trace_transpose, transpose_mul, hPs, trace_mul_comm]
  have hneg := trace_psd_mul _ _ hM hGpsd
  have e5 : (X * Aᵀ * G).trace = (A * (X * G)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hGs, hXs,
      trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.neg_mul, trace_neg, Matrix.add_mul, trace_add, e5, Matrix.mul_assoc, hXG] at hneg
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul] at hneg
  rw [hA, hAP] at hneg
  linarith

end W311595

theorem OMA.solution : type_of% @OMA.S_mo_311595_c2.main :=
  fun n _ A hH hA => ⟨W311595.lower A hH hA, W311595.attain A hA⟩
