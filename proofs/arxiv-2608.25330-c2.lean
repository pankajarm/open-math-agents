import OMAStatements.S_arxiv_2608_25330_c2
import Mathlib

open Matrix OMA.S_arxiv_2608_25330_c2 Set Topology
open scoped ContDiff

namespace AffMax

variable {d : ℕ}

/-- The gradient of `g`. -/
def p (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 (fun k => -x k.succ)

/-- The diagonal of minus the Hessian of `g`. -/
def e : Fin (d + 1) → ℝ := Fin.cons 0 (fun _ => 1)

lemma g_smooth : ContDiff ℝ ∞ (g : (Fin (d + 1) → ℝ) → ℝ) := by
  unfold g; fun_prop

lemma open_Ω : IsOpen (Ω d) := isOpen_lt continuous_const g_smooth.continuous

lemma g_deriv (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : pd i g x = p x i := by
  have h : HasFDerivAt (g : (Fin (d + 1) → ℝ) → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0 -
        ∑ k : Fin d, x k.succ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) k.succ) x := by
    unfold g
    refine (hasFDerivAt_apply 0 x).sub (HasFDerivAt.fun_sum fun k _ => ?_)
    have := ((hasFDerivAt_apply (𝕜 := ℝ) k.succ x).pow 2).mul_const (2⁻¹ : ℝ)
    simp only [← div_eq_mul_inv] at this
    refine this.congr_fderiv ?_
    ext y; simp; ring
  unfold pd
  rw [h.fderiv]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [p]
  · simp [p, Pi.single_apply]

lemma p_deriv (x : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) :
    DifferentiableAt ℝ (fun y => p y j) x ∧
    pd i (fun y => p y j) x = -(diagonal (e : Fin (d + 1) → ℝ) i j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [p, Fin.cons_zero, pd]
    refine ⟨by fun_prop, ?_⟩
    by_cases h : i = 0 <;> simp [diagonal_apply, h, e]
  · have h : HasFDerivAt (fun y : Fin (d + 1) → ℝ => -y k.succ)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) k.succ) x :=
      (hasFDerivAt_apply k.succ x).neg
    simp only [p, Fin.cons_succ, pd]
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    by_cases hi : i = k.succ
    · subst hi; simp [e]
    · simp [diagonal_apply, hi, Pi.single_apply, Ne.symm hi]

lemma pow_deriv (c r : ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ Ω d) :
    HasFDerivAt (fun y => c * g y ^ r) ((c * (r * g x ^ (r - 1))) • fderiv ℝ g x) x := by
  have h := ((g_smooth (d := d)).differentiable (by simp) x).hasFDerivAt
  have := (h.rpow_const (p := r) (Or.inl (ne_of_gt hx))).const_mul c
  exact this.congr_fderiv (by rw [smul_smul])

/-- The Hessian of `c g^r`. -/
lemma hess_pow (c r : ℝ) {F : (Fin (d + 1) → ℝ) → ℝ} (hF : ∀ y ∈ Ω d, F y = c * g y ^ r)
    {x : Fin (d + 1) → ℝ} (hx : x ∈ Ω d) :
    hess F x = (c * r * g x ^ (r - 2)) • ((r - 1) • vecMulVec (p x) (p x) - g x • diagonal e) := by
  ext i j
  have h1 : ∀ y ∈ Ω d, pd j F y = (c * r * g y ^ (r - 1)) * p y j := fun y hy => by
    have : F =ᶠ[𝓝 y] fun y => c * g y ^ r :=
      Filter.eventually_of_mem (open_Ω.mem_nhds hy) hF
    rw [pd, this.fderiv_eq, (pow_deriv c r hy).fderiv, ← g_deriv]
    simp only [pd, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have h2 : pd j F =ᶠ[𝓝 x] fun y => (c * r * g y ^ (r - 1)) * p y j :=
    Filter.eventually_of_mem (open_Ω.mem_nhds hx) h1
  have hg : g x ≠ 0 := ne_of_gt hx
  have e1 : g x ^ (r - 1) = g x ^ (r - 2) * g x := by
    rw [← Real.rpow_add_one hg]; congr 1; ring
  have e2 : g x ^ (r - 1 - 1) = g x ^ (r - 2) := by congr 1; ring
  have h3 := g_deriv x i
  have h4 := (p_deriv x i j).2
  have h5 : HasFDerivAt (fun y => (c * r * g y ^ (r - 1)) * p y j) _ x :=
    (pow_deriv (c * r) (r - 1) hx).mul (p_deriv x i j).1.hasFDerivAt
  simp only [hess, of_apply]
  rw [pd, h2.fderiv_eq, h5.fderiv]
  simp only [pd] at h3 h4
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h3, h4, smul_eq_mul,
    Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, e1, e2]
  ring

lemma det_core (x : Fin (d + 1) → ℝ) (s t : ℝ) :
    (s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ)).det = s * (-t) ^ d := by
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun i j => if j = 0 then p x i else if i = j then 1 else 0
  have hL : L.det = 1 := by
    rw [det_of_isLowerTriangular L (fun i j hij => ?_)]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [L, p]
    · have hij : i < j := hij
      have h0 : j ≠ 0 := fun h => by subst h; exact absurd hij (Fin.not_lt_zero _)
      simp [L, h0, hij.ne]
  have hM : s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ) =
      L * diagonal (Fin.cons s (fun _ => -t)) * Lᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [mul_diagonal, transpose_apply, L, of_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, diagonal_apply, if_true, Fin.cons_zero, Fin.cons_succ,
      Fin.succ_ne_zero, if_false]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [e, (Fin.succ_ne_zero _).symm]; ring
    · by_cases hk : k.succ = j
      · subst hk; simp [e]; ring
      · revert hk
        refine Fin.cases (fun _ => ?_) (fun l hk => ?_) j
        · simp [(Fin.succ_ne_zero _).symm]; ring
        · have hk' : k ≠ l := fun h => hk (by rw [h])
          simp [hk']; ring
  rw [hM, det_mul, det_mul, det_transpose, hL, det_diagonal, Fin.prod_univ_succ]
  simp

lemma posdef {c s t : ℝ} (hc : c < 0) (hs : s < 0) (ht : 0 < t) (x : Fin (d + 1) → ℝ) :
    (c • (s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ))).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
      star_trivial, diagonal_apply]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]; ring_nf; simp
  · have key : star v ⬝ᵥ (c • (s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ))) *ᵥ v =
        (-c) * ((-s) * (p x ⬝ᵥ v) ^ 2 + t * ∑ k : Fin d, v k.succ ^ 2) := by
      have h1 : v ⬝ᵥ diagonal (e : Fin (d + 1) → ℝ) *ᵥ v = ∑ k : Fin d, v k.succ ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_succ, e, Fin.cons_zero, Fin.cons_succ]
        simp [sq]
      rw [star_trivial, smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec,
        dotProduct_smul, dotProduct_sub]
      simp only [dotProduct_smul, h1]
      simp [dotProduct_comm v (p x)]
      ring
    rw [key]
    refine mul_pos (by linarith) ?_
    have hS : 0 ≤ ∑ k : Fin d, v k.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hS.eq_or_lt with h0 | h0
    · have hz : ∀ k : Fin d, v k.succ = 0 := fun k => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0.symm k (Finset.mem_univ _)
        simpa using this
      have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => Fin.cases h hz i)
      have : p x ⬝ᵥ v = v 0 := by simp [dotProduct, Fin.sum_univ_succ, hz, p]
      rw [this, ← h0]
      have := mul_pos (neg_pos.2 hs) (pow_pos (abs_pos.2 hv0) 2)
      rw [sq_abs] at this
      linarith
    · have := mul_nonneg (neg_pos.2 hs).le (sq_nonneg (p x ⬝ᵥ v))
      have := mul_pos ht h0
      linarith

/-- The trace identity behind (2.3). -/
lemma trace_core {c s t k r : ℝ} (hs : s ≠ 0) (x : Fin (d + 1) → ℝ)
    (hdet : IsUnit (s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ)).det) (hc : c ≠ 0)
    (hr : ((d : ℝ) + 1) * s + (r - s) = 0) :
    ∑ i, ∑ j, (c • (s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ)))⁻¹ i j *
      (k • (r • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ))) i j = 0 := by
  set M := s • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ) with hM
  set N := r • vecMulVec (p x) (p x) - t • diagonal (e : Fin (d + 1) → ℝ) with hN
  have hNM : N = M + (r - s) • vecMulVec (p x) (p x) := by rw [hM, hN, sub_smul]; abel
  have hNs : Nᵀ = N := by
    ext i j
    simp only [hN, transpose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
      diagonal_apply]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]; ring_nf; simp
  have hM0 : M *ᵥ Pi.single 0 1 = s • p x := by
    ext i
    simp only [mulVec_single_one, col_apply, hM, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, diagonal_apply, Pi.smul_apply]
    by_cases h : i = 0 <;> simp [h, p, e]
  have hinv : M⁻¹ *ᵥ p x = s⁻¹ • Pi.single 0 1 := by
    have : p x = s⁻¹ • (M *ᵥ Pi.single 0 1) := by rw [hM0, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [this, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have htr : (M⁻¹ * N).trace = 0 := by
    rw [hNM, Matrix.mul_add, nonsing_inv_mul _ hdet, trace_add, trace_one, Matrix.mul_smul, trace_smul,
      mul_vecMulVec, hinv, trace_vecMulVec]
    simp [p]
    field_simp
    linarith
  have hsum : ∑ i, ∑ j, (c • M)⁻¹ i j * (k • N) i j = (c⁻¹ * k) * (M⁻¹ * N).trace := by
    have : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
      have := inv_smul' (A := M) (Units.mk0 c hc) hdet
      simpa [Units.smul_def] using this
    rw [this, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : N i j = N j i := congrFun (congrFun hNs j) i
    simp only [Matrix.smul_apply, smul_eq_mul, this]
    ring
  rw [hsum, htr, mul_zero]

end AffMax

open AffMax in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330_c2.main := by
  intro d a h1 h2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set b := beta (d + 1) a with hbdef
  have hnum : 0 < ((d : ℝ) + 1 + 1) * a + (d + 1) := by
    rw [neg_lt, div_eq_mul_inv] at h1
    have : (-a) * (d + 2) < d + 1 := by rw [← lt_div_iff₀ (by positivity)]; simpa [div_eq_mul_inv] using h1
    linarith
  have hden : ((d : ℝ) + 1) * a + (d + 1) - 1 < 0 := by
    have : d < (-a) * ((d : ℝ) + 1) := by rw [← div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hb : b < 0 := div_neg_of_pos_of_neg hnum hden
  have hbe : b * ((d + 1) * a + (d + 1) - 1) = ((d : ℝ) + 1 + 1) * a + (d + 1) :=
    div_mul_cancel₀ _ hden.ne
  have hf : ∀ y ∈ Ω d, f a y = 1 * g y ^ b := fun y _ => (one_mul _).symm
  have hH : ∀ y ∈ Ω d, hess (f a) y = (b * g y ^ (b - 2)) •
      ((b - 1) • vecMulVec (p y) (p y) - g y • diagonal e) := fun y hy => by
    rw [hess_pow 1 b hf hy, one_mul]
  have hPD : ∀ y ∈ Ω d, (hess (f a) y).PosDef := fun y hy => by
    rw [hH y hy]
    exact posdef (mul_neg_of_neg_of_pos hb (Real.rpow_pos_of_pos hy _)) (by linarith) hy y
  refine ⟨?_, hPD, ?_, ?_, ?_⟩
  · exact (g_smooth.contDiffOn).rpow_const_of_ne fun x hx => ne_of_gt hx
  · intro x hx
    set C : ℝ := b ^ (d + 1) * ((b - 1) * (-1) ^ d) with hC
    set m : ℝ := (d + 1) * (b - 2) + d with hm
    have hdet : ∀ y ∈ Ω d, (hess (f a) y).det = C * g y ^ m := fun y hy => by
      have hy' : 0 < g y := hy
      rw [hH y hy, det_smul, det_core, Fintype.card_fin, hm, Real.rpow_add hy', hC, mul_pow,
        ← Real.rpow_natCast (g y ^ (b - 2)), ← Real.rpow_mul hy'.le, Real.rpow_natCast, neg_pow (g y)]
      push_cast
      ring_nf
    have hCpos : 0 < C := by
      have h := (hPD x hx).det_pos
      rw [hdet x hx] at h
      exact pos_of_mul_pos_left h (Real.rpow_pos_of_pos hx _).le
    have hw : ∀ y ∈ Ω d, (fun y => (hess (f a) y).det ^ a) y = C ^ a * g y ^ (m * a) := fun y hy => by
      have hy' : 0 < g y := hy
      simp only [hdet y hy]
      rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg hy'.le _), ← Real.rpow_mul hy'.le]
    rw [hess_pow _ _ hw hx, hH x hx]
    have hx' : 0 < g x := hx
    refine trace_core (by linarith) x ?_ (mul_neg_of_neg_of_pos hb (Real.rpow_pos_of_pos hx _)).ne ?_
    · rw [det_core]
      exact (mul_ne_zero (by linarith) (pow_ne_zero _ (neg_ne_zero.2 hx'.ne'))).isUnit
    · rw [hm]; linear_combination hbe
  · have : {q : (Fin (d + 1) → ℝ) × ℝ | q.1 ∈ Ω d ∧ q.2 = f a q.1} =
        {q | 0 ≤ g q.1} ∩ {q | q.2 * g q.1 ^ (-b) = 1} := by
      ext ⟨x, y⟩
      simp only [mem_setOf_eq, mem_inter_iff, Ω]
      constructor
      · rintro ⟨hx, rfl⟩
        refine ⟨hx.le, ?_⟩
        change g x ^ b * _ = 1
        rw [← Real.rpow_add hx]; simp
      · rintro ⟨hx, hy⟩
        rcases hx.eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by linarith)] at hy; simp at hy
        · refine ⟨h0, ?_⟩
          change y = g x ^ b
          rw [Real.rpow_neg h0.le] at hy
          have := (Real.rpow_pos_of_pos h0 b).ne'
          field_simp at hy
          exact hy
    rw [this]
    have hgc : Continuous fun q : (Fin (d + 1) → ℝ) × ℝ => g q.1 := g_smooth.continuous.comp continuous_fst
    exact (isClosed_le continuous_const hgc).inter
      (isClosed_eq (continuous_snd.mul (hgc.rpow_const fun _ => Or.inr (by linarith))) continuous_const)
  · rintro ⟨Q, v, c, h⟩
    have hx : ∀ t : ℝ, g (Pi.single 0 t : Fin (d + 1) → ℝ) = t := fun t => by simp [g]
    have h3 : ∀ t : ℝ, 0 < t → t ^ b = t * Q 0 0 * t + v 0 * t + c := fun t ht => by
      have := h (Pi.single 0 t) (by simpa [Ω, hx] using ht)
      simp only [f, hx] at this
      rw [← hbdef] at this
      rw [this]
      simp [mulVec_single]
      ring
    have h4 : Filter.Tendsto (fun t : ℝ => t ^ b) (𝓝[>] 0) Filter.atTop := tendsto_rpow_neg_nhdsGT_zero hb
    have h5 : Filter.Tendsto (fun t : ℝ => t * Q 0 0 * t + v 0 * t + c) (𝓝[>] 0) (𝓝 c) := by
      have : Continuous fun t : ℝ => t * Q 0 0 * t + v 0 * t + c := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine not_tendsto_nhds_of_tendsto_atTop h4 c (h5.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using (h3 t ht).symm
