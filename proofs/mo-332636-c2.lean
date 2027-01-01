import OMAStatements.S_mo_332636_c2
import Mathlib

namespace SpecUniq
open scoped Matrix Matrix.Norms.L2Operator
open Matrix

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

lemma nsq {k : ℕ} (x : Fin k → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

lemma dnn {k : ℕ} (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ x := by rw [← nsq]; positivity

lemma norm_to {m n : ℕ} (A : Mat m n) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ ^ 2 * (x ⬝ᵥ x) := by
  rw [← nsq, ← nsq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (WithLp.toLp 2 x)) 2

lemma norm_of {m n : ℕ} (A : Mat m n) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have := h (WithLp.ofLp x)
  rw [← nsq, ← nsq, ← mul_pow] at this
  exact le_of_sq_le_sq this (by positivity)

lemma norm_tr {m n : ℕ} (A : Mat m n) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact l2_opNorm_conjTranspose A

lemma adj {m n : ℕ} (A : Mat m n) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- orthogonal projection matrix onto the column space -/
lemma proj {m k : ℕ} (A : Mat m k) : ∃ P : Mat m m, Pᵀ = P ∧ P * P = P ∧ P * A = A ∧
    ∀ (l : ℕ) (B : Mat m l), Aᵀ * B = 0 → P * B = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range (toEuclideanLin A)
  let P : Mat m m := (toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm K.starProjection
  have hP : toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P = K.starProjection := by simp [P]
  have inj : ∀ S T : Mat m m, toEuclideanCLM (n := Fin m) (𝕜 := ℝ) S =
      toEuclideanCLM (n := Fin m) (𝕜 := ℝ) T → S = T :=
    fun _ _ h => (toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective h
  have hv : ∀ v : Fin m → ℝ, WithLp.toLp 2 (P *ᵥ v) = K.starProjection (WithLp.toLp 2 v) := by
    intro v; rw [← hP]; rfl
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · have : star P = P := by
      apply inj
      rw [map_star, hP]
      exact isSelfAdjoint_starProjection K
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · apply inj
    rw [map_mul, hP]
    exact K.isIdempotentElem_starProjection
  · ext i j
    have h1 := hv (A *ᵥ Pi.single j 1)
    have hm : WithLp.toLp 2 (A *ᵥ Pi.single j 1) ∈ K := ⟨WithLp.toLp 2 (Pi.single j 1), rfl⟩
    rw [Submodule.starProjection_eq_self_iff.2 hm, mulVec_mulVec] at h1
    have h2 := congrFun (congrArg WithLp.ofLp h1) i
    simpa using h2
  · intro l B hB
    ext i j
    have h1 := hv (B *ᵥ Pi.single j 1)
    have hz : K.starProjection (WithLp.toLp 2 (B *ᵥ Pi.single j 1)) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      rintro _ ⟨x, rfl⟩
      have : (A *ᵥ WithLp.ofLp x) ⬝ᵥ (B *ᵥ Pi.single j 1) = 0 := by
        rw [adj, mulVec_mulVec, hB, zero_mulVec, dotProduct_zero]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct_comm] using this
    rw [hz, mulVec_mulVec] at h1
    have h2 := congrFun (congrArg WithLp.ofLp h1) i
    simpa using h2

lemma exists_min {m n : ℕ} (L : Submodule ℝ (Mat m n)) (X : Mat m n) :
    ∃ M, M ∈ L ∧ ∀ N ∈ L, ‖X - M‖ ≤ ‖X - N‖ := by
  have : ProperSpace (Mat m n) := FiniteDimensional.proper ℝ _
  obtain ⟨M, hM, h⟩ := (Submodule.closed_of_finiteDimensional L).exists_infDist_eq_dist
    ⟨0, L.zero_mem⟩ X
  refine ⟨M, hM, fun N hN => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← h]
  exact Metric.infDist_le_dist_of_mem hN

/-- a linear functional norming `R` kills `h * W` when `R ± h` are in the same ball -/
lemma kill {m n : ℕ} (f : Mat m n →ₗ[ℝ] ℝ) (R h : Mat m n) (c : ℝ) (hc : 0 < c)
    (hf : ∀ Z, c * f Z ≤ ‖Z‖ * f R) (hR : 0 < f R) (h1 : ‖R + h‖ ≤ c) (h2 : ‖R - h‖ ≤ c)
    (W : Mat n n) : f (h * W) = 0 := by
  have tr : ∀ y, (Rᵀ *ᵥ y) ⬝ᵥ (Rᵀ *ᵥ y) + (hᵀ *ᵥ y) ⬝ᵥ (hᵀ *ᵥ y) ≤ c ^ 2 * (y ⬝ᵥ y) := by
    intro y
    have a := norm_to (R + h)ᵀ y
    have b := norm_to (R - h)ᵀ y
    rw [norm_tr] at a b
    have a' : ‖R + h‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have b' : ‖R - h‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have a'' := mul_le_mul_of_nonneg_right a' (dnn y)
    have b'' := mul_le_mul_of_nonneg_right b' (dnn y)
    simp only [transpose_add, transpose_sub, add_mulVec, sub_mulVec, add_dotProduct,
      dotProduct_add, sub_dotProduct, dotProduct_sub] at a b
    linarith
  set C := c ^ 2 * ‖W‖ ^ 2 + ‖h * W‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have bound : ∀ t : ℝ, ‖R + t • (h * W)‖ ≤ c + t ^ 2 * (C / (2 * c)) := by
    intro t
    refine norm_of _ _ (by positivity) fun x => ?_
    have key : ((R + t • (h * W)) *ᵥ x) ⬝ᵥ ((R + t • (h * W)) *ᵥ x) ≤
        (c ^ 2 + t ^ 2 * C) * (x ⬝ᵥ x) := by
      set y := R *ᵥ x with hy
      set w := W *ᵥ x with hw
      have e1 : (R + t • (h * W)) *ᵥ x = y + t • (h *ᵥ w) := by
        rw [add_mulVec, smul_mulVec, ← mulVec_mulVec]
      have e2 : ((h * W) *ᵥ x) = h *ᵥ w := by rw [← mulVec_mulVec]
      have n1 := norm_to W x
      have n2 := norm_to (h * W) x
      rw [e2] at n2
      have n3 := tr y
      have n4 := dnn (Rᵀ *ᵥ y - (c ^ 2) • x)
      have n5 := dnn (hᵀ *ᵥ y - (t * c ^ 2) • w)
      have e3 : (Rᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ y := by rw [dotProduct_comm, ← adj]
      have e4 : (hᵀ *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (h *ᵥ w) := by rw [dotProduct_comm, ← adj, dotProduct_comm]
      rw [e1]
      simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at n4 n5 ⊢
      rw [dotProduct_comm x (Rᵀ *ᵥ y), e3] at n4
      rw [dotProduct_comm w (hᵀ *ᵥ y), e4] at n5
      rw [dotProduct_comm (h *ᵥ w) y]
      have q : c ^ 2 * (y ⬝ᵥ y + 2 * t * (y ⬝ᵥ (h *ᵥ w))) ≤
          c ^ 2 * (c ^ 2 * (x ⬝ᵥ x) + t ^ 2 * c ^ 2 * (w ⬝ᵥ w)) := by nlinarith
      have q' := le_of_mul_le_mul_left q (by positivity)
      have n1' := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ t ^ 2 * c ^ 2)
      have n2' := mul_le_mul_of_nonneg_left n2 (sq_nonneg t)
      rw [hC]
      nlinarith
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (dnn x))
    have : (c + t ^ 2 * (C / (2 * c))) ^ 2 = c ^ 2 + t ^ 2 * C + (t ^ 2 * (C / (2 * c))) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (t ^ 2 * (C / (2 * c)))]
  set D := C / (2 * c) * f R with hD
  have hD0 : 0 ≤ D := by positivity
  have lin : ∀ t : ℝ, c * (t * f (h * W)) ≤ t ^ 2 * D := by
    intro t
    have a := hf (R + t • (h * W))
    have b := mul_le_mul_of_nonneg_right (bound t) hR.le
    simp only [map_add, map_smul, smul_eq_mul] at a
    rw [hD]; nlinarith
  by_contra hne
  have l := lin (c * f (h * W) / (D + 1))
  have pos : 0 < (c * f (h * W)) ^ 2 := by positivity
  have e : c * (c * f (h * W) / (D + 1) * f (h * W)) = (c * f (h * W)) ^ 2 / (D + 1) := by
    field_simp
  have e' : (c * f (h * W) / (D + 1)) ^ 2 * D = (c * f (h * W)) ^ 2 / (D + 1) * (D / (D + 1)) := by
    field_simp
  rw [e, e'] at l
  have p1 : 0 < (c * f (h * W)) ^ 2 / (D + 1) := by positivity
  have p2 : D / (D + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- every linear functional is a trace pairing -/
lemma repr {m n : ℕ} (f : Mat m n →ₗ[ℝ] ℝ) : ∃ Y : Mat m n, ∀ Z, f Z = (Yᵀ * Z).trace := by
  refine ⟨Matrix.of fun i j => f (single i j 1), fun Z => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single Z]
  simp only [map_sum, trace, diag_apply, mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have : single i j (Z i j) = Z i j • single i j (1 : ℝ) := by simp [smul_single]
  rw [this, map_smul, smul_eq_mul, mul_comm]

lemma trace_zero {m n : ℕ} (B : Mat m n) (h : ∀ W : Mat n m, (B * W).trace = 0) : B = 0 :=
  ext_iff_trace_mul_right.2 fun W => by rw [h W]; simp

/-- duality at a non-unique minimizer -/
lemma pair_of_two {m n : ℕ} (L : Submodule ℝ (Mat m n)) (X M₁ M₂ : Mat m n) (h1 : M₁ ∈ L)
    (h2 : M₂ ∈ L) (m1 : ∀ N ∈ L, ‖X - M₁‖ ≤ ‖X - N‖) (m2 : ∀ N ∈ L, ‖X - M₂‖ ≤ ‖X - N‖)
    (hne : M₁ ≠ M₂) : ∃ H Y : Mat m n, H ∈ L ∧ H ≠ 0 ∧ Y ≠ 0 ∧
      (∀ N ∈ L, (Yᵀ * N).trace = 0) ∧ Hᵀ * Y = 0 ∧ H * Yᵀ = 0 := by
  have hcc : ‖X - M₂‖ = ‖X - M₁‖ := le_antisymm (m2 _ h1) (m1 _ h2)
  set c := ‖X - M₁‖ with hcdef
  have hc : 0 < c := by
    rcases (norm_nonneg (X - M₁)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hne
      have a := norm_eq_zero.1 h.symm
      have b := norm_eq_zero.1 (hcc.trans h.symm)
      rw [← sub_eq_zero.1 a, ← sub_eq_zero.1 b]
  set h : Mat m n := (1 / 2 : ℝ) • (M₁ - M₂) with hh
  set R : Mat m n := X - (1 / 2 : ℝ) • (M₁ + M₂) with hR
  have hhL : h ∈ L := L.smul_mem _ (L.sub_mem h1 h2)
  have r1 : R + h = X - M₂ := by rw [hR, hh]; module
  have r2 : R - h = X - M₁ := by rw [hR, hh]; module
  have hR' : ∀ N ∈ L, c ≤ ‖R + N‖ := by
    intro N hN
    have : R + N = X - ((1 / 2 : ℝ) • (M₁ + M₂) - N) := by rw [hR]; abel
    rw [this]; exact m1 _ (L.sub_mem (L.smul_mem _ (L.add_mem h1 h2)) hN)
  let T : Set (Mat m n) := (fun N => R + N) '' (L : Set (Mat m n))
  obtain ⟨g, u, gu, gT⟩ := geometric_hahn_banach_open (convex_ball (0 : Mat m n) c)
    Metric.isOpen_ball (t := T) (L.convex.translate R) (by
      rw [Set.disjoint_left]
      rintro _ hz ⟨N, hN, rfl⟩
      rw [mem_ball_zero_iff] at hz
      exact absurd (hR' N hN) (not_le.2 hz))
  have gR : 0 < g R := by
    have a := gu 0 (by simpa using hc)
    have b := gT R ⟨0, L.zero_mem, by simp⟩
    rw [map_zero] at a; linarith
  have uR : u ≤ g R := gT R ⟨0, L.zero_mem, by simp⟩
  have gL : ∀ N ∈ L, g N = 0 := by
    intro N hN
    by_contra hg
    have := gT (R + ((u - g R - 1) / g N) • N) ⟨_, L.smul_mem _ hN, rfl⟩
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg] at this
    linarith
  have gb : ∀ Z, c * g Z ≤ ‖Z‖ * g R := by
    intro Z
    by_contra hlt
    push Not at hlt
    have hgZ : 0 < g Z := by
      have : 0 ≤ ‖Z‖ * g R := by positivity
      by_contra hn
      push Not at hn
      nlinarith
    have hz : ‖(g R / g Z) • Z‖ < c := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hgZ]
      linarith
    have := gu _ (mem_ball_zero_iff.2 hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hgZ.ne'] at this
    linarith
  obtain ⟨Y, hY⟩ := repr (g : Mat m n →ₗ[ℝ] ℝ)
  have k1 : ∀ W, g (h * W) = 0 := kill (g : Mat m n →ₗ[ℝ] ℝ) R h c hc gb gR
    (by rw [r1, hcc]) (by rw [r2])
  have k2 : ∀ W, g ((hᵀ * W)ᵀ) = 0 := kill
    ((g : Mat m n →ₗ[ℝ] ℝ) ∘ₗ (transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).toLinearMap) Rᵀ hᵀ c hc
    (fun Z => by simpa [norm_tr] using gb Zᵀ) (by simpa using gR)
    (by rw [← transpose_add, norm_tr, r1, hcc]) (by rw [← transpose_sub, norm_tr, r2])
  have y1 : Yᵀ * h = 0 := trace_zero _ fun W => by
    rw [Matrix.mul_assoc, ← hY]; exact k1 W
  have y2 : h * Yᵀ = 0 := trace_zero _ fun W => by
    have := (hY ((hᵀ * Wᵀ)ᵀ)).symm.trans (k2 Wᵀ)
    rw [transpose_mul, transpose_transpose, transpose_transpose, ← Matrix.mul_assoc,
      trace_mul_comm, ← Matrix.mul_assoc] at this
    exact this
  refine ⟨h, Y, hhL, ?_, ?_, fun N hN => ?_, ?_, y2⟩
  · intro h0
    apply hne
    have : (1 / 2 : ℝ) • (M₁ - M₂) = 0 := by rw [← hh]; exact h0
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (by norm_num))
  · rintro rfl
    have := hY R
    simp at this
    linarith
  · rw [← hY]; exact gL N hN
  · have := congrArg transpose y1
    simpa using this

/-- from a pair, an `X` with two minimizers -/
lemma not_unique {m n : ℕ} (L : Submodule ℝ (Mat m n)) (H Y : Mat m n) (hH : H ∈ L) (h0 : H ≠ 0)
    (hY : Y ≠ 0) (hL : ∀ N ∈ L, (Yᵀ * N).trace = 0) (a : Hᵀ * Y = 0) (b : H * Yᵀ = 0) :
    ¬ OMA.S_mo_332636_c2.UniqueBest L := by
  have : ProperSpace (Mat m n) := FiniteDimensional.proper ℝ _
  let g : Mat m n →ₗ[ℝ] ℝ :=
    { toFun := fun Z => (Yᵀ * Z).trace
      map_add' := fun _ _ => by rw [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => by simp }
  have hg : ∀ Z, g Z = (Yᵀ * Z).trace := fun _ => rfl
  have gc : Continuous g := g.continuous_of_finiteDimensional
  obtain ⟨X₀, hX₀, hmax⟩ := (isCompact_closedBall (0 : Mat m n) 1).exists_isMaxOn
    ⟨0, by simp⟩ gc.continuousOn
  have gY : 0 < g Y := by
    have h1 : 0 ≤ g Y := by
      rw [hg]; simp only [trace, diag_apply, mul_apply, transpose_apply]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine h1.lt_of_ne fun h => hY ?_
    have h' : (Yᴴ * Y).trace = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, ← hg]; exact h.symm
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 h'
  have gle : ∀ Z, g Z ≤ g X₀ * ‖Z‖ := by
    intro Z
    by_cases hz : Z = 0
    · simp [hz]
    have hz' : 0 < ‖Z‖ := norm_pos_iff.2 hz
    have h1 : g (‖Z‖⁻¹ • Z) ≤ g X₀ := hmax (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne'])
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hz'] at h1
    linarith
  have gX : 0 < g X₀ := by
    have h1 := gle Y
    by_contra hn
    push Not at hn
    nlinarith [norm_nonneg Y]
  obtain ⟨P, pt, pp, pY, pB⟩ := proj Y
  obtain ⟨Q, qt, qq, qY, qB⟩ := proj Yᵀ
  have pH : P * H = 0 := pB _ H (by simpa using congrArg transpose a)
  have qH : Q * Hᵀ = 0 := qB _ Hᵀ (by simpa using congrArg transpose b)
  have Hq : H * Q = 0 := by simpa [qt] using congrArg transpose qH
  have yp : Yᵀ * P = Yᵀ := by simpa [pt] using congrArg transpose pY
  set X := P * X₀ * Q with hX
  have gXX : g X = g X₀ := by
    rw [hg, hg, hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, yp, trace_mul_comm,
      ← Matrix.mul_assoc, qY]
  have low : ∀ N ∈ L, 1 ≤ ‖X - N‖ := by
    intro N hN
    have h1 := gle (X - N)
    rw [map_sub, gXX, hg N, hL N hN, sub_zero] at h1
    by_contra hn
    push Not at hn
    nlinarith
  have up : ∀ t : ℝ, |t| * ‖H‖ ≤ 1 → ‖X - t • H‖ ≤ 1 := by
    intro t ht
    refine norm_of _ _ zero_le_one fun x => ?_
    have e1 : (X - t • H) *ᵥ x = P *ᵥ (X₀ *ᵥ (Q *ᵥ x)) - t • (H *ᵥ (x - Q *ᵥ x)) := by
      have hz : H *ᵥ (Q *ᵥ x) = 0 := by rw [mulVec_mulVec, Hq, zero_mulVec]
      rw [mulVec_sub, hz, sub_zero, sub_mulVec, smul_mulVec, hX]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    have c0 : (P *ᵥ (X₀ *ᵥ (Q *ᵥ x))) ⬝ᵥ (H *ᵥ (x - Q *ᵥ x)) = 0 := by
      have hz : P *ᵥ (H *ᵥ (x - Q *ᵥ x)) = 0 := by rw [mulVec_mulVec, pH, zero_mulVec]
      rw [adj, pt, hz, dotProduct_zero]
    have pdec : ∀ {k : ℕ} (S : Mat k k), Sᵀ = S → S * S = S → ∀ z,
        (S *ᵥ z) ⬝ᵥ (S *ᵥ z) = z ⬝ᵥ (S *ᵥ z) := by
      intro k S s1 s2 z; rw [adj, s1, mulVec_mulVec z S S, s2]
    have c1 : (P *ᵥ (X₀ *ᵥ (Q *ᵥ x))) ⬝ᵥ (P *ᵥ (X₀ *ᵥ (Q *ᵥ x))) ≤ (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
      have i1 := pdec P pt pp (X₀ *ᵥ (Q *ᵥ x))
      have i2 := dnn (X₀ *ᵥ (Q *ᵥ x) - P *ᵥ (X₀ *ᵥ (Q *ᵥ x)))
      have i3 := norm_to X₀ (Q *ᵥ x)
      have i4 : ‖X₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hX₀)
      have i5 := mul_le_mul_of_nonneg_right i4 (dnn (Q *ᵥ x))
      simp only [sub_dotProduct, dotProduct_sub] at i2
      rw [dotProduct_comm (P *ᵥ (X₀ *ᵥ (Q *ᵥ x))) (X₀ *ᵥ (Q *ᵥ x))] at i2
      linarith
    have c2 : t ^ 2 * ((H *ᵥ (x - Q *ᵥ x)) ⬝ᵥ (H *ᵥ (x - Q *ᵥ x))) ≤
        (x - Q *ᵥ x) ⬝ᵥ (x - Q *ᵥ x) := by
      have i3 := mul_le_mul_of_nonneg_left (norm_to H (x - Q *ᵥ x)) (sq_nonneg t)
      have i4 : (|t| * ‖H‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ht
      rw [mul_pow, sq_abs] at i4
      have i5 := mul_le_mul_of_nonneg_right i4 (dnn (x - Q *ᵥ x))
      linarith
    have c3 := pdec Q qt qq x
    rw [e1]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at c2 ⊢
    have c0' := (dotProduct_comm (H *ᵥ (x - Q *ᵥ x)) (P *ᵥ (X₀ *ᵥ (Q *ᵥ x)))).trans c0
    rw [dotProduct_comm (Q *ᵥ x) x] at c2
    rw [c0, c0']
    nlinarith
  intro huniq
  obtain ⟨M, -, hM⟩ := huniq X
  have hp : 0 < ‖H‖ := norm_pos_iff.2 h0
  have z1 := hM 0 ⟨L.zero_mem, fun N hN => by
    have := up 0 (by simp)
    rw [zero_smul] at this
    exact this.trans (low N hN)⟩
  have z2 := hM (‖H‖⁻¹ • H) ⟨L.smul_mem _ hH, fun N hN => (up _ (by
    rw [abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne'])).trans (low N hN)⟩
  have := z2.trans z1.symm
  exact h0 ((smul_eq_zero.1 this).resolve_left (by positivity))

lemma iff1 {m n : ℕ} (L : Submodule ℝ (Mat m n)) : OMA.S_mo_332636_c2.UniqueBest L ↔
    ¬ ∃ H Y : Mat m n, H ∈ L ∧ H ≠ 0 ∧ Y ≠ 0 ∧
      (∀ N ∈ L, (Yᵀ * N).trace = 0) ∧ Hᵀ * Y = 0 ∧ H * Yᵀ = 0 := by
  constructor
  · rintro h ⟨H, Y, a, b, c, d, e, f⟩
    exact not_unique L H Y a b c d e f h
  · intro h X
    obtain ⟨M, hM, hm⟩ := exists_min L X
    refine ⟨M, ⟨hM, hm⟩, ?_⟩
    rintro N ⟨hN, hn⟩
    by_contra hne
    exact h (pair_of_two L X N M hN hM hn hm hne)

lemma ker_of_rank {k l : ℕ} (A : Mat k l) (h : A.rank < l) : ∃ v : Fin l → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 : Module.finrank ℝ (Fin l → ℝ) = l := by simp
  have h3 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  have h4 : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by omega
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero).1 h4
  exact ⟨v, fun h => hv (Subtype.ext h), LinearMap.mem_ker.1 v.2⟩

lemma zero_of_rank {k l q : ℕ} (A : Mat k l) (h : A.rank = l) (B : Mat l q) (hB : A * B = 0) :
    B = 0 := by
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 : Module.finrank ℝ (Fin l → ℝ) = l := by simp
  have h3 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  have h4 : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  ext i j
  have : B *ᵥ Pi.single j 1 ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hB, zero_mulVec]
  rw [h4, Submodule.mem_bot] at this
  simpa using congrFun this i

lemma full {m n : ℕ} (L : Submodule ℝ (Mat m n)) (h : ∀ H ∈ L, H ≠ 0 → H.rank = min m n) :
    OMA.S_mo_332636_c2.UniqueBest L := by
  rw [iff1]
  rintro ⟨H, Y, a, b, c, -, e, f⟩
  have r := h H a b
  rcases le_total m n with hmn | hmn
  · rw [min_eq_left hmn] at r
    exact c (zero_of_rank Hᵀ (by rw [rank_transpose, r]) Y e)
  · rw [min_eq_right hmn] at r
    exact c (by simpa using congrArg transpose (zero_of_rank H r Yᵀ f))

lemma line {m n : ℕ} (A : Mat m n) (hA : A ≠ 0) :
    OMA.S_mo_332636_c2.UniqueBest (Submodule.span ℝ {A}) ↔ A.rank = min m n := by
  constructor
  · intro hu
    by_contra hr
    have le1 : A.rank ≤ n := by simpa using A.rank_le_card_width
    have le2 : A.rank ≤ m := by simpa using A.rank_le_card_height
    obtain ⟨v, v0, hv⟩ := ker_of_rank A (by omega)
    obtain ⟨u, u0, hw⟩ := ker_of_rank Aᵀ (by rw [rank_transpose]; omega)
    have e1 : Aᵀ * vecMulVec u v = 0 := by rw [mul_vecMulVec, hw]; ext; simp [vecMulVec]
    have e2 : A * (vecMulVec u v)ᵀ = 0 := by
      rw [transpose_vecMulVec, mul_vecMulVec, hv]; ext; simp [vecMulVec]
    refine (iff1 _).1 hu ⟨A, vecMulVec u v, Submodule.mem_span_singleton_self A, hA, ?_, ?_, e1, e2⟩
    · intro h0
      obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
      have := congrFun (congrFun h0 i) j
      simp only [vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at this
      exact this.elim hi hj
    · intro N hN
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hN
      have e3 : (vecMulVec u v)ᵀ * A = 0 := by simpa using congrArg transpose e1
      rw [Matrix.mul_smul, e3]; simp
  · intro h
    apply full
    intro H hH h0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hH
    have ht : t ≠ 0 := by rintro rfl; simp at h0
    rw [← h]
    have : t • A = (t • (1 : Mat m m)) * A := by simp
    rw [this]
    apply rank_mul_eq_right_of_isUnit_det
    simp [ht]

end SpecUniq

theorem OMA.solution : type_of% @OMA.S_mo_332636_c2.main := fun _ _ =>
  ⟨fun L => ⟨SpecUniq.iff1 L, SpecUniq.full L⟩, fun A hA => SpecUniq.line A hA⟩
