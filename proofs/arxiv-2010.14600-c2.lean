import OMAStatements.S_arxiv_2010_14600_c2
import Mathlib

namespace P201014600

open Filter Topology InnerProductSpace OMA.S_arxiv_2010_14600_c2

section one
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma inner_lift (W : Submodule ℝ V) (A : W →L[ℝ] W) (u v : V) :
    ⟪lift W A u, v⟫_ℝ = ⟪A (W.orthogonalProjectionOnto u), W.orthogonalProjectionOnto v⟫_ℝ := by
  have h := ContinuousLinearMap.adjoint_inner_right W.subtypeL
    (A (W.orthogonalProjectionOnto u)) v
  rw [Submodule.adjoint_subtypeL] at h
  rw [h]; rfl

lemma inner_hessian (K : V →L[ℝ] V) (β : ℝ) (u v : V) :
    ⟪hessian K β u, v⟫_ℝ = ⟪K u, K v⟫_ℝ + β * ⟪u, v⟫_ℝ := by
  simp [hessian, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

lemma inner_twoGrid (W : Submodule ℝ V) (Kc : W →L[ℝ] W) (β : ℝ) (u v : V) :
    ⟪twoGrid W Kc β u, v⟫_ℝ = ⟪Kc (W.orthogonalProjectionOnto u), Kc (W.orthogonalProjectionOnto v)⟫_ℝ
      + β * ⟪u, v⟫_ℝ := by
  simp only [twoGrid, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, inner_add_left, inner_smul_left, inner_sub_left, inner_lift,
    inner_hessian, ContinuousLinearMap.id_apply, RCLike.conj_to_real]
  ring

lemma inner_defect (W : Submodule ℝ V) (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) (u v : V) :
    ⟪defect W K Kc u, v⟫_ℝ = ⟪K u, K v⟫_ℝ -
      ⟪Kc (W.orthogonalProjectionOnto u), Kc (W.orthogonalProjectionOnto v)⟫_ℝ := by
  simp only [defect, ContinuousLinearMap.sub_apply, inner_sub_left, inner_lift,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

lemma log_diff {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ x y : ℝ, m ≤ x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := by
    intro x y hx hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    have h3 : (x - y) / y ≤ |x - y| / y := by gcongr; exact le_abs_self _
    have h4 : |x - y| / y ≤ |x - y| / m := by gcongr
    linarith
  rw [abs_le]
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  rw [abs_sub_comm] at h2
  constructor <;> linarith

lemma term_le (W : Submodule ℝ V) (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) {β c : ℝ} (hβ : 0 < β)
    (hc0 : 0 ≤ c)
    (hc : ∀ u, |⟪defect W K Kc u, u⟫_ℝ| ≤ c * ‖u‖ ^ 2) (u : V) :
    |Real.log ⟪hessian K β u, u⟫_ℝ - Real.log ⟪twoGrid W Kc β u, u⟫_ℝ| ≤ c / β := by
  by_cases hu : u = 0
  · subst hu; simp; positivity
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  have h1 := inner_hessian K β u u
  have h2 := inner_twoGrid W Kc β u u
  have h3 := inner_defect W K Kc u u
  simp only [real_inner_self_eq_norm_sq] at h1 h2 h3
  have h4 := log_diff (m := β * ‖u‖ ^ 2) (by positivity)
    (show _ ≤ ⟪hessian K β u, u⟫_ℝ by rw [h1]; nlinarith [sq_nonneg ‖K u‖])
    (show _ ≤ ⟪twoGrid W Kc β u, u⟫_ℝ by
      rw [h2]; nlinarith [sq_nonneg ‖Kc (W.orthogonalProjectionOnto u)‖])
  refine h4.trans ?_
  have h5 : ⟪hessian K β u, u⟫_ℝ - ⟪twoGrid W Kc β u, u⟫_ℝ = ⟪defect W K Kc u, u⟫_ℝ := by
    rw [h1, h2, h3]; ring
  rw [h5, div_le_div_iff₀ (by positivity) hβ]
  nlinarith [hc u]

lemma defect_form (W : Submodule ℝ V) (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) (u : V) :
    |⟪defect W K Kc u, u⟫_ℝ| ≤ ‖defect W K Kc‖ * ‖u‖ ^ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := (defect W K Kc).le_opNorm u
  nlinarith [norm_nonneg u]

lemma bdd (W : Submodule ℝ V) (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) {β : ℝ} (hβ : 0 < β) :
    BddAbove (Set.range fun u : V =>
      |Real.log ⟪hessian K β u, u⟫_ℝ - Real.log ⟪twoGrid W Kc β u, u⟫_ℝ|) := by
  refine ⟨‖defect W K Kc‖ / β, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact term_le W K Kc hβ (norm_nonneg _) (defect_form W K Kc) u

lemma dist_le (W : Submodule ℝ V) (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) {β : ℝ} (hβ : 0 < β) :
    specDist (hessian K β) (twoGrid W Kc β) ≤ ‖defect W K Kc‖ / β :=
  ciSup_le fun u => term_le W K Kc hβ (norm_nonneg _) (defect_form W K Kc) u

lemma dist_nonneg' (A B : V →L[ℝ] V) : 0 ≤ specDist A B :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- A symmetric operator is bounded by its quadratic form. -/
lemma sym_norm (T : V →L[ℝ] V) (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪T v, u⟫_ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ u, |⟪T u, u⟫_ℝ| ≤ c * ‖u‖ ^ 2) : ‖T‖ ≤ c := by
  refine T.opNorm_le_of_unit_norm hc0 fun x hx => ?_
  by_cases h0 : T x = 0
  · rw [h0, norm_zero]; exact hc0
  have hn : 0 < ‖T x‖ := norm_pos_iff.mpr h0
  set y : V := ‖T x‖⁻¹ • T x with hy
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 : ⟪T x, y⟫_ℝ = ‖T x‖ := by
    rw [hy, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have h2 : 4 * ⟪T x, y⟫_ℝ = ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hT y x]; ring
  have h3 := (abs_le.mp (hc (x + y))).2
  have h4 := (abs_le.mp (hc (x - y))).1
  have h5 := parallelogram_law_with_norm ℝ x y
  rw [hx, hy1] at h5
  rw [← h1]
  nlinarith

lemma proj_le (W : Submodule ℝ V) (u : V) : ‖W.orthogonalProjectionOnto u‖ ≤ ‖u‖ :=
  W.norm_orthogonalProjectionOnto_apply_le u

lemma norm_le_exp (W : Submodule ℝ V) (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) {β L : ℝ} (hβ : 0 < β)
    (hK : ‖K‖ ≤ L) (hKc : ‖Kc‖ ≤ L) :
    ‖defect W K Kc‖ ≤
      (L ^ 2 + β) * (Real.exp (specDist (hessian K β) (twoGrid W Kc β)) - 1) := by
  set d := specDist (hessian K β) (twoGrid W Kc β) with hd
  have hd0 : 0 ≤ d := dist_nonneg' _ _
  have he : 0 ≤ Real.exp d - 1 := by linarith [Real.add_one_le_exp d]
  have hL : 0 ≤ L := (norm_nonneg _).trans hK
  refine sym_norm _ ?_ (by positivity) ?_
  · intro u v
    rw [inner_defect, inner_defect, real_inner_comm (K u), real_inner_comm (Kc _)]
  · intro u
    by_cases hu : u = 0
    · subst hu; simp
    have hn : 0 < ‖u‖ ^ 2 := by positivity
    have h1 := inner_hessian K β u u
    have h2 := inner_twoGrid W Kc β u u
    have h3 := inner_defect W K Kc u u
    simp only [real_inner_self_eq_norm_sq] at h1 h2 h3
    have k1 : ‖K u‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((K.le_opNorm u).trans (by gcongr)) 2
    have k2 : ‖Kc (W.orthogonalProjectionOnto u)‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((Kc.le_opNorm _).trans ?_) 2
      exact mul_le_mul hKc (proj_le W u) (norm_nonneg _) hL
    set a := ⟪hessian K β u, u⟫_ℝ
    set b := ⟪twoGrid W Kc β u, u⟫_ℝ
    have ha : 0 < a := by rw [h1]; positivity
    have hb : 0 < b := by rw [h2]; positivity
    have h4 : |Real.log a - Real.log b| ≤ d := le_ciSup (bdd W K Kc hβ) u
    obtain ⟨h5, h6⟩ := abs_le.mp h4
    have e1 : a ≤ b * Real.exp d := by
      calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
        _ ≤ Real.exp (Real.log b + d) := Real.exp_le_exp.mpr (by linarith)
        _ = b * Real.exp d := by rw [Real.exp_add, Real.exp_log hb]
    have e2 : b ≤ a * Real.exp d := by
      calc b = Real.exp (Real.log b) := (Real.exp_log hb).symm
        _ ≤ Real.exp (Real.log a + d) := Real.exp_le_exp.mpr (by linarith)
        _ = a * Real.exp d := by rw [Real.exp_add, Real.exp_log ha]
    have a1 : a ≤ (L ^ 2 + β) * ‖u‖ ^ 2 := by rw [h1]; linarith
    have b1 : b ≤ (L ^ 2 + β) * ‖u‖ ^ 2 := by rw [h2]; linarith
    have h7 : ⟪defect W K Kc u, u⟫_ℝ = a - b := by rw [h1, h2, h3]; ring
    rw [h7, abs_le]
    have f1 := mul_le_mul_of_nonneg_right a1 he
    have f2 := mul_le_mul_of_nonneg_right b1 he
    constructor <;> nlinarith

end one

lemma family (V : ℕ → Type) [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℝ (V j)]
      [∀ j, FiniteDimensional ℝ (V j)] (W : ∀ j, Submodule ℝ (V j)) (K : ∀ j, V j →L[ℝ] V j)
      (Kc : ∀ j, W j →L[ℝ] W j) (h : ℕ → ℝ) (L r : ℝ)
      (hh : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (hr : 0 < r) (hL : ∀ j, ‖K j‖ ≤ L ∧ ‖Kc j‖ ≤ L)
      (β : ℝ) (hβ : 0 < β) (C : ℝ) (hC : ∀ᶠ j in atTop,
          specDist (hessian (K j) β) (twoGrid (W j) (Kc j) β) ≤ C * h j ^ r) :
      ∃ C, ∀ᶠ j in atTop, ‖defect (W j) (K j) (Kc j)‖ ≤ C * h j ^ r := by
  have h1 : Tendsto (fun j => C * h j ^ r) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j => h j ^ r) atTop (𝓝 (0 ^ r)) :=
      (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.comp h0
    rw [Real.zero_rpow hr.ne'] at h2
    simpa using h2.const_mul C
  refine ⟨(L ^ 2 + β) * (2 * C), ?_⟩
  filter_upwards [hC, h1.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with j a1 a2
  have a3 := norm_le_exp (W j) (K j) (Kc j) hβ (hL j).1 (hL j).2
  have a4 := dist_nonneg' (hessian (K j) β) (twoGrid (W j) (Kc j) β)
  set d := specDist (hessian (K j) β) (twoGrid (W j) (Kc j) β)
  have a5 := Real.abs_exp_sub_one_le (x := d) (by rw [abs_of_nonneg a4]; linarith)
  rw [abs_of_nonneg a4] at a5
  have a6 := (le_abs_self _).trans a5
  have a7 : 0 ≤ L ^ 2 + β := by positivity
  calc _ ≤ _ := a3
    _ ≤ (L ^ 2 + β) * (2 * (C * h j ^ r)) := by gcongr; linarith
    _ = _ := by ring

lemma spectral (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (n : ℕ) (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (β : ℝ) (W : Submodule ℝ V)
      (K : V →L[ℝ] V) (Kc : W →L[ℝ] W) (hn : 1 ≤ n) (hβ : 0 < β) (μ : ℕ → ℝ) (hμ : Antitone μ)
      (hμ0 : ∀ k, 0 < μ k)
      (hW : W = Submodule.span ℝ (b '' {k | k.val < n}))
      (hK : ∀ k, K (b k) = μ k.val • b k)
      (hKc : ∀ w : W, (Kc w : V) = K w) :
      specDist (hessian K β) (twoGrid W Kc β) = Real.log (1 + μ n ^ 2 / β) := by
  classical
  have hKr : ∀ u k, b.repr (K u) k = μ k.val * b.repr u k := by
    intro u k
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, hK]
    simp [b.repr_self, Finset.sum_apply, PiLp.single_apply, Pi.single_apply, mul_comm]
  have hmem : ∀ k : Fin (2 * n), k.val < n → b k ∈ W := by
    intro k hk; rw [hW]; exact Submodule.subset_span ⟨k, hk, rfl⟩
  have hperp : ∀ k : Fin (2 * n), ¬ k.val < n → b k ∈ Wᗮ := by
    intro k hk
    rw [hW, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [b.inner_eq_ite, if_neg]
      rintro rfl; exact hk hl
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hPr : ∀ u k, b.repr (W.orthogonalProjectionOnto u : V) k = if k.val < n then b.repr u k else 0 := by
    intro u k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    split_ifs with hk
    · have h1 : ⟪b k, u - (W.orthogonalProjectionOnto u : V)⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal W _).mp (W.sub_starProjection_mem_orthogonal u) _ (hmem k hk)
      rw [inner_sub_right] at h1; linarith
    · rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (hperp k hk) _ (Subtype.coe_prop _)
  have hns : ∀ u : V, ‖u‖ ^ 2 = ∑ k, b.repr u k ^ 2 := by
    intro u
    rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]; simp
  have hH : ∀ u, ⟪hessian K β u, u⟫_ℝ = ∑ k : Fin (2 * n), μ k.val ^ 2 * b.repr u k ^ 2 + β * ‖u‖ ^ 2 := by
    intro u
    rw [inner_hessian, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hns (K u)]
    simp only [hKr, mul_pow]
  have hG : ∀ u, ⟪twoGrid W Kc β u, u⟫_ℝ =
      ∑ k : Fin (2 * n), (if k.val < n then μ k.val ^ 2 * b.repr u k ^ 2 else 0) + β * ‖u‖ ^ 2 := by
    intro u
    rw [inner_twoGrid, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      show ‖Kc (W.orthogonalProjectionOnto u)‖ = ‖K (W.orthogonalProjectionOnto u : V)‖ by
        rw [← hKc]; rfl, hns (K _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hKr, hPr]; split_ifs <;> ring
  have hM : 0 ≤ μ n ^ 2 / β := by positivity
  apply le_antisymm
  · refine ciSup_le fun u => ?_
    by_cases hu : u = 0
    · subst hu; simp; exact Real.log_nonneg (by linarith)
    have hnu : 0 < ‖u‖ ^ 2 := by positivity
    have g0 : 0 < ⟪twoGrid W Kc β u, u⟫_ℝ := by
      rw [hG]
      have : 0 ≤ ∑ k : Fin (2 * n), (if k.val < n then μ k.val ^ 2 * b.repr u k ^ 2 else 0) :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      have := mul_pos hβ hnu
      linarith
    have g1 : β * ‖u‖ ^ 2 ≤ ⟪twoGrid W Kc β u, u⟫_ℝ := by
      rw [hG]
      have : 0 ≤ ∑ k : Fin (2 * n), (if k.val < n then μ k.val ^ 2 * b.repr u k ^ 2 else 0) :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
      linarith
    have g2 : ⟪twoGrid W Kc β u, u⟫_ℝ ≤ ⟪hessian K β u, u⟫_ℝ := by
      rw [hG, hH]; gcongr; split_ifs
      · exact le_rfl
      · positivity
    have g3 : ⟪hessian K β u, u⟫_ℝ ≤ ⟪twoGrid W Kc β u, u⟫_ℝ + μ n ^ 2 * ‖u‖ ^ 2 := by
      rw [hG, hH, hns u, Finset.mul_sum _ _ (μ n ^ 2)]
      have : ∑ k : Fin (2 * n), μ k.val ^ 2 * b.repr u k ^ 2 ≤
          ∑ k : Fin (2 * n), (if k.val < n then μ k.val ^ 2 * b.repr u k ^ 2 else 0) +
          ∑ k : Fin (2 * n), μ n ^ 2 * b.repr u k ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hk
        · have : 0 ≤ μ n ^ 2 * b.repr u k ^ 2 := by positivity
          linarith
        · have h1 := hμ (not_lt.mp hk)
          have h2 : μ k.val ^ 2 ≤ μ n ^ 2 := pow_le_pow_left₀ (hμ0 _).le h1 2
          have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (b.repr u k))
          linarith
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log g0 g2)),
      ← Real.log_div (g0.trans_le g2).ne' g0.ne']
    apply Real.log_le_log (div_pos (g0.trans_le g2) g0)
    rw [div_le_iff₀ g0]
    have g4 : μ n ^ 2 * ‖u‖ ^ 2 = μ n ^ 2 / β * (β * ‖u‖ ^ 2) := by field_simp
    have g5 := mul_le_mul_of_nonneg_left g1 hM
    linarith
  · have hlt : n < 2 * n := by omega
    have h1 := le_ciSup (bdd W K Kc hβ) (b ⟨n, hlt⟩)
    refine le_trans (le_of_eq ?_) h1
    rw [hH, hG]
    have hb1 : ‖b ⟨n, hlt⟩‖ = 1 := b.orthonormal.1 _
    have s1 : ∑ k : Fin (2 * n), μ k.val ^ 2 * b.repr (b ⟨n, hlt⟩) k ^ 2 = μ n ^ 2 := by
      rw [Finset.sum_eq_single ⟨n, hlt⟩]
      · simp [b.repr_self]
      · intro k _ hk; simp [b.repr_self, PiLp.single_apply, hk]
      · simp
    have s2 : ∑ k : Fin (2 * n), (if k.val < n then μ k.val ^ 2 * b.repr (b ⟨n, hlt⟩) k ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · have : k ≠ ⟨n, hlt⟩ := by rintro rfl; simp at hk
        simp [b.repr_self, PiLp.single_apply, this]
      · rfl
    rw [s1, s2, hb1, one_pow, mul_one, zero_add, ← Real.log_div (by positivity) hβ.ne']
    rw [show (μ n ^ 2 + β) / β = 1 + μ n ^ 2 / β by field_simp; ring,
      abs_of_nonneg (Real.log_nonneg (by linarith))]

end P201014600

open P201014600 OMA.S_arxiv_2010_14600_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14600_c2.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _ W K Kc h L r hh h0 hr hL
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨C, hC⟩
      have h1 := hC 1 one_pos
      simp only [inv_one, mul_one] at h1
      exact family V W K Kc h L r hh h0 hr hL 1 one_pos C h1
    · rintro ⟨C, hC⟩
      refine ⟨C, fun β hβ => ?_⟩
      filter_upwards [hC] with j hj
      refine (dist_le (W j) (K j) (Kc j) hβ).trans ?_
      rw [div_eq_mul_inv, mul_right_comm]
      gcongr
    · rintro ⟨β, hβ, C, hC⟩
      exact family V W K Kc h L r hh h0 hr hL β hβ C hC
  · intro V _ _ _ n b s β W K Kc hn hs hβ hW hK hKc
    have hpi := Real.pi_pos
    let μ : ℕ → ℝ := fun k => ((((k : ℝ) + 1) * Real.pi) ^ 2) ^ (-s)
    have hμ : Antitone μ := by
      intro k l hkl
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      gcongr
    have h1 := spectral V n b β W K Kc hn hβ μ hμ (fun k => by positivity) hW hK hKc
    refine ⟨h1, ?_⟩
    rw [h1]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hM : 0 ≤ μ n ^ 2 / β := by positivity
    have h2 : Real.log (1 + μ n ^ 2 / β) ≤ μ n ^ 2 / β := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + μ n ^ 2 / β by linarith)
      linarith
    refine h2.trans ?_
    have h3 : μ n ^ 2 ≤ (2 / Real.pi) ^ (4 * s) * (1 / (2 * (n : ℝ))) ^ (4 * s) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have e1 : μ n ^ 2 = (1 / (((n : ℝ) + 1) * Real.pi)) ^ (4 * s) := by
        simp only [μ]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity)]
        congr 1; push_cast; ring
      rw [e1]
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [show 2 / Real.pi * (1 / (2 * (n : ℝ))) = 1 / (n * Real.pi) by field_simp]
      gcongr
      linarith
    have h4 : (1 / (2 * (n : ℝ))) ^ (4 * s) ≤ (1 / (2 * (n : ℝ))) ^ min (4 * s) 2 := by
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity) _ (min_le_left _ _)
      rw [div_le_one (by positivity)]; linarith
    have h5 : 0 ≤ (2 / Real.pi) ^ (4 * s) := by positivity
    rw [div_eq_mul_inv, mul_right_comm]
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h4 h5)
    gcongr
