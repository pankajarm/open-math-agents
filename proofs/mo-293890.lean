import OMAStatements.S_mo_293890
import Mathlib

-- Credit: @pankajarm

namespace OMA.X184w4A

open OMA.S_mo_293890

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gmk (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) : graphSubmodule dom op :=
  ⟨WithLp.toLp 2 ((u : H), op u), ⟨u, rfl⟩⟩

theorem gmk_surj (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (x : graphSubmodule dom op) :
    ∃ u, gmk dom op u = x := by
  obtain ⟨u, hu⟩ := x.2
  exact ⟨u, Subtype.ext hu⟩

theorem J_gmk (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphFstCLM dom op (gmk dom op u) = u := rfl

theorem D_gmk (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphSndCLM dom op (gmk dom op u) = op u := rfl

theorem G_inner (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (x y : graphSubmodule dom op) :
    inner ℂ x y = inner ℂ (graphFstCLM dom op x) (graphFstCLM dom op y)
      + inner ℂ (graphSndCLM dom op x) (graphSndCLM dom op y) := rfl

theorem G_inner_gmk (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) (y : graphSubmodule dom op) :
    inner ℂ (gmk dom op u) y = inner ℂ (u : H) (graphFstCLM dom op y)
      + inner ℂ (op u) (graphSndCLM dom op y) := rfl

theorem G_eq_zero (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (w : graphSubmodule dom op)
    (h : ∀ u, inner ℂ (gmk dom op u) w = 0) : w = 0 := by
  obtain ⟨u, rfl⟩ := gmk_surj dom op w
  have := h u
  exact inner_self_eq_zero.mp this

variable [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
  [CompleteSpace (graphSubmodule dom op)]

theorem p1a (t : H) : IsAdjointPair dom op
    (graphSndCLM dom op ((graphFstCLM dom op).adjoint t))
    (t - graphFstCLM dom op ((graphFstCLM dom op).adjoint t)) := by
  intro u
  have h := ContinuousLinearMap.adjoint_inner_right (graphFstCLM dom op) (gmk dom op u) t
  rw [J_gmk, G_inner_gmk] at h
  rw [inner_sub_right]
  linear_combination h

theorem p1b (t : H) (v : dom) (hv : IsAdjointPair dom op (op v) (t - (v : H))) :
    (v : H) = graphFstCLM dom op ((graphFstCLM dom op).adjoint t) := by
  set s := (graphFstCLM dom op).adjoint t
  have hw : gmk dom op v - s = 0 := by
    apply G_eq_zero
    intro u
    have h := ContinuousLinearMap.adjoint_inner_right (graphFstCLM dom op) (gmk dom op u) t
    rw [J_gmk, G_inner_gmk] at h
    have h2 := hv u
    rw [G_inner_gmk, map_sub, map_sub, J_gmk, D_gmk, inner_sub_right, inner_sub_right, h2,
      inner_sub_right]
    linear_combination (-1 : ℂ) * h
  have := congrArg (graphFstCLM dom op) hw
  rw [map_sub, J_gmk, map_zero] at this
  exact sub_eq_zero.mp this

theorem p1c (t : H) : IsAdjointPair dom op
    (t - graphSndCLM dom op ((graphSndCLM dom op).adjoint t))
    (graphFstCLM dom op ((graphSndCLM dom op).adjoint t)) := by
  intro u
  have h := ContinuousLinearMap.adjoint_inner_right (graphSndCLM dom op) (gmk dom op u) t
  rw [D_gmk, G_inner_gmk] at h
  rw [inner_sub_right]
  linear_combination (-1 : ℂ) * h

theorem p1d (t z : H) (h : IsAdjointPair dom op t z) :
    (graphSndCLM dom op).adjoint t = (graphFstCLM dom op).adjoint z := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨u, rfl⟩ := gmk_surj dom op x
  rw [ContinuousLinearMap.adjoint_inner_right (graphSndCLM dom op),
    ContinuousLinearMap.adjoint_inner_right (graphFstCLM dom op), D_gmk, J_gmk]
  exact h u


theorem p2 (hSA : IsSelfAdjointOp dom op) (t : H) :
    (∃ (v : dom) (hv : op v ∈ dom),
      (v : H) = graphFstCLM dom op ((graphFstCLM dom op).adjoint t) ∧
      (v : H) + op ⟨op v, hv⟩ = t ∧
      ∀ (w : dom) (hw : op w ∈ dom), (w : H) + op ⟨op w, hw⟩ = t → w = v) ∧
    graphFstCLM dom op ((graphSndCLM dom op).adjoint t) =
      graphSndCLM dom op ((graphFstCLM dom op).adjoint t) := by
  obtain ⟨u0, hu0⟩ := gmk_surj dom op ((graphFstCLM dom op).adjoint t)
  have ha := p1a dom op t
  rw [← hu0, J_gmk, D_gmk] at ha
  obtain ⟨hy, hop⟩ := hSA.2 _ _ ha
  refine ⟨⟨u0, hy, by rw [← hu0, J_gmk], by rw [hop]; abel, ?_⟩, ?_⟩
  · intro w hw hwt
    have hpair : IsAdjointPair dom op (op w) (t - (w : H)) := by
      intro u
      rw [hSA.1 u ⟨op w, hw⟩]
      congr 1
      rw [← hwt]
      abel
    have := p1b dom op t w hpair
    rw [← hu0, J_gmk] at this
    exact Subtype.ext this
  · have hD : (graphSndCLM dom op).adjoint t = gmk dom op ⟨op u0, hy⟩ := by
      apply ext_inner_left ℂ
      intro x
      obtain ⟨u, rfl⟩ := gmk_surj dom op x
      rw [ContinuousLinearMap.adjoint_inner_right (graphSndCLM dom op), D_gmk, G_inner_gmk,
        J_gmk, D_gmk, hop]
      show _ = inner ℂ (u : H) (op u0) + _
      rw [← hSA.1 u u0, ← inner_add_right]
      congr 1
      abel
    rw [hD, J_gmk, ← hu0, D_gmk]

end OMA.X184w4A

namespace OMA.X184w4A

open OMA.S_mo_293890

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)

theorem p3 (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H))))
    (hsym : IsSymmetricOp dom op) :
    (IsSelfAdjointOp dom op ↔
      ∀ t : H, ∃ (v : dom) (hv : op v ∈ dom), (v : H) + op ⟨op v, hv⟩ = t) := by
  have : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
  constructor
  · intro hSA t
    obtain ⟨⟨v, hv, -, h, -⟩, -⟩ := p2 dom op hSA t
    exact ⟨v, hv, h⟩
  · intro hsurj
    refine ⟨hsym, ?_⟩
    have hp : ∀ s : H, ∃ w : dom, op w + Complex.I • (w : H) = s := by
      intro s
      obtain ⟨v, hv, hvs⟩ := hsurj s
      refine ⟨⟨op v, hv⟩ - Complex.I • v, ?_⟩
      rw [map_sub, map_smul]
      simp only [Submodule.coe_sub, Submodule.coe_smul, smul_sub, smul_smul,
        Complex.I_mul_I]
      rw [← hvs]
      module
    have hm : ∀ s : H, ∃ w : dom, op w - Complex.I • (w : H) = s := by
      intro s
      obtain ⟨v, hv, hvs⟩ := hsurj s
      refine ⟨⟨op v, hv⟩ + Complex.I • v, ?_⟩
      rw [map_add, map_smul]
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul,
        Complex.I_mul_I]
      rw [← hvs]
      module
    intro y z hyz
    obtain ⟨w, hw⟩ := hm (z - Complex.I • y)
    have horth : ∀ u : dom, inner ℂ (op u + Complex.I • (u : H)) (y - (w : H)) = 0 := by
      intro u
      have h1 := hyz u
      have h2 := hsym u w
      have h3 : op w = z - Complex.I • y + Complex.I • (w : H) := by rw [← hw]; abel
      rw [h3] at h2
      simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_add_right,
        inner_sub_right, inner_smul_right, Complex.conj_I] at h1 h2 ⊢
      linear_combination h1 - h2
    obtain ⟨u, hu⟩ := hp (y - (w : H))
    have h0 := horth u
    rw [hu, inner_self_eq_zero, sub_eq_zero] at h0
    have hyd : y ∈ dom := h0 ▸ w.2
    refine ⟨hyd, ?_⟩
    have hww : (⟨y, hyd⟩ : dom) = w := Subtype.ext h0
    rw [hww]
    have h3 : op w = z - Complex.I • y + Complex.I • (w : H) := by rw [← hw]; abel
    rw [h3, h0]
    abel

end OMA.X184w4A

namespace OMA.X184w4B

open OMA.S_mo_293890

abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

def shF (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

theorem shF_mem (x : L2) : Memℓp (shF x) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have h := (lp.memℓp x).summable two_toReal_pos
  exact (summable_nat_add_iff 1).mp h

noncomputable def shL : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨shF x, shF_mem x⟩
  map_add' x y := by
    apply lp.ext
    funext n
    show shF (⇑(x + y)) n = shF x n + shF y n
    cases n <;> simp [shF]
  map_smul' c x := by
    apply lp.ext
    funext n
    cases n <;> simp [shF]

theorem shL_zero (x : L2) : shL x 0 = 0 := rfl

theorem shL_succ (x : L2) (n : ℕ) : shL x (n + 1) = x n := rfl

theorem shL_norm (x : L2) : ‖shL x‖ = ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_toReal_pos (shL x)
  have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
  have hs := (lp.memℓp (shL x)).summable two_toReal_pos
  rw [hs.tsum_eq_zero_add] at h1
  simp only [shL_zero, shL_succ, norm_zero] at h1
  rw [← h2] at h1
  have h3 : ‖shL x‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
    have : (2 : ENNReal).toReal = 2 := by norm_num
    rw [this] at h1
    rw [h1]
    simp
  rw [Real.rpow_two, Real.rpow_two] at h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

noncomputable def S : L2 →ₗᵢ[ℂ] L2 := ⟨shL, shL_norm⟩

theorem S_apply (x : L2) : S x = shL x := rfl

theorem const_zero (x : L2) (c : ℂ) (h : ∀ n, x n = c) : c = 0 := by
  have hs := (lp.memℓp x).summable two_toReal_pos
  have ht := hs.tendsto_atTop_zero
  simp only [h] at ht
  have h0 := tendsto_nhds_unique tendsto_const_nhds ht
  have hne : (2 : ENNReal).toReal ≠ 0 := by norm_num
  rw [Real.rpow_eq_zero (norm_nonneg _) hne] at h0
  exact norm_eq_zero.mp h0

noncomputable def A : L2 →ₗ[ℂ] L2 := LinearMap.id - S.toLinearMap

noncomputable def B : L2 →ₗ[ℂ] L2 := Complex.I • (LinearMap.id + S.toLinearMap)

theorem A_apply (x : L2) : A x = x - S x := rfl

theorem B_apply (x : L2) : B x = Complex.I • (x + S x) := rfl

theorem A_eval0 (x : L2) : A x 0 = x 0 := by
  rw [A_apply, lp.coeFn_sub, Pi.sub_apply, S_apply, shL_zero, sub_zero]

theorem A_evals (x : L2) (n : ℕ) : A x (n + 1) = x (n + 1) - x n := by
  rw [A_apply, lp.coeFn_sub, Pi.sub_apply, S_apply, shL_succ]

theorem B_eval0 (x : L2) : B x 0 = Complex.I * x 0 := by
  rw [B_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, S_apply, shL_zero,
    add_zero, smul_eq_mul]

theorem A_inj : Function.Injective A := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : ∀ n, x n = 0 := by
    intro n
    induction n with
    | zero => rw [← A_eval0, hx]; rfl
    | succ n ih =>
      have := A_evals x n
      rw [hx] at this
      have h' : (0 : L2) (n + 1) = 0 := rfl
      rw [h', ih] at this
      linear_combination -this
  apply lp.ext
  funext n
  exact h0 n

noncomputable def dom : Submodule ℂ L2 := LinearMap.range A

noncomputable def eA : L2 ≃ₗ[ℂ] dom := LinearEquiv.ofInjective A A_inj

noncomputable def op : dom →ₗ[ℂ] L2 := B ∘ₗ eA.symm.toLinearMap

theorem eA_coe (x : L2) : ((eA x : dom) : L2) = A x := rfl

theorem op_eA (x : L2) : op (eA x) = B x := by
  simp [op]

theorem dom_cases (u : dom) : ∃ x, u = eA x := ⟨eA.symm u, by simp⟩

theorem single_shift (n : ℕ) : S (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + 1) (1 : ℂ) := by
  apply lp.ext
  funext k
  rw [S_apply]
  cases k with
  | zero => rw [shL_zero, lp.single_apply]; simp
  | succ k => rw [shL_succ, lp.single_apply, lp.single_apply]; simp [Pi.single_apply]

theorem dense_dom : Dense (dom : Set L2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  have hstep : ∀ n, y (n + 1) = y n := by
    intro n
    have := hy (A (lp.single 2 n 1)) (LinearMap.mem_range_self A _)
    rw [A_apply, single_shift, inner_sub_left, lp.inner_single_left, lp.inner_single_left] at this
    simp at this
    linear_combination -this
  have hc : ∀ n, y n = y 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  have := const_zero y (y 0) hc
  apply lp.ext
  funext n
  rw [hc n, this]
  rfl

theorem sym_op : IsSymmetricOp dom op := by
  intro u v
  obtain ⟨x, rfl⟩ := dom_cases u
  obtain ⟨y, rfl⟩ := dom_cases v
  rw [op_eA, op_eA, eA_coe, eA_coe, A_apply, A_apply, B_apply, B_apply]
  have hS : inner ℂ (S x) (S y) = inner ℂ x y := S.inner_map_map x y
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.conj_I, hS]
  ring

noncomputable def fLin : L2 →ₗ[ℂ] WithLp 2 (L2 × L2) :=
  (WithLp.linearEquiv 2 ℂ (L2 × L2)).symm.toLinearMap ∘ₗ A.prod B

theorem fLin_apply (x : L2) : fLin x = WithLp.toLp 2 (A x, B x) := rfl

theorem fLin_norm (x : L2) : ‖fLin x‖ = 2 * ‖x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (fLin x)
  have hp := parallelogram_law_with_norm ℂ x (S x)
  have e1 : (fLin x).fst = x - S x := rfl
  have e2 : (fLin x).snd = Complex.I • (x + S x) := rfl
  rw [e1, e2, norm_smul, Complex.norm_I, one_mul] at h
  rw [S.norm_map] at hp
  have h4 : ‖fLin x‖ ^ 2 = (2 * ‖x‖) ^ 2 := by nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h4

noncomputable def fC : L2 →L[ℂ] WithLp 2 (L2 × L2) :=
  LinearMap.mkContinuous fLin 2 (fun x => (fLin_norm x).le)

theorem graph_eq : (graphSubmodule dom op : Set (WithLp 2 (L2 × L2))) = Set.range fC := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := dom_cases u
    refine ⟨x, ?_⟩
    show fLin x = WithLp.toLp 2 (((eA x : dom) : L2), op (eA x))
    rw [fLin_apply, op_eA, eA_coe]
  · rintro ⟨x, rfl⟩
    refine ⟨eA x, ?_⟩
    show WithLp.toLp 2 (((eA x : dom) : L2), op (eA x)) = fLin x
    rw [fLin_apply, op_eA, eA_coe]

theorem graph_closed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (L2 × L2))) := by
  rw [graph_eq]
  have hanti : AntilipschitzWith (1 / 2 : NNReal) fC := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    show ‖x‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖fLin x‖
    rw [fLin_norm]
    push_cast
    linarith
  exact hanti.isClosed_range fC.uniformContinuous

theorem e0_pair : IsAdjointPair dom op (lp.single 2 0 (1 : ℂ)) (-Complex.I • lp.single 2 0 (1 : ℂ)) := by
  intro u
  obtain ⟨x, rfl⟩ := dom_cases u
  rw [op_eA, eA_coe, inner_smul_right, lp.inner_single_right, lp.inner_single_right, B_eval0,
    A_eval0]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_I]
  ring

theorem not_sa : ¬ IsSelfAdjointOp dom op := by
  intro h
  obtain ⟨hy, -⟩ := h.2 _ _ e0_pair
  obtain ⟨x, hx⟩ := hy
  have h0 : x 0 = 1 := by
    rw [← A_eval0, hx, lp.single_apply_self]
  have hs : ∀ n, x (n + 1) = x n := by
    intro n
    have := A_evals x n
    rw [hx, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n)] at this
    linear_combination (-1 : ℂ) * this
  have hc : ∀ n, x n = 1 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs, ih]
  exact one_ne_zero (const_zero x 1 hc)

end OMA.X184w4B

theorem OMA.X184w4B.part4 :
    (∃ (dom : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2))
        (op : dom →ₗ[ℂ] (lp (fun _ : ℕ => ℂ) 2))
        (hclosed : IsClosed (OMA.S_mo_293890.graphSubmodule dom op : Set (WithLp 2
          ((lp (fun _ : ℕ => ℂ) 2) × (lp (fun _ : ℕ => ℂ) 2))))),
      let _ : CompleteSpace (OMA.S_mo_293890.graphSubmodule dom op) := hclosed.completeSpace_coe
      Dense (dom : Set (lp (fun _ : ℕ => ℂ) 2)) ∧
      OMA.S_mo_293890.IsSymmetricOp dom op ∧
      ¬ OMA.S_mo_293890.IsSelfAdjointOp dom op ∧
      (∃ t : lp (fun _ : ℕ => ℂ) 2,
        ∀ (v : dom) (hv : op v ∈ dom), (v : lp (fun _ : ℕ => ℂ) 2) + op ⟨op v, hv⟩ ≠ t) ∧
      ∃ T : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] OMA.S_mo_293890.graphSubmodule dom op,
        ∀ (s : OMA.S_mo_293890.graphSubmodule dom op) (t : lp (fun _ : ℕ => ℂ) 2),
          inner ℂ (OMA.S_mo_293890.graphSndCLM dom op s) t = inner ℂ s (T t)) := by
  refine ⟨OMA.X184w4B.dom, OMA.X184w4B.op, OMA.X184w4B.graph_closed, ?_⟩
  intro inst
  refine ⟨OMA.X184w4B.dense_dom, OMA.X184w4B.sym_op, OMA.X184w4B.not_sa, ?_, ?_⟩
  · have h := (OMA.X184w4A.p3 _ _ OMA.X184w4B.graph_closed OMA.X184w4B.sym_op).not.mp
      OMA.X184w4B.not_sa
    push Not at h
    exact h
  · refine ⟨ContinuousLinearMap.adjoint (OMA.S_mo_293890.graphSndCLM _ _), ?_⟩
    intro s t
    rw [ContinuousLinearMap.adjoint_inner_right]

theorem OMA.solution : type_of% @OMA.S_mo_293890.main := by
  refine ⟨?_, ?_, ?_, OMA.X184w4B.part4⟩
  · intro H _ _ _ dom op hclosed inst J D Jstar Dstar
    refine ⟨LinearMap.mkContinuous_norm_le _ zero_le_one _,
      LinearMap.mkContinuous_norm_le _ zero_le_one _,
      fun t => ⟨OMA.X184w4A.p1a dom op t, fun v hv => OMA.X184w4A.p1b dom op t v hv⟩,
      fun t => OMA.X184w4A.p1c dom op t, fun t z h => OMA.X184w4A.p1d dom op t z h⟩
  · intro H _ _ _ dom op hclosed hSA inst J D Jstar Dstar t
    exact OMA.X184w4A.p2 dom op hSA t
  · intro H _ _ _ dom op hclosed hsym
    exact OMA.X184w4A.p3 dom op hclosed hsym
