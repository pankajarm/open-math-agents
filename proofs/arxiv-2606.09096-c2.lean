import OMAStatements.S_arxiv_2606_09096_c2
import Mathlib

open OMA.S_arxiv_2606_09096_c2 Filter Topology
open scoped InnerProductSpace

namespace HilbertPolyaW

theorem ne_one_of_zero {s : ℂ} (h : riemannZeta s = 0) : s ≠ 1 := by
  rintro rfl; exact riemannZeta_one_ne_zero h

theorem rh_of_real (h : ∀ γ ∈ ordinates, γ.im = 0) : RiemannHypothesis := by
  intro s hs hn _
  have e : 1 / 2 + Complex.I * (-Complex.I * (s - 1 / 2)) = s := by
    linear_combination (-(s - 1/2)) * Complex.I_sq
  have := h (-Complex.I * (s - 1 / 2)) ⟨by rw [e]; exact hs, by rw [e]; exact hn⟩
  simp at this
  linarith

theorem real_of_rh (h : RiemannHypothesis) {γ : ℂ} (hγ : γ ∈ ordinates) : γ.im = 0 := by
  have := h _ hγ.1 hγ.2 (ne_one_of_zero hγ.1)
  simpa using this

theorem eig_real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) {μ : ℂ} (hμ : μ ∈ eigenvalues T) : μ.im = 0 := by
  obtain ⟨x, hx, he⟩ := hμ
  have hd := hT.dense_domain
  have hf : T.IsFormalAdjoint T := by
    have := LinearPMap.adjoint_isFormalAdjoint hd
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at this
  have h1 := hf x x
  rw [he, inner_smul_left, inner_smul_right] at h1
  have h2 := mul_right_cancel₀ (inner_self_ne_zero.mpr hx) h1
  exact Complex.conj_eq_iff_im.mp h2

section Diag
variable {ι : Type} (w : ι → ℝ)

noncomputable abbrev L (ι : Type) := lp (fun _ : ι => ℂ) 2

theorem mem_iff (f : ι → ℂ) : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]; norm_num

noncomputable def dom : Submodule ℂ (L ι) where
  carrier := {x | Memℓp (fun i => (w i : ℂ) * x i) 2}
  zero_mem' := by
    have : (fun i => (w i : ℂ) * (0 : L ι) i) = 0 := by ext i; simp
    simp only [Set.mem_ofPred_eq, this]; exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    have : (fun i => (w i : ℂ) * (x + y) i) = (fun i => (w i : ℂ) * x i) + fun i => (w i : ℂ) * y i := by
      ext i; simp [mul_add]
    simp only [Set.mem_ofPred_eq, this]; exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    have : (fun i => (w i : ℂ) * (c • x) i) = c • fun i => (w i : ℂ) * x i := by
      ext i; simp; ring
    simp only [Set.mem_ofPred_eq, this]; exact Memℓp.const_smul hx c

noncomputable def D : L ι →ₗ.[ℂ] L ι where
  domain := dom w
  toFun :=
    { toFun := fun x => ⟨fun i => (w i : ℂ) * x.1 i, x.2⟩
      map_add' := fun x y => by
        ext i; exact mul_add _ _ _
      map_smul' := fun c x => by ext i; simp; ring }

theorem D_apply (x : (D w).domain) (i : ι) : (D w x) i = (w i : ℂ) * x.1 i := rfl

variable [DecidableEq ι]

theorem single_mem (i : ι) (c : ℂ) : lp.single 2 i c ∈ (D w).domain := by
  change Memℓp _ 2
  rw [mem_iff]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj => ?_
  simp only [Finset.mem_singleton] at hj
  rw [lp.single_apply_ne _ _ _ hj]; simp

theorem D_dense : Dense ((D w).domain : Set (L ι)) := by
  intro x
  have h := lp.hasSum_single (p := 2) (by norm_num) x
  exact mem_closure_of_tendsto h (Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => single_mem w i _)

theorem D_formal : (D w).IsFormalAdjoint (D w) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [D_apply, D_apply]
  simp; ring

theorem D_sa : IsSelfAdjoint (D w) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((D_formal w).le_adjoint (D_dense w))
  have key : ∀ y : (D w).adjoint.domain, ∀ i, ((D w).adjoint y) i = (w i : ℂ) * y.1 i := by
    intro y i
    have h := LinearPMap.adjoint_isFormalAdjoint (D_dense w) y ⟨_, single_mem w i 1⟩
    have h2 : (D w ⟨_, single_mem w i 1⟩ : L ι) = lp.single 2 i (w i : ℂ) := by
      ext j
      rw [D_apply]
      by_cases hj : j = i
      · subst hj; simp
      · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, mul_zero]
    rw [h2, lp.inner_single_right, lp.inner_single_right] at h
    have h := congrArg (starRingEnd ℂ) h
    simpa using h
  refine ⟨fun y hy => ?_, fun y z hyz => ?_⟩
  · change Memℓp _ 2
    have : (fun i => (w i : ℂ) * y i) = ((D w).adjoint ⟨y, hy⟩ : L ι) := by
      ext i; exact (key ⟨y, hy⟩ i).symm
    rw [this]; exact lp.memℓp _
  · ext i; rw [key, D_apply, hyz]

theorem D_eig : eigenvalues (D w) = Set.range fun i => (w i : ℂ) := by
  ext μ
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨i, hi⟩ : ∃ i, (x : L ι) i ≠ 0 := by
      by_contra hh; push Not at hh; exact hx (by ext i; simpa using hh i)
    refine ⟨i, ?_⟩
    have := congrArg (fun f : L ι => f i) he
    simp only [D_apply] at this
    exact mul_right_cancel₀ hi (by simpa using this)
  · rintro ⟨i, rfl⟩
    refine ⟨⟨_, single_mem w i 1⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun f : L ι => f i) h
      simp at this
    · ext j
      rw [D_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; rfl
      · rw [lp.single_apply_ne _ _ _ hj, mul_zero, mul_zero]

omit [DecidableEq ι] in
theorem cut_mem (a : ℝ) (x : L ι) : Memℓp (fun i => ((if |w i| ≤ a then w i else 0 : ℝ) : ℂ) * x i) 2 := by
  rw [mem_iff]
  have hx := ((mem_iff _).mp (lp.memℓp x)).mul_left (a ^ 2)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hx
  rw [norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  split_ifs with h
  · exact sq_le_sq' (by linarith [neg_abs_le (w i)]) ((le_abs_self _).trans h)
  · rw [zero_pow two_ne_zero]; exact sq_nonneg a

noncomputable def Slin (a : ℝ) : L ι →ₗ[ℂ] L ι where
  toFun := fun x => ⟨fun i => ((if |w i| ≤ a then w i else 0 : ℝ) : ℂ) * x i, cut_mem w a x⟩
  map_add' := fun x y => by
        ext i; exact mul_add _ _ _
  map_smul' := fun c x => by ext i; simp; ring

omit [DecidableEq ι] in
theorem Slin_apply (a : ℝ) (x : L ι) (i : ι) :
    (Slin w a x) i = ((if |w i| ≤ a then w i else 0 : ℝ) : ℂ) * x i := rfl

omit [DecidableEq ι] in
theorem Slin_sym (a : ℝ) : (Slin w a).IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [Slin_apply, Slin_apply]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

noncomputable def S (a : ℝ) : L ι →L[ℂ] L ι := (Slin_sym w a).toSelfAdjoint.1

omit [DecidableEq ι] in
theorem S_apply (a : ℝ) (x : L ι) (i : ι) :
    (S w a x) i = ((if |w i| ≤ a then w i else 0 : ℝ) : ℂ) * x i := rfl

omit [DecidableEq ι] in
theorem S_tendsto (x : (D w).domain) : Tendsto (fun a => S w a x) atTop (𝓝 (D w x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hy := (mem_iff _).mp (lp.memℓp (D w x))
  have hsq : ∀ a, ‖S w a x - D w x‖ ^ 2 = ∑' i, ‖(S w a x - D w x) i‖ ^ 2 := fun a => by
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (S w a x - D w x)
    simpa using this
  have hlim : Tendsto (fun a => ∑' i, ‖(S w a x - D w x) i‖ ^ 2) atTop (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hy (fun i => ?_) (Eventually.of_forall fun a i => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |w i|] with a ha
      have : (S w a x - D w x) i = 0 := by
        rw [lp.coeFn_sub, Pi.sub_apply, S_apply, D_apply, if_pos ha]; ring
      rw [this]; simp
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [lp.coeFn_sub, Pi.sub_apply, S_apply, D_apply]
      split_ifs <;> simp <;> positivity
  rw [tsum_zero] at hlim
  have h2 := hlim.sqrt
  simp only [Real.sqrt_zero] at h2
  refine h2.congr fun a => ?_
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem S_eig (a : ℝ) (μ : ℂ) (hμ : μ ≠ 0) :
    (∃ x : L ι, x ≠ 0 ∧ S w a x = μ • x) ↔ ∃ i, (w i : ℂ) = μ ∧ ‖μ‖ ≤ a := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨i, hi⟩ : ∃ i, (x : L ι) i ≠ 0 := by
      by_contra hh; push Not at hh; exact hx (by ext i; simpa using hh i)
    have := congrArg (fun f : L ι => f i) he
    simp only [S_apply] at this
    have := mul_right_cancel₀ hi (by simpa using this)
    split_ifs at this with h
    · refine ⟨i, this, ?_⟩
      rw [← this, Complex.norm_real]; exact h
    · exact absurd (by simpa using this.symm) hμ
  · rintro ⟨i, rfl, hi⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at hi
    refine ⟨lp.single 2 i 1, ?_, ?_⟩
    · intro h
      have := congrArg (fun f : L ι => f i) h
      simp at this
    · ext j
      rw [S_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; rw [if_pos hi]
      · rw [lp.single_apply_ne _ _ _ hj, mul_zero, mul_zero]

end Diag

end HilbertPolyaW

open HilbertPolyaW

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096_c2.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro H _ _ _ T hT he
    exact rh_of_real fun γ hγ => eig_real T hT (by rw [he]; exact hγ)
  · intro hRH
    let w : ordinates → ℝ := fun γ => γ.1.re
    have hw : ∀ γ : ordinates, ((w γ : ℝ) : ℂ) = γ.1 := fun γ =>
      Complex.ext (by simp [w]) (by simp [real_of_rh hRH γ.2])
    refine ⟨L ordinates, inferInstance, inferInstance, inferInstance, D w, S w, D_sa w, ?_,
      fun a => (Slin_sym w a).toSelfAdjoint.2, fun a μ hμ => ?_, S_tendsto w⟩
    · rw [D_eig]
      ext μ
      constructor
      · rintro ⟨γ, rfl⟩; simp only [hw]; exact γ.2
      · intro h; exact ⟨⟨μ, h⟩, hw _⟩
    · rw [S_eig w a μ hμ]
      constructor
      · rintro ⟨γ, h1, h2⟩; rw [hw] at h1; exact ⟨h1 ▸ γ.2, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨μ, h1⟩, hw _, h2⟩
