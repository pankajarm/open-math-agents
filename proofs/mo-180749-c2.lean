import OMAStatements.S_mo_180749_c2
import Mathlib

namespace P180749
open OMA.S_mo_180749_c2 MeasureTheory

noncomputable def delta (n : ℕ) : Bil n := innerSL ℝ

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
noncomputable local instance j1 : SeminormedAddCommGroup (F →L[ℝ] G) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
noncomputable local instance j2 : NormedAddCommGroup (F →L[ℝ] G) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance j3 : NormedSpace ℝ (F →L[ℝ] G) := ContinuousLinearMap.toNormedSpace

lemma onb {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ u v, b u v = b v u) (hp : ∀ u, u ≠ 0 → 0 < b u u) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V, ∀ i j, b (e i) (e j) = if i = j then 1 else 0 := by
  let c : InnerProductSpace.Core ℝ V :=
    { inner := fun u v => b u v
      conj_inner_symm := fun u v => by simp [hs u v]
      re_inner_nonneg := fun u => by
        by_cases h : u = 0
        · simp [h]
        · simpa using (hp u h).le
      add_left := fun u v w => by simp
      smul_left := fun u v r => by simp
      definite := fun u h => by
        by_contra h'
        exact (hp u h').ne' h }
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c.toCore
  refine ⟨(stdOrthonormalBasis ℝ V).toBasis, fun i j => ?_⟩
  have := (orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ V).orthonormal) i j
  exact this

lemma lin {n : ℕ} (b : Bil n) (hs : ∀ u v, b u v = b v u) (hp : ∀ u, u ≠ 0 → 0 < b u u) :
    ∃ A : Sp n ≃L[ℝ] Sp n, ∀ u v, b (A u) (A v) = inner ℝ u v := by
  obtain ⟨e, he⟩ := onb (V := Sp n) ((ContinuousLinearMap.coeLM ℝ).comp b.toLinearMap) hs hp
  have hn : Module.finrank ℝ (Sp n) = n := by simp
  let e' := e.reindex (finCongr hn)
  let s := (EuclideanSpace.basisFun (Fin n) ℝ)
  let A := (s.toBasis.equiv e' (Equiv.refl _)).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  have h : (((ContinuousLinearMap.coeLM ℝ).comp b.toLinearMap).compl₁₂
      A.toLinearEquiv.toLinearMap A.toLinearEquiv.toLinearMap)
      = ((ContinuousLinearMap.coeLM ℝ).comp (delta n).toLinearMap) := by
    refine s.toBasis.ext fun i => s.toBasis.ext fun j => ?_
    have h1 : ∀ i, A (s i) = e' i := fun i => by
      have := s.toBasis.equiv_apply i e' (Equiv.refl _)
      show (s.toBasis.equiv e' (Equiv.refl _)) (s i) = _
      simpa using this
    have h2 := (orthonormal_iff_ite.1 s.orthonormal) i j
    have h3 := he ((finCongr hn).symm i) ((finCongr hn).symm j)
    have h4 : b (A (s i)) (A (s j)) = inner ℝ (s i) (s j) := by
      rw [h1, h1, h2]
      simpa [e'] using h3
    exact h4
  intro u v
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

/-- The quadratic correction: `T w u v = <Q w u, v> + <u, Q w v>` with `Q` symmetric. -/
lemma quad {n : ℕ} (T : Sp n →L[ℝ] Bil n) (hT : ∀ w u v, T w u v = T w v u) :
    ∃ Q : Sp n →L[ℝ] Sp n →L[ℝ] Sp n, (∀ u v, Q u v = Q v u) ∧
      ∀ w u v, inner ℝ (Q w u) v + inner ℝ u (Q w v) = T w u v := by
  let q : Sp n → Sp n → Sp n := fun w u => ∑ i, ((1/2 : ℝ) * (T w u (EuclideanSpace.basisFun (Fin n) ℝ i)
    + T u w (EuclideanSpace.basisFun (Fin n) ℝ i) - T (EuclideanSpace.basisFun (Fin n) ℝ i) w u)) •
      EuclideanSpace.basisFun (Fin n) ℝ i
  have hq : ∀ w u v, inner ℝ (q w u) v = (1/2 : ℝ) * (T w u v + T u w v - T v w u) := by
    intro w u v
    have hv := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    conv_rhs => rw [← hv]
    simp only [q, sum_inner, inner_smul_left, map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, OrthonormalBasis.repr_apply_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conj_trivial]
    ring
  let L : Sp n →ₗ[ℝ] Sp n →ₗ[ℝ] Sp n := LinearMap.mk₂ ℝ q
    (fun a b c => ext_inner_right ℝ fun v => by rw [inner_add_left]; simp only [hq]; simp; ring)
    (fun r b c => ext_inner_right ℝ fun v => by rw [inner_smul_left]; simp only [hq]; simp; ring)
    (fun a b c => ext_inner_right ℝ fun v => by rw [inner_add_left]; simp only [hq]; simp; ring)
    (fun r b c => ext_inner_right ℝ fun v => by rw [inner_smul_left]; simp only [hq]; simp; ring)
  let Q : Sp n →L[ℝ] Sp n →L[ℝ] Sp n :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)
  have hQ : ∀ u v, Q u v = q u v := fun u v => rfl
  refine ⟨Q, fun u v => ext_inner_right ℝ fun z => ?_, fun w u v => ?_⟩
  · rw [hQ, hQ, hq, hq, hT z u v]; ring
  · rw [real_inner_comm, hQ, hQ, real_inner_comm, hq, real_inner_comm, hq, hT w v u, hT u w v, hT v w u,
      hT u v w, hT v u w]; ring

lemma cdflip {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F →L[ℝ] G →L[ℝ] ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun x => (f x).flip) x :=
  (ContinuousLinearMap.flipₗᵢ ℝ F G ℝ).contDiff.contDiffAt.comp x hf

lemma key {n : ℕ} (U : Set (Sp n)) (g : Sp n → Bil n) (P : Sp n) (hU : IsOpen U) (hP : P ∈ U)
    (hg : ContDiffOn ℝ 2 g U) (hs : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hp : ∀ y ∈ U, ∀ u, u ≠ 0 → 0 < g y u u) :
    ∃ F : Sp n → Sp n, ContDiff ℝ ⊤ F ∧ F 0 = P ∧ (∃ A : Sp n ≃L[ℝ] Sp n, HasFDerivAt F (A : Sp n →L[ℝ] Sp n) 0) ∧
      ContDiffAt ℝ 2 (pull g F) 0 ∧ pull g F 0 = delta n ∧ fderiv ℝ (pull g F) 0 = 0 := by
  obtain ⟨A, hA⟩ := lin (g P) (hs P hP) (hp P hP)
  have hgP : ContDiffAt ℝ 2 g P := hg.contDiffAt (hU.mem_nhds hP)
  have hgd : HasFDerivAt g (fderiv ℝ g P) P := (hgP.differentiableAt (by norm_num)).hasFDerivAt
  have hsym : ∀ w u v, fderiv ℝ g P w u v = fderiv ℝ g P w v u := by
    intro w u v
    have h1 := (hgd.clm_apply (hasFDerivAt_const u P)).clm_apply (hasFDerivAt_const v P)
    have h2 := (hgd.clm_apply (hasFDerivAt_const v P)).clm_apply (hasFDerivAt_const u P)
    have h3 := h1.congr_of_eventuallyEq (f₁ := fun y => g y v u)
      (Filter.eventually_of_mem (hU.mem_nhds hP) fun y hy => hs y hy v u)
    have := DFunLike.congr_fun (h3.unique h2) w
    simpa using this
  let a : Sp n →L[ℝ] Sp n := A
  let T : Sp n →L[ℝ] Bil n := LinearMap.toContinuousLinearMap
    { toFun := fun w => (fderiv ℝ g P (a w)).bilinearComp a a
      map_add' := fun x y => by ext; simp
      map_smul' := fun r y => by ext; simp }
  have hTa : ∀ w u v, T w u v = fderiv ℝ g P (A w) (A u) (A v) := fun w u v => rfl
  obtain ⟨Q, hQs, hQ⟩ := quad T (fun w u v => by rw [hTa, hTa, hsym])
  let F : Sp n → Sp n := fun x => P + A (x - (1/2 : ℝ) • Q x x)
  let D : Sp n → Sp n →L[ℝ] Sp n := fun x => a.comp (ContinuousLinearMap.id ℝ _ - Q x)
  have hFD : ∀ x, HasFDerivAt F (D x) x := by
    intro x
    have h1 : HasFDerivAt (fun x => Q x x) _ x := (Q.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
    have h2 := (a.hasFDerivAt.comp x ((hasFDerivAt_id x).sub (h1.const_smul (1/2 : ℝ)))).const_add P
    refine h2.congr_fderiv ?_
    ext1 u
    simp only [D, ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply, id]
    rw [hQs u x, ← two_smul ℝ (Q x u), smul_smul]
    norm_num
  have hF0 : F 0 = P := by simp [F]
  have hfd : fderiv ℝ F = D := funext fun x => (hFD x).fderiv
  have hFc : ContDiff ℝ ⊤ F := by
    refine contDiff_const.add (A.contDiff.comp (contDiff_id.sub (ContDiff.const_smul (1/2 : ℝ) ?_)))
    exact Q.contDiff.clm_apply contDiff_id
  have hDc : ContDiff ℝ 2 D := contDiff_const.clm_comp (contDiff_const.sub Q.contDiff)
  have hpull : pull g F = fun x => (((g (F x)).comp (D x)).flip.comp (D x)).flip := by
    funext x; unfold pull; rw [hfd]; rfl
  have hc : ContDiffAt ℝ 2 (pull g F) 0 := by
    rw [hpull]
    have hgP' : ContDiffAt ℝ 2 g (F 0) := by rw [hF0]; exact hgP
    have h1 : ContDiffAt ℝ 2 (fun x => g (F x)) 0 :=
      hgP'.comp 0 (hFc.contDiffAt.of_le le_top)
    have h2 := h1.clm_comp hDc.contDiffAt
    exact cdflip ((cdflip h2).clm_comp hDc.contDiffAt)
  have hval : ∀ x u v, pull g F x u v = g (F x) (D x u) (D x v) := by
    intro x u v; unfold pull; rw [hfd]; rfl
  have hD0 : ∀ u, D 0 u = A u := fun u => by simp [D, a]
  refine ⟨F, hFc, hF0, ⟨A, (hFD 0).congr_fderiv (by ext1 u; exact hD0 u)⟩, hc, ?_, ?_⟩
  · ext1 u; ext1 v
    rw [hval, hF0, hD0, hD0, hA]; rfl
  · have hpd := (hc.differentiableAt (by norm_num)).hasFDerivAt
    ext1 w; ext1 u; ext1 v
    have h1 := (hpd.clm_apply (hasFDerivAt_const u 0)).clm_apply (hasFDerivAt_const v 0)
    have hDd : HasFDerivAt D (-((ContinuousLinearMap.compL ℝ (Sp n) (Sp n) (Sp n) a).comp Q)) 0 := by
      have := (ContinuousLinearMap.compL ℝ (Sp n) (Sp n) (Sp n) a).hasFDerivAt.comp (0 : Sp n)
        ((Q.hasFDerivAt (x := 0)).const_sub (ContinuousLinearMap.id ℝ _))
      refine this.congr_fderiv ?_
      ext1 x; simp
    have hgd' : HasFDerivAt g (fderiv ℝ g P) (F 0) := by rw [hF0]; exact hgd
    have hgF : HasFDerivAt (fun x => g (F x)) ((fderiv ℝ g P).comp (D 0)) 0 :=
      HasFDerivAt.comp (g := g) (g' := fderiv ℝ g P) (0 : Sp n) hgd' (hFD 0)
    have h2 := (hgF.clm_apply (hDd.clm_apply (hasFDerivAt_const u 0))).clm_apply
      (hDd.clm_apply (hasFDerivAt_const v 0))
    have h3 := DFunLike.congr_fun ((h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (hval x u v).symm)).unique h2) w
    have h4 := hQ w u v
    rw [hTa] at h4
    simp [hF0, hD0, a, hA] at h3
    simp
    linarith

lemma fin : type_of% @OMA.S_mo_180749_c2.main := by
  intro n U g P hU hP hg hs hp
  obtain ⟨F, hFc, hF0, ⟨A, hA⟩, hc, h0, hd0⟩ := key U g P hU hP hg hs hp
  have hFa : ContDiffAt ℝ ⊤ F 0 := hFc.contDiffAt
  let Phi := hFa.toOpenPartialHomeomorph F hA (by simp)
  have hPhi : (Phi : Sp n → Sp n) = F := rfl
  have h0s : (0 : Sp n) ∈ Phi.source := hFa.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hU' : ∀ᶠ x in nhds (0 : Sp n), F x ∈ U :=
    hFc.continuous.continuousAt.eventually (by rw [hF0]; exact hU.mem_nhds hP)
  let κ : Sp n → (Fin n × Fin n → ℝ) := fun x ij => k g F ij.1 ij.2 x
  have hκ : ContDiffAt ℝ 2 κ 0 := contDiffAt_pi.2 fun ij =>
    ((hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub contDiffAt_const
  have hκ0 : κ 0 = 0 := by
    funext ij
    have := (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) ij.1 ij.2
    simp only [EuclideanSpace.basisFun_apply] at this
    show pull g F 0 _ _ - _ = 0
    rw [h0, ← this]; exact sub_self _
  have hκd : fderiv ℝ κ 0 = 0 := by
    refine HasFDerivAt.fderiv (hasFDerivAt_pi'.2 fun ij => ?_)
    have hpd := (hc.differentiableAt (by norm_num)).hasFDerivAt
    rw [hd0] at hpd
    refine (((hpd.clm_apply (hasFDerivAt_const (EuclideanSpace.single ij.1 (1:ℝ)) 0)).clm_apply
      (hasFDerivAt_const (EuclideanSpace.single ij.2 (1:ℝ)) 0)).sub_const _).congr_fderiv ?_
    ext w; simp
  have hc2 : ∀ᶠ x in nhds (0 : Sp n), ContDiffAt ℝ 2 κ x := hκ.eventually (by simp)
  have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ κ) 0 := hκ.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hfd1.exists_lipschitzOnWith
  have hinv : ∀ᶠ x in nhds (0 : Sp n), ∃ B : Sp n ≃L[ℝ] Sp n, (B : Sp n →L[ℝ] Sp n) = fderiv ℝ F x := by
    have h1 : ContinuousAt (fderiv ℝ F) 0 := (hFc.continuous_fderiv (by simp)).continuousAt
    exact h1.eventually (by rw [hA.fderiv]; exact ContinuousLinearEquiv.nhds A)
  have hso : ∀ᶠ x in nhds (0 : Sp n), x ∈ Phi.source := Phi.open_source.mem_nhds h0s
  have hto : ∀ᶠ x in nhds (0 : Sp n), x ∈ t := ht
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hso.and hU').and
      (hc2.and (hto.and hinv)))
  have hfb : ∀ x ∈ Metric.ball (0 : Sp n) r, ‖fderiv ℝ (κ) x‖ ≤ K * ‖x‖ := by
    intro x hx
    have := hK.dist_le_mul x (hball x hx).2.2.1 0 (hball 0 (Metric.mem_ball_self hr)).2.2.1
    simpa [hκd] using this
  have hhb : ∀ x ∈ Metric.ball (0 : Sp n) r, ‖κ x‖ ≤ K * ‖x‖ ^ 2 := by
    intro x hx
    have hx' : ‖x‖ < r := by simpa using hx
    have hsub : ∀ y ∈ Metric.closedBall (0 : Sp n) ‖x‖, y ∈ Metric.ball (0 : Sp n) r := fun y hy =>
      Metric.closedBall_subset_ball hx' hy
    have := (convex_closedBall (0 : Sp n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := κ) (C := K * ‖x‖) (x := 0) (y := x)
      (fun y hy => (hball y (hsub y hy)).2.1.differentiableAt (by norm_num))
      (fun y hy => (hfb y (hsub y hy)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hy) K.2)) (by simp) (by simp)
    rw [hκ0, sub_zero, sub_zero] at this
    exact this.trans (le_of_eq (by ring))
  have hkd : ∀ i j, ∀ x ∈ Metric.ball (0 : Sp n) r, ContDiffAt ℝ 2 (k g F i j) x := fun i j x hx =>
    contDiffAt_pi.1 (hball x hx).2.1 (i, j)
  have hk1 : ∀ i j, ∀ x ∈ Metric.ball (0 : Sp n) r, |k g F i j x| ≤ K * ‖x‖ ^ 2 := fun i j x hx =>
    (norm_le_pi_norm (κ x) (i, j)).trans (hhb x hx)
  have hk2 : ∀ i j, ∀ x ∈ Metric.ball (0 : Sp n) r, ‖fderiv ℝ (k g F i j) x‖ ≤ K * ‖x‖ := by
    intro i j x hx
    have h1 := (hasFDerivAt_pi'.1 ((hball x hx).2.1.differentiableAt (by norm_num)).hasFDerivAt) (i, j)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h3 : fderiv ℝ (k g F i j) x w = fderiv ℝ κ x w (i, j) := by
      rw [show k g F i j = fun x => κ x (i, j) from rfl, h1.fderiv]; rfl
    rw [h3]
    refine ((norm_le_pi_norm _ (i, j)).trans ((fderiv ℝ κ x).le_opNorm w)).trans ?_
    exact mul_le_mul_of_nonneg_right (hfb x hx) (norm_nonneg _)
  have hcon : ∀ i j, ContinuousOn (k g F i j) (Metric.ball 0 r) := fun i j x hx =>
    (hkd i j x hx).continuousAt.continuousWithinAt
  have hcon' : ∀ i j, ContinuousOn (fderiv ℝ (k g F i j)) (Metric.ball 0 r) := fun i j x hx =>
    ((hkd i j x hx).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Sp n) r)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  refine ⟨Phi, r, K, hr, fun x hx => (hball x hx).1.1, hF0, fun x hx => (hball x hx).1.2,
    hFc.contDiffOn, ?_, fun i j x hx => (hkd i j x hx).contDiffWithinAt,
    fun i j x hx => ⟨hk1 i j x hx, hk2 i j x hx⟩, fun p i j => ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB⟩ := (hball x hx).2.2.2
    have hxs := (hball x hx).1.1
    refine (Phi.contDiffAt_symm (f₀' := B) (Phi.map_source hxs) ?_ ?_).contDiffWithinAt
    · rw [Phi.left_inv hxs, hB]
      exact (hFc.differentiable (by simp) x).hasFDerivAt
    · exact hFc.contDiffAt
  · refine MemLp.of_bound (C := K) ?_ ?_
    · exact (by fun_prop : Measurable fun x : Sp n => (‖x‖ ^ 2)⁻¹).aestronglyMeasurable.mul
        ((hcon i j).aestronglyMeasurable measurableSet_ball)
    · refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx => ?_)
      rw [norm_mul, norm_inv, norm_pow, norm_norm, inv_mul_eq_div]
      exact div_le_of_le_mul₀ (by positivity) K.2 (hk1 i j x hx)
  · refine MemLp.of_bound (C := K) ?_ ?_
    · exact (by fun_prop : Measurable fun x : Sp n => ‖x‖⁻¹).aestronglyMeasurable.smul
        ((hcon' i j).aestronglyMeasurable measurableSet_ball)
    · refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun x hx => ?_)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
      exact div_le_of_le_mul₀ (by positivity) K.2 (hk2 i j x hx)

end

end P180749

theorem OMA.solution : type_of% @OMA.S_mo_180749_c2.main := P180749.fin
