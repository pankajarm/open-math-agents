import OMAStatements.S_mo_39700

namespace OMA.P_mo_39700

open OMA.S_mo_39700

private noncomputable def posRealHomeoReal : PosReal ≃ₜ ℝ where
  toFun x := Real.log x.1
  invFun y := ⟨Real.exp y, Real.exp_pos y⟩
  left_inv x := Subtype.ext (Real.exp_log x.2)
  right_inv y := Real.log_exp y
  continuous_toFun := Real.continuousOn_log.comp_continuous continuous_subtype_val (fun x => x.2.ne')
  continuous_invFun := Continuous.subtype_mk Real.continuous_exp _

private noncomputable def euclidHomeoBall (k : ℕ) :
    EuclideanSpace ℝ (Fin k) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 where
  toFun x :=
    ⟨(1 + ‖x‖)⁻¹ • x, by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [norm_nonneg x]))]
      have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      rw [inv_mul_lt_iff₀ hpos]
      linarith⟩
  invFun y := (1 - ‖y.1‖)⁻¹ • y.1
  left_inv x := by
    have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hnorm : ‖(1 + ‖x‖)⁻¹ • x‖ = (1 + ‖x‖)⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hden : 1 - (1 + ‖x‖)⁻¹ * ‖x‖ = (1 + ‖x‖)⁻¹ := by
      field_simp [hpos.ne']
      ring
    simp only [hnorm, hden, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv y := by
    apply Subtype.ext
    have hlt : ‖y.1‖ < 1 := by
      have hy := y.2
      rwa [Metric.mem_ball, dist_zero_right] at hy
    have hpos : 0 < 1 - ‖y.1‖ := by linarith
    have hnorm : ‖(1 - ‖y.1‖)⁻¹ • y.1‖ = (1 - ‖y.1‖)⁻¹ * ‖y.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hden : 1 + (1 - ‖y.1‖)⁻¹ * ‖y.1‖ = (1 - ‖y.1‖)⁻¹ := by
      field_simp [hpos.ne']
      ring
    simp only [hnorm, hden, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin k) => (1 + ‖x‖)⁻¹) :=
      Continuous.inv₀ (continuous_const.add continuous_norm) (fun x => by linarith [norm_nonneg x])
    exact continuous_smul.comp (h1.prodMk continuous_id)
  continuous_invFun := by
    have h1 : Continuous (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 => (1 - ‖y.1‖)⁻¹) :=
      Continuous.inv₀ (continuous_const.sub (continuous_norm.comp continuous_subtype_val)) fun y => by
        have hy := y.2
        rw [Metric.mem_ball, dist_zero_right] at hy
        linarith
    exact continuous_smul.comp (h1.prodMk continuous_subtype_val)

private noncomputable def finFunHomeoEuclid (k : ℕ) :
    (Fin k → ℝ) ≃ₜ EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.symm

private def piCongrEquiv {α β X : Type*} [TopologicalSpace X] (e : α ≃ β) :
    (α → X) ≃ₜ (β → X) where
  toFun f b := f (e.symm b)
  invFun g a := g (e a)
  left_inv f := by ext a; simp
  right_inv g := by ext b; simp
  continuous_toFun := continuous_pi fun b => continuous_apply (e.symm b)
  continuous_invFun := continuous_pi fun a => continuous_apply (e a)

private def prodPiHomeo {X : Type*} [TopologicalSpace X] (a b : ℕ) :
    ((Fin a → X) × (Fin b → X)) ≃ₜ (Fin (a + b) → X) where
  toFun p i := (Sum.elim p.1 p.2) (finSumFinEquiv.symm i)
  invFun f := (fun i => f (finSumFinEquiv (Sum.inl i)), fun j => f (finSumFinEquiv (Sum.inr j)))
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    ext i
    dsimp only
    cases h : finSumFinEquiv.symm i with
    | inl a' =>
      have hi : finSumFinEquiv (Sum.inl a') = i := by
        rw [← h]; exact finSumFinEquiv.apply_symm_apply i
      simp only [Sum.elim_inl, hi]
    | inr b' =>
      have hi : finSumFinEquiv (Sum.inr b') = i := by
        rw [← h]; exact finSumFinEquiv.apply_symm_apply i
      simp only [Sum.elim_inr, hi]
  continuous_toFun := continuous_pi fun i => by
    cases h : finSumFinEquiv.symm i with
    | inl a' =>
      change Continuous ((fun f : Fin a → X => f a') ∘ Prod.fst)
      exact (continuous_apply a').comp continuous_fst
    | inr b' =>
      change Continuous ((fun f : Fin b → X => f b') ∘ Prod.snd)
      exact (continuous_apply b').comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i => continuous_apply (finSumFinEquiv (Sum.inl i))).prodMk
      (continuous_pi fun j => continuous_apply (finSumFinEquiv (Sum.inr j)))

private def piProdHomeo {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    (α → X × Y) ≃ₜ ((α → X) × (α → Y)) where
  toFun f := (fun a => (f a).1, fun a => (f a).2)
  invFun p a := (p.1 a, p.2 a)
  left_inv f := by ext a <;> rfl
  right_inv p := by ext a <;> rfl
  continuous_toFun :=
    (continuous_pi fun a => continuous_fst.comp (continuous_apply a)).prodMk
      (continuous_pi fun a => continuous_snd.comp (continuous_apply a))
  continuous_invFun := continuous_pi fun a =>
    ((continuous_apply a).comp continuous_fst).prodMk ((continuous_apply a).comp continuous_snd)

private noncomputable def piFinHomeoBall (k : ℕ) :
    (Fin k → PosReal) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  (Homeomorph.piCongrRight fun _ => posRealHomeoReal).trans
    ((finFunHomeoEuclid k).trans (euclidHomeoBall k))

private noncomputable def piProdRealHomeo (k : ℕ) :
    (Fin k → PosReal × ℝ) ≃ₜ (Fin (2 * k) → ℝ) :=
  piProdHomeo.trans
    (((Homeomorph.piCongrRight fun _ => posRealHomeoReal).prodCongr (Homeomorph.refl _)).trans
      ((prodPiHomeo k k).trans (piCongrEquiv (finCongr (by omega)))))

theorem main_proof : type_of% @OMA.S_mo_39700.main := by
  intro g s r hhyp
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    omega
  · intro E_int F hF hEul
    omega
  · have hdim : 2 * (3 * g + s + r - 3) + 2 * r = 6 * g + 2 * s + 4 * r - 6 := by omega
    have h1 : BorderedTeichmullerSpace g s r ≃ₜ
        ((Fin (2 * (3 * g + s + r - 3)) → ℝ) × (Fin (2 * r) → ℝ)) :=
      (piProdRealHomeo (3 * g + s + r - 3)).prodCongr (piProdRealHomeo r)
    have h2 : ((Fin (2 * (3 * g + s + r - 3)) → ℝ) × (Fin (2 * r) → ℝ)) ≃ₜ
        (Fin (2 * (3 * g + s + r - 3) + 2 * r) → ℝ) :=
      prodPiHomeo _ _
    have h3 : (Fin (2 * (3 * g + s + r - 3) + 2 * r) → ℝ) ≃ₜ
        (Fin (6 * g + 2 * s + 4 * r - 6) → ℝ) :=
      piCongrEquiv (finCongr hdim)
    exact ⟨h1.trans (h2.trans (h3.trans ((finFunHomeoEuclid _).trans (euclidHomeoBall _))))⟩
  · have hdim : 6 * g + 3 * s + 4 * r - 6 = (6 * g + 2 * s + 4 * r - 6) + s := by omega
    have h1 : PennerDecoratedSpace g s r ≃ₜ (Fin ((6 * g + 2 * s + 4 * r - 6) + s) → PosReal) :=
      piCongrEquiv (finCongr hdim)
    have h2 : (Fin ((6 * g + 2 * s + 4 * r - 6) + s) → PosReal) ≃ₜ
        ((Fin (6 * g + 2 * s + 4 * r - 6) → PosReal) × (Fin s → PosReal)) :=
      (prodPiHomeo (6 * g + 2 * s + 4 * r - 6) s).symm
    have h3 : ((Fin (6 * g + 2 * s + 4 * r - 6) → PosReal) × (Fin s → PosReal)) ≃ₜ
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (6 * g + 2 * s + 4 * r - 6))) 1 × (Fin s → PosReal)) :=
      (piFinHomeoBall _).prodCongr (Homeomorph.refl _)
    exact ⟨h1.trans (h2.trans h3)⟩
  · have hdim : 6 * g + 3 * s + 4 * r - 6 = (6 * g + 2 * s + 4 * r - 6) + s := by omega
    have h1 : PennerDecoratedSpace g s r ≃ₜ (Fin ((6 * g + 2 * s + 4 * r - 6) + s) → PosReal) :=
      piCongrEquiv (finCongr hdim)
    exact ⟨h1.trans (piFinHomeoBall _)⟩

end OMA.P_mo_39700

theorem OMA.solution : type_of% @OMA.S_mo_39700.main :=
  OMA.P_mo_39700.main_proof
