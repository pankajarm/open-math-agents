import OMAStatements.S_mo_422886_c2
import Mathlib

namespace P422886
open OMA.S_mo_422886_c2
open scoped TensorProduct LinearAlgebra.Projectivization

section gen
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {σ : k ≃+* k} {f g : V → V}

lemma map_zero' (hf : IsSemilinearBij σ f) : f 0 = 0 := by
  have := hf.map_add 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

lemma ne (hf : IsSemilinearBij σ f) {x : V} (hx : x ≠ 0) : f x ≠ 0 := by
  intro h
  exact hx (hf.bijective.1 (h.trans (map_zero' hf).symm))

/-- The induced map on points. -/
noncomputable def pts (hf : IsSemilinearBij σ f) : ℙ k V → ℙ k V :=
  Projectivization.lift (fun v => Projectivization.mk k (f v.1) (ne hf v.2)) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t h
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨σ t, by rw [← hf.map_smul]; exact congrArg f h.symm⟩)

lemma pts_mk (hf : IsSemilinearBij σ f) (x : V) (hx : x ≠ 0) :
    pts hf (Projectivization.mk k x hx) = Projectivization.mk k (f x) (ne hf hx) := rfl

lemma uniq_pts (hf : IsSemilinearBij σ f) :
    ∃! F : ℙ k V → ℙ k V, ∀ (x : V) (hx : x ≠ 0), ∃ hy : f x ≠ 0,
        F (Projectivization.mk k x hx) = Projectivization.mk k (f x) hy := by
  refine ⟨pts hf, fun x hx => ⟨ne hf hx, rfl⟩, fun F hF => ?_⟩
  funext p
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨_, h⟩ := hF v hv
    exact h

noncomputable def inv' (hf : IsSemilinearBij σ f) : V ≃ V := Equiv.ofBijective f hf.bijective

lemma inv_add (hf : IsSemilinearBij σ f) (x y : V) :
    (inv' hf).symm (x + y) = (inv' hf).symm x + (inv' hf).symm y := by
  rw [Equiv.symm_apply_eq]
  change _ = f _
  rw [hf.map_add]
  exact congrArg₂ (· + ·) ((inv' hf).apply_symm_apply x).symm ((inv' hf).apply_symm_apply y).symm

lemma inv_smul (hf : IsSemilinearBij σ f) (c : k) (x : V) :
    (inv' hf).symm (c • x) = σ.symm c • (inv' hf).symm x := by
  rw [Equiv.symm_apply_eq]
  change _ = f _
  rw [hf.map_smul, σ.apply_symm_apply]
  exact congrArg (c • ·) ((inv' hf).apply_symm_apply x).symm

noncomputable def quo (hf : IsSemilinearBij σ f) (hg : IsSemilinearBij σ g) : V ≃ₗ[k] V :=
  LinearEquiv.ofBijective
    { toFun := fun x => g ((inv' hf).symm x)
      map_add' := fun x y => by rw [inv_add, hg.map_add]
      map_smul' := fun c x => by rw [inv_smul, hg.map_smul, σ.apply_symm_apply]; rfl }
    (hg.bijective.comp (inv' hf).symm.bijective)

lemma quo_apply (hf : IsSemilinearBij σ f) (hg : IsSemilinearBij σ g) (x : V) :
    quo hf hg (f x) = g x := by
  change g ((inv' hf).symm (inv' hf x)) = g x
  rw [Equiv.symm_apply_apply]

lemma uniq_quo (hf : IsSemilinearBij σ f) (hg : IsSemilinearBij σ g) :
    ∃! A : V ≃ₗ[k] V, ∀ x, g x = A (f x) := by
  refine ⟨quo hf hg, fun x => (quo_apply hf hg x).symm, fun A hA => ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hf.bijective.2 y
  rw [← hA, quo_apply]

lemma scalar (hf : IsSemilinearBij σ f) (hg : IsSemilinearBij σ g) :
    (∀ x : V, x ≠ 0 → ∃ a : kˣ, g x = a • f x) ↔ ∃ c : kˣ, ∀ x, g x = c • f x := by
  constructor
  · intro h
    have hl : ∀ v : V, ¬ LinearIndependent k ![v, (quo hf hg : V →ₗ[k] V) v] := by
      intro v hv
      obtain ⟨x, rfl⟩ := hf.bijective.2 v
      have hx : x ≠ 0 := by
        rintro rfl
        exact hv.ne_zero 0 (map_zero' hf)
      obtain ⟨a, ha⟩ := h x hx
      have e : (quo hf hg : V →ₗ[k] V) (f x) = a • f x := (quo_apply hf hg x).trans ha
      rw [e, LinearIndependent.pair_iff] at hv
      have := hv (a : k) (-1) (by rw [neg_smul, one_smul, Units.smul_def]; exact add_neg_cancel _)
      exact one_ne_zero (neg_eq_zero.1 this.2)
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hl
    have key : ∀ x, g x = a • f x := by
      intro x
      rw [← quo_apply hf hg x]
      exact congrArg (fun L : V →ₗ[k] V => L (f x)) ha
    by_cases h0 : a = 0
    · refine ⟨1, fun x => ?_⟩
      have hx : x = 0 := by
        by_contra hx
        exact ne hg hx (by rw [key, h0, zero_smul])
      rw [hx, map_zero' hf, map_zero' hg, smul_zero]
    · exact ⟨Units.mk0 a h0, key⟩
  · rintro ⟨c, hc⟩ x _
    exact ⟨c, hc x⟩
end gen

section form
variable {k₀ k V₀ : Type} [Field k₀] [Field k] [Algebra k₀ k] [AddCommGroup V₀] [Module k₀ V₀]

lemma act_tmul (σ : k ≃ₐ[k₀] k) (a : k) (v : V₀) : baseAct V₀ σ (a ⊗ₜ v) = σ a ⊗ₜ v := rfl

lemma act_add (σ : k ≃ₐ[k₀] k) (x y : k ⊗[k₀] V₀) :
    baseAct V₀ σ (x + y) = baseAct V₀ σ x + baseAct V₀ σ y :=
  LinearMap.map_add (LinearMap.rTensor V₀ σ.toLinearMap) x y

lemma act_mul (σ τ : k ≃ₐ[k₀] k) (x : k ⊗[k₀] V₀) :
    baseAct V₀ (σ * τ) x = baseAct V₀ σ (baseAct V₀ τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [baseAct]
  | tmul a v => rfl
  | add x y hx hy => simp only [act_add, hx, hy]

lemma act_one (x : k ⊗[k₀] V₀) : baseAct V₀ (1 : k ≃ₐ[k₀] k) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [baseAct]
  | tmul a v => rfl
  | add x y hx hy => simp only [act_add, hx, hy]

lemma act_semi (σ : k ≃ₐ[k₀] k) : IsSemilinearBij σ.toRingEquiv (baseAct V₀ σ) where
  map_add := act_add σ
  map_smul := by
    intro c x
    induction x using TensorProduct.induction_on with
    | zero => simp [baseAct]
    | tmul a v =>
      rw [TensorProduct.smul_tmul', act_tmul, act_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, map_mul]
      rfl
    | add x y hx hy => rw [smul_add, act_add, hx, hy, act_add, smul_add]
  bijective := by
    refine Function.bijective_iff_has_inverse.2 ⟨baseAct V₀ σ⁻¹, fun x => ?_, fun x => ?_⟩
    · rw [← act_mul, inv_mul_cancel, act_one]
    · rw [← act_mul, mul_inv_cancel, act_one]

lemma pts_mul (σ τ : k ≃ₐ[k₀] k) (p : ℙ k (k ⊗[k₀] V₀)) :
    pts (act_semi (σ * τ)) p = pts (act_semi σ) (pts (act_semi τ) p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [pts_mk, pts_mk, pts_mk]
    congr 1
    exact act_mul σ τ v

lemma pts_one (p : ℙ k (k ⊗[k₀] V₀)) : pts (act_semi (1 : k ≃ₐ[k₀] k)) p = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [pts_mk]
    congr 1
    exact act_one v

noncomputable def Phi : (k ≃ₐ[k₀] k) →* Equiv.Perm (ℙ k (k ⊗[k₀] V₀)) where
  toFun σ := ⟨pts (act_semi σ), pts (act_semi σ⁻¹),
    fun p => by rw [← pts_mul]; simp only [inv_mul_cancel]; exact pts_one p,
    fun p => by rw [← pts_mul]; simp only [mul_inv_cancel]; exact pts_one p⟩
  map_one' := Equiv.ext fun p => pts_one p
  map_mul' σ τ := Equiv.ext fun p => pts_mul σ τ p
end form

end P422886

open P422886 in
theorem OMA.solution : type_of% @OMA.S_mo_422886_c2.main := by
  refine ⟨fun k V _ _ _ σ f g hf hg => ⟨uniq_pts hf, uniq_quo hf hg, scalar hf hg⟩,
    fun k₀ k V₀ _ _ _ _ _ => ⟨act_semi, Phi, fun σ x hx => ⟨ne (act_semi σ) hx, rfl⟩, fun σ v hv => ?_⟩⟩
  change Projectivization.mk k (OMA.S_mo_422886_c2.baseAct V₀ σ _) _ = _
  congr 1
  rw [act_tmul, map_one]
