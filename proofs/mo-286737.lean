import OMAStatements.S_mo_286737
import Mathlib

namespace OMA.W3008

open scoped Manifold ContDiff

abbrev HH := Multiplicative ℝ

noncomputable instance instCSHH : ChartedSpace ℝ HH := chartedSpaceSelf ℝ

instance instIMHH : IsManifold 𝓘(ℝ, ℝ) ∞ HH := (inferInstance : IsManifold 𝓘(ℝ, ℝ) ∞ ℝ)

lemma contMDiff_toAdd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun h : HH => Multiplicative.toAdd h) :=
  (contMDiff_id : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun a : ℝ => a))

lemma contMDiff_ofAdd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun a : ℝ => (Multiplicative.ofAdd a : HH)) :=
  (contMDiff_id : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun a : ℝ => a))

instance instLGHH : LieGroup 𝓘(ℝ, ℝ) ∞ HH where
  contMDiff_mul := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : HH × HH => Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2) :=
      (contMDiff_toAdd.comp contMDiff_fst).add (contMDiff_toAdd.comp contMDiff_snd)
    exact contMDiff_ofAdd.comp h1
  contMDiff_inv := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : HH => -Multiplicative.toAdd p) :=
      contMDiff_toAdd.neg
    exact contMDiff_ofAdd.comp h1

noncomputable def omegaL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (v.2 + v.1, v.1)
  invFun w := (w.2, w.1 - w.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    ext
    · simp only
      ring
    · simp only
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
    ext
    · simp only
      ring
    · simp only
  left_inv v := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma omegaL_apply (v : ℝ × ℝ) : omegaL v = (v.2 + v.1, v.1) := rfl

lemma omegaL_symm_apply (w : ℝ × ℝ) : omegaL.symm w = (w.2, w.1 - w.2) := rfl

lemma mfderiv_right (h : HH) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2 + Multiplicative.toAdd h)) p =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [mfderiv_eq_fderiv]
  have : (fun q : ℝ × ℝ => (q.1, q.2 + Multiplicative.toAdd h)) =
      fun q => q + ((0 : ℝ), Multiplicative.toAdd h) := by
    funext q
    ext <;> simp
  rw [this, fderiv_add_const, fderiv_fun_id]

lemma mfderiv_orbit (p : ℝ × ℝ) (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun k : HH => (p.1, p.2 + Multiplicative.toAdd k)) 1 a =
      ((0 : ℝ), a) := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun k : HH => (p.1, p.2 + Multiplicative.toAdd k)) 1 =
      fderiv ℝ (fun k : ℝ => (p.1, p.2 + k)) 0 := mfderiv_eq_fderiv
  rw [h1]
  have h2 : HasFDerivAt (fun k : ℝ => (p.1, p.2 + k))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
    (hasFDerivAt_const p.1 (0 : ℝ)).prodMk ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add p.2)
  rw [h2.fderiv]
  rfl

lemma mfderiv_conj (h : HH) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun k : HH => h⁻¹ * k * h) 1 = ContinuousLinearMap.id ℝ ℝ := by
  have : (fun k : HH => h⁻¹ * k * h) = id := by
    funext k
    simp only [id]
    rw [mul_comm h⁻¹ k, mul_assoc, inv_mul_cancel, mul_one]
  rw [this, mfderiv_id]
  rfl

lemma omega_smooth_aux : ContMDiff (𝓘(ℝ, ℝ × ℝ).tangent) 𝓘(ℝ, ℝ × ℝ) ∞
    (fun v : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) => omegaL v.2) := by
  have hh := contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
  have hg : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun x : ModelProd (ℝ × ℝ) (ℝ × ℝ) => omegaL x.2) := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiff_iff_contDiff.mpr (omegaL.contDiff.comp contDiff_snd)
  exact hg.comp hh

noncomputable def cartan : OMA.S_mo_286737.CartanData (EM := ℝ) (EP := ℝ × ℝ) (EH := ℝ)
    ℝ (ℝ × ℝ) HH ℝ where
  proj := Prod.fst
  right p h := (p.1, p.2 + Multiplicative.toAdd h)
  right_one p := by simp
  right_mul p h k := by simp [add_assoc]
  principal p q := by
    constructor
    · intro hpq
      refine ⟨Multiplicative.ofAdd (q.2 - p.2), ?_, ?_⟩
      · ext
        · exact hpq
        · simp
      · intro h hh
        rw [← hh]
        simp
    · rintro ⟨h, hh, -⟩
      rw [← hh]
  proj_smooth := contDiff_fst.contMDiff
  right_smooth := by
    have g1 : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun ph : (ℝ × ℝ) × HH => ph.1.1) :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    have g2 : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun ph : (ℝ × ℝ) × HH => ph.1.2) :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    have g3 : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun ph : (ℝ × ℝ) × HH => Multiplicative.toAdd ph.2) :=
      contMDiff_toAdd.comp contMDiff_snd
    exact g1.prodMk_space (g2.add g3)
  complementAction := 1
  omega := fun _ => omegaL
  omega_smooth := omega_smooth_aux
  omega_equiv p h v := by
    rw [mfderiv_right h p, mfderiv_conj h]
    rfl
  omega_fund p a := by
    rw [mfderiv_orbit p a]
    exact Prod.ext (add_zero (a : ℝ)) rfl
  vertical p v := by
    rw [mfderiv_eq_fderiv]
    show (fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) p) (v : ℝ × ℝ) = 0 ↔ (v : ℝ × ℝ).1 = 0
    rw [fderiv_fst]
    rfl

noncomputable def rep : OMA.S_mo_286737.Representation (EH := ℝ) HH ℝ where
  act h := Real.exp (Multiplicative.toAdd h) • ContinuousLinearMap.id ℝ ℝ
  act_one v := by simp
  act_mul h k v := by
    simp only [toAdd_mul, Real.exp_add, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  smooth := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun hv : HH × ℝ => Real.exp (Multiplicative.toAdd hv.1) • hv.2) :=
      ((Real.contDiff_exp.contMDiff).comp (contMDiff_toAdd.comp contMDiff_fst)).smul
        contMDiff_snd
    have heq : (fun hv : HH × ℝ =>
        (Real.exp (Multiplicative.toAdd hv.1) • ContinuousLinearMap.id ℝ ℝ) hv.2) =
        fun hv => Real.exp (Multiplicative.toAdd hv.1) • hv.2 := by
      funext hv
      simp
    rw [heq]
    exact h1

noncomputable def Phi : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2)

def sig : ℝ → ℝ × ℝ := fun y => (y, (0 : ℝ))

lemma Phi_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Phi :=
  contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp contDiff_snd.neg)

lemma sig_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ sig :=
  contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)

lemma Phi_equiv (p : ℝ × ℝ) (h : HH) : Phi (cartan.right p h) = rep.act h⁻¹ (Phi p) := by
  simp only [Phi, cartan, rep, toAdd_inv, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [← Real.exp_add]
  ring_nf

lemma mfderiv_sig (x a : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) sig x a = (a, 0) := by
  rw [mfderiv_eq_fderiv]
  have h2 : HasFDerivAt sig ((ContinuousLinearMap.id ℝ ℝ).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℝ) x)
  rw [h2.fderiv]
  rfl

lemma infinitesimal_rep (a v : ℝ) : OMA.S_mo_286737.infinitesimal rep a v = a * v := by
  unfold OMA.S_mo_286737.infinitesimal
  have heq : (fun h : HH => rep.act h v) = fun h : HH => Real.exp (Multiplicative.toAdd h) * v := by
    funext h
    simp [rep]
  rw [heq]
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h : HH => Real.exp (Multiplicative.toAdd h) * v) 1 =
      fderiv ℝ (fun t : ℝ => Real.exp t * v) 0 := mfderiv_eq_fderiv
  rw [h1]
  have h2 := ((Real.hasDerivAt_exp 0).mul_const v).hasFDerivAt
  rw [h2.fderiv]
  simp only [Real.exp_zero, one_mul]
  exact ContinuousLinearMap.toSpanSingleton_apply ℝ v a

end OMA.W3008

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286737.main) := by
  intro h
  have hmain := h (EM := ℝ) (EP := ℝ × ℝ) (EH := ℝ) (C := ℝ) (V := ℝ) (M := ℝ) (P := ℝ × ℝ)
    (H := OMA.W3008.HH) OMA.W3008.cartan OMA.W3008.rep OMA.W3008.Phi OMA.W3008.Phi_smooth
    OMA.W3008.Phi_equiv OMA.W3008.sig OMA.W3008.sig_smooth (fun _ => rfl) (0 : ℝ) (1 : ℝ)
  dsimp only at hmain
  obtain ⟨h1, h2⟩ := hmain
  rw [h1] at h2
  have hc := add_left_cancel (h2.trans (sub_eq_add_neg _ _))
  rw [OMA.W3008.infinitesimal_rep] at hc
  have hw := OMA.W3008.mfderiv_sig 0 1
  have hw1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) OMA.W3008.sig 0 (1 : ℝ)).1 = 1 := by
    rw [hw]
  have hw2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) OMA.W3008.sig 0 (1 : ℝ)).2 = 0 := by
    rw [hw]
  have hphi : (OMA.W3008.Phi ∘ OMA.W3008.sig) 0 = 1 := by
    simp [OMA.W3008.Phi, OMA.W3008.sig]
  change ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) OMA.W3008.sig 0 (1 : ℝ)).2 +
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) OMA.W3008.sig 0 (1 : ℝ)).1) *
        (OMA.W3008.Phi ∘ OMA.W3008.sig) 0 =
      -(((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) OMA.W3008.sig 0 (1 : ℝ)).2 +
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) OMA.W3008.sig 0 (1 : ℝ)).1) *
        (OMA.W3008.Phi ∘ OMA.W3008.sig) 0) at hc
  rw [hw1, hw2, hphi] at hc
  norm_num at hc
