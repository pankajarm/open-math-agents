import OMAStatements.S_mo_427457
import Mathlib

namespace OMA.W295
open scoped Manifold ContDiff

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def e (i : Fin 2) : E2 := EuclideanSpace.single i 1

noncomputable def br (f g : E2 → ℝ) (p : E2) : ℝ :=
  fderiv ℝ f p (e 0) * fderiv ℝ g p (e 1) - fderiv ℝ f p (e 1) * fderiv ℝ g p (e 0)

noncomputable def S (f : E2 → ℝ) (p v w : E2) : ℝ := fderiv ℝ (fderiv ℝ f) p v w

lemma cdfa {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (v : E2) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma cd_br {f g : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (br f g) :=
  (((cdfa hf _).mul (cdfa hg _)).sub ((cdfa hf _).mul (cdfa hg _)))

lemma dif {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

lemma d2 {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (p v w : E2) :
    fderiv ℝ (fun q => fderiv ℝ f q w) p v = S f p v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp [S]

lemma symm2 {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (p v w : E2) : S f p v w = S f p w v :=
  (hf.contDiffAt.isSymmSndFDerivAt
    (by simpa using (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤)))) v w

lemma dbr {g h : E2 → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p v : E2) :
    fderiv ℝ (br g h) p v =
      (S g p v (e 0) * fderiv ℝ h p (e 1) + fderiv ℝ g p (e 0) * S h p v (e 1))
      - (S g p v (e 1) * fderiv ℝ h p (e 0) + fderiv ℝ g p (e 1) * S h p v (e 0)) := by
  have dg := fun w => (cdfa hg w).differentiable (by simp) p
  have dh := fun w => (cdfa hh w).differentiable (by simp) p
  have : br g h = fun q => fderiv ℝ g q (e 0) * fderiv ℝ h q (e 1)
      - fderiv ℝ g q (e 1) * fderiv ℝ h q (e 0) := rfl
  have H : HasFDerivAt (fun q => fderiv ℝ g q (e 0) * fderiv ℝ h q (e 1)
      - fderiv ℝ g q (e 1) * fderiv ℝ h q (e 0)) _ p :=
    (((dg (e 0)).hasFDerivAt.mul (dh (e 1)).hasFDerivAt).sub
      ((dg (e 1)).hasFDerivAt.mul (dh (e 0)).hasFDerivAt))
  rw [this, H.fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, d2 hg, d2 hh]
  ring

lemma jac {f g h : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (p : E2) : br f (br g h) p = br (br f g) h p + br g (br f h) p := by
  have e1 : br f (br g h) p = fderiv ℝ f p (e 0) * fderiv ℝ (br g h) p (e 1)
      - fderiv ℝ f p (e 1) * fderiv ℝ (br g h) p (e 0) := rfl
  have e2 : br (br f g) h p = fderiv ℝ (br f g) p (e 0) * fderiv ℝ h p (e 1)
      - fderiv ℝ (br f g) p (e 1) * fderiv ℝ h p (e 0) := rfl
  have e3 : br g (br f h) p = fderiv ℝ g p (e 0) * fderiv ℝ (br f h) p (e 1)
      - fderiv ℝ g p (e 1) * fderiv ℝ (br f h) p (e 0) := rfl
  rw [e1, e2, e3, dbr hg hh, dbr hg hh, dbr hf hg, dbr hf hg, dbr hf hh, dbr hf hh,
    symm2 hf p (e 1) (e 0), symm2 hg p (e 1) (e 0), symm2 hh p (e 1) (e 0)]
  ring


abbrev SF := OMA.S_mo_427457.SmoothFun 2 E2

lemma cdF (F : SF) : ContDiff ℝ ∞ (F : E2 → ℝ) := contMDiff_iff_contDiff.1 F.contMDiff

lemma dF (F : SF) (p : E2) : DifferentiableAt ℝ (F : E2 → ℝ) p := dif (cdF F) p

noncomputable def brF (F G : SF) : SF := ⟨br F G, contMDiff_iff_contDiff.2 (cd_br (cdF F) (cdF G))⟩

lemma brF_apply (F G : SF) (p : E2) : brF F G p = br F G p := rfl

lemma fd_add (F G : SF) (p : E2) : fderiv ℝ (⇑F + ⇑G) p = fderiv ℝ F p + fderiv ℝ G p :=
  ((dF F p).hasFDerivAt.add (dF G p).hasFDerivAt).fderiv

lemma fd_smul (c : ℝ) (F : SF) (p : E2) : fderiv ℝ (c • ⇑F) p = c • fderiv ℝ F p :=
  ((dF F p).hasFDerivAt.const_smul c).fderiv

lemma fd_mul (F G : SF) (p : E2) :
    fderiv ℝ (⇑F * ⇑G) p = F p • fderiv ℝ G p + G p • fderiv ℝ F p :=
  ((dF F p).hasFDerivAt.mul (dF G p).hasFDerivAt).fderiv

noncomputable def B0 : SF →ₗ[ℝ] SF →ₗ[ℝ] SF :=
  LinearMap.mk₂ ℝ brF
    (fun F G H => by ext p; simp only [brF_apply, br, ContMDiffMap.coe_add, Pi.add_apply]; rw [fd_add]; simp only [add_apply]; ring)
    (fun c F G => by ext p; simp only [brF_apply, br, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]; rw [fd_smul]; simp only [smul_apply, smul_eq_mul]; ring)
    (fun F G H => by ext p; simp only [brF_apply, br, ContMDiffMap.coe_add, Pi.add_apply]; rw [fd_add]; simp only [add_apply]; ring)
    (fun c F G => by ext p; simp only [brF_apply, br, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]; rw [fd_smul]; simp only [smul_apply, smul_eq_mul]; ring)

lemma B0_apply (F G : SF) (p : E2) : B0 F G p = br F G p := rfl

lemma B0_poisson : OMA.S_mo_427457.IsPoissonBracket 2 E2 B0 where
  antisymm F G := by ext p; simp only [B0_apply, br, ContMDiffMap.coe_neg, Pi.neg_apply]; ring
  leibniz F G H := by
    ext p
    simp only [B0_apply, br, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
    rw [fd_mul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  jacobi F G H := by
    ext p
    simp only [B0_apply, ContMDiffMap.coe_add, Pi.add_apply]
    exact jac (cdF F) (cdF G) (cdF H) p


noncomputable def X (i : Fin 2) : SF :=
  ⟨fun p => p i, contMDiff_iff_contDiff.2 (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff⟩

lemma X_apply (i : Fin 2) (p : E2) : X i p = p i := rfl

lemma fdX (i j : Fin 2) (p : E2) : fderiv ℝ (X i) p (e j) = if i = j then 1 else 0 := by
  have : (X i : E2 → ℝ) = (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) := rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp [e]

lemma fd_ext (L : E2 →L[ℝ] ℝ) (h0 : L (e 0) = 0) (h1 : L (e 1) = 0) : L = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
  intro i
  fin_cases i
  · simpa [e] using h0
  · simpa [e] using h1

lemma self_zero (B : SF →ₗ[ℝ] SF →ₗ[ℝ] SF) (hB : OMA.S_mo_427457.IsPoissonBracket 2 E2 B)
    (F : SF) (p : E2) : B F F p = 0 := by
  have := congrArg (fun K : SF => K p) (hB.antisymm F F)
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at this
  linarith

lemma one_zero (B : SF →ₗ[ℝ] SF →ₗ[ℝ] SF) (hB : OMA.S_mo_427457.IsPoissonBracket 2 E2 B)
    (F : SF) (p : E2) : B 1 F p = 0 := by
  have h1 := congrArg (fun K : SF => K p) (hB.leibniz F 1 1)
  simp only [mul_one, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    ContMDiffMap.coe_one, Pi.one_apply, one_mul] at h1
  have h2 := congrArg (fun K : SF => K p) (hB.antisymm 1 F)
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at h2
  rw [h2]; linarith

end OMA.W295

open OMA.W295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro h
  have hH : ContMDiff ((modelWithCornersSelf ℝ E2).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun q : E2 × ℝ => X 0 q.1 + q.2 * X 1 q.1) :=
    ((X 0).contMDiff.comp contMDiff_fst).add (contMDiff_snd.mul ((X 1).contMDiff.comp contMDiff_fst))
  obtain ⟨H₀, B, hB, -, hc⟩ := h 2 E2 B0 B0_poisson _ hH
  have c0 := hc 0 (X 0) (fun x => by simp)
  have c1 := hc 1 (X 0 + X 1) (fun x => by simp)
  have z : ∀ p, fderiv ℝ H₀ p = 0 := by
    intro p
    have a0 := congrArg (fun K : SF => K p) (c0 H₀)
    have a1 := congrArg (fun K : SF => K p) (c1 H₀)
    rw [self_zero (B 0) (hB 0)] at a0
    rw [self_zero (B 1) (hB 1)] at a1
    simp only [B0_apply, br, ContMDiffMap.coe_add] at a0 a1
    rw [fd_add, add_apply, add_apply, fdX, fdX, fdX, fdX] at a1
    rw [fdX, fdX] at a0
    simp at a0 a1
    apply fd_ext
    · linarith
    · linarith
  have hconst : H₀ = H₀ 0 • (1 : SF) := by
    ext p
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact is_const_of_fderiv_eq_zero (dif (cdF H₀)) z p 0
  have a := congrArg (fun K : SF => K 0) (c0 (X 1))
  simp only [B0_apply, br, fdX] at a
  rw [hconst, map_smul, LinearMap.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
    one_zero (B 0) (hB 0)] at a
  norm_num at a
