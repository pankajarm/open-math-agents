import OMAStatements.S_mo_489655
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_489655

namespace X177w6E

theorem Jap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E × E) :
    (almostTangentJ E : E × E →ₗ[ℝ] E × E) p = (0, p.1) := rfl

theorem memV (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E × E) :
    p ∈ verticalSubspace E ↔ p.1 = 0 := Iff.rfl

theorem KJ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E × E →ₗ[ℝ] E)
    (hK : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E)) (u : E) :
    K (0, u) = u := by
  have := LinearMap.congr_fun hK (u, 0)
  rw [LinearMap.comp_apply, Jap] at this
  simpa [tauPush] using this

theorem part1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
      (almostTangentJ E).comp (almostTangentJ E) = 0 ∧
      LinearMap.range (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
      LinearMap.ker (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
      (∀ K : E × E →ₗ[ℝ] E,
        K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
        IsCompl (LinearMap.ker K) (verticalSubspace E)) ∧
      (∀ H : Submodule ℝ (E × E), IsCompl H (verticalSubspace E) →
        ∃! K : E × E →ₗ[ℝ] E,
          K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ∧
          LinearMap.ker K = H) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext p <;> simp [almostTangentJ]
  · ext ⟨u, w⟩
    rw [LinearMap.mem_range, memV]
    constructor
    · rintro ⟨q, hq⟩
      rw [Jap] at hq
      exact (congrArg Prod.fst hq).symm
    · intro hu
      simp only at hu
      subst hu
      exact ⟨(w, 0), by rw [Jap]⟩
  · ext ⟨u, w⟩
    rw [LinearMap.mem_ker, memV, Jap]
    simp
  · intro K hK
    constructor
    · rw [Submodule.disjoint_def]
      intro p hp hv
      rw [LinearMap.mem_ker] at hp
      rw [memV] at hv
      obtain ⟨u, w⟩ := p
      simp only at hv
      subst hv
      rw [KJ K hK] at hp
      simp [hp]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro p
      rw [Submodule.mem_sup]
      refine ⟨p - (0, K p), ?_, (0, K p), ?_, by abel⟩
      · rw [LinearMap.mem_ker, map_sub, KJ K hK, sub_self]
      · rw [memV]
  · intro H hH
    let K : E × E →ₗ[ℝ] E := LinearMap.snd ℝ E E ∘ₗ (verticalSubspace E).subtype ∘ₗ
      Submodule.projectionOnto (verticalSubspace E) H hH.symm
    have hKJ : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) := by
      refine LinearMap.ext fun u => ?_
      simp only [LinearMap.comp_apply, Jap, K]
      rw [Submodule.projectionOnto_apply_of_mem_left hH.symm (x := (0, u.1)) (by rw [memV])]
      simp [tauPush]
    have hker : LinearMap.ker K = H := by
      ext p
      rw [LinearMap.mem_ker, ← Submodule.projectionOnto_apply_eq_zero_iff hH.symm]
      simp only [K, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply]
      constructor
      · intro h
        have h1 := (Submodule.projectionOnto (verticalSubspace E) H hH.symm p).2
        rw [memV] at h1
        ext
        · exact h1
        · exact h
      · intro h; rw [h]; rfl
    refine ⟨K, ⟨hKJ, hker⟩, ?_⟩
    rintro K' ⟨hK'J, hK'ker⟩
    refine LinearMap.ext fun p => ?_
    · have hm : p - (0, K p) ∈ LinearMap.ker K' := by
        rw [hK'ker, ← hker, LinearMap.mem_ker, map_sub, KJ K hKJ, sub_self]
      rw [LinearMap.mem_ker, map_sub, KJ K' hK'J, sub_eq_zero] at hm
      simpa using hm

theorem domK {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p q : E × E) : dombrowskiK Γ p q = q.2 + Γ p.1 q.1 p.2 := rfl

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (p W : E × E) :
      (dombrowskiK Γ p).comp (almostTangentJ E) = tauPush E ∧
      tauPush E (vertLift X p) = 0 ∧
      dombrowskiK Γ p (vertLift X p) = X p.1 ∧
      tauPush E (horizLift Γ X p) = X p.1 ∧
      dombrowskiK Γ p (horizLift Γ X p) = 0 ∧
      W = horizLift Γ (fun _ => tauPush E W) p + vertLift (fun _ => dombrowskiK Γ p W) p := by
  refine ⟨?_, rfl, ?_, rfl, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun q => ?_
    simp [domK, almostTangentJ, tauPush]
  · simp [domK, vertLift]
  · simp [domK, horizLift]
  · obtain ⟨a, b⟩ := W
    simp [domK, horizLift, vertLift, tauPush]

theorem part3 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ × ℝ → E)
      (hγ : ContDiffAt ℝ 2 γ (0, 0))
      (hΓ : ∀ u w : E, Γ (γ (0, 0)) u w = Γ (γ (0, 0)) w u) :
      fderiv ℝ (partialS γ) (0, 0) (0, 1) + Γ (γ (0, 0)) (partialT γ (0, 0)) (partialS γ (0, 0)) =
        dombrowskiK Γ (γ (0, 0), partialT γ (0, 0))
          (partialS γ (0, 0), fderiv ℝ (partialT γ) (0, 0) (1, 0)) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) (0, 0) := hγ.fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ γ) (fderiv ℝ (fderiv ℝ γ) (0, 0)) (0, 0) :=
    (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hsym := hγ.isSymmSndFDerivAt (by simp)
  have hS : fderiv ℝ (partialS γ) (0, 0) (0, 1) = fderiv ℝ (fderiv ℝ γ) (0, 0) (0, 1) (1, 0) := by
    have := hd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)))
    rw [show partialS γ = fun st => fderiv ℝ γ st (1, 0) from rfl, this.fderiv]
    simp
  have hT : fderiv ℝ (partialT γ) (0, 0) (1, 0) = fderiv ℝ (fderiv ℝ γ) (0, 0) (1, 0) (0, 1) := by
    have := hd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ)))
    rw [show partialT γ = fun st => fderiv ℝ γ st (0, 1) from rfl, this.fderiv]
    simp
  rw [hS, hT, domK, hsym, hΓ]

theorem fd_vert {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : E → E) (x v : E)
    (hY : DifferentiableAt ℝ Y x) (a b : E) :
    fderiv ℝ (vertLift Y) (x, v) (a, b) = (0, fderiv ℝ Y x a) := by
  have h := (hasFDerivAt_const (0 : E) (x, v)).prodMk
    (hY.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v))))
  rw [HasFDerivAt.fderiv (f := vertLift Y) h]
  simp

theorem fd_horiz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (a b : E) :
    fderiv ℝ (horizLift Γ X) (x, v) (a, b) =
      (fderiv ℝ X x a, -(Γ x (X x) b + Γ x (fderiv ℝ X x a) v + fderiv ℝ Γ x a (X x) v)) := by
  have hX' := hX.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v)))
  have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst ℝ E E) (x, v) :=
    hasFDerivAt_fst
  have hΓx : HasFDerivAt Γ (fderiv ℝ Γ x) ((x, v) : E × E).1 := hΓ.hasFDerivAt
  have hΓ' := HasFDerivAt.comp (𝕜 := ℝ) (G := E →L[ℝ] E →L[ℝ] E) (x, v) hΓx hfst
  have h2 := (hΓ'.clm_apply hX').clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, v)))
  have h := hX'.prodMk h2.fun_neg
  rw [HasFDerivAt.fderiv (f := horizLift Γ X) h]
  simp
  abel

theorem fd_cov {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x) (a : E) :
    fderiv ℝ (covDeriv Γ Y Z) x a = fderiv ℝ (fderiv ℝ Z) x a (Y x) + fderiv ℝ Z x (fderiv ℝ Y x a) +
      (Γ x (Y x) (fderiv ℝ Z x a) + Γ x (fderiv ℝ Y x a) (Z x) + fderiv ℝ Γ x a (Y x) (Z x)) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ Z) x := hZ.fderiv_right (by norm_num)
  have hZ2 : HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) x) x :=
    (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hZ1 : HasFDerivAt Z (fderiv ℝ Z x) x := (hZ.differentiableAt (by norm_num)).hasFDerivAt
  have h := (hZ2.clm_apply hY.hasFDerivAt).fun_add
    ((hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ1)
  rw [HasFDerivAt.fderiv (f := covDeriv Γ Y Z) h]
  simp
  abel

theorem cov_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A W : E → E) (x : E) :
    covDeriv Γ A W x = fderiv ℝ W x (A x) + Γ x (A x) (W x) := rfl

theorem part4 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x v : E)
      (hΓ : DifferentiableAt ℝ Γ x)
      (hX : DifferentiableAt ℝ X x)
      (hY : DifferentiableAt ℝ Y x)
      (hZ : ContDiffAt ℝ 2 Z x)
      (hZv : Z x = v) :
      lieBracket (vertLift X) (vertLift Y) (x, v) = 0 ∧
      tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) = lieBracket X Y x ∧
      lieBracket (horizLift Γ X) (vertLift Y) (x, v) = vertLift (covDeriv Γ X Y) (x, v) ∧
      dombrowskiK Γ (x, v) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) =
        -riemannCurv Γ X Y Z x ∧
      lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
        horizLift Γ (lieBracket X Y) (x, v) -
          vertLift (riemannCurv Γ X Y Z) (x, v) := by
  have hXh : horizLift Γ X (x, v) = (X x, -Γ x (X x) v) := rfl
  have hYh : horizLift Γ Y (x, v) = (Y x, -Γ x (Y x) v) := rfl
  have hXv : vertLift X (x, v) = (0, X x) := rfl
  have hYv : vertLift Y (x, v) = (0, Y x) := rfl
  have hB : lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
      (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x),
        -(Γ x (Y x) (-Γ x (X x) v) + Γ x (fderiv ℝ Y x (X x)) v + fderiv ℝ Γ x (X x) (Y x) v) +
        (Γ x (X x) (-Γ x (Y x) v) + Γ x (fderiv ℝ X x (Y x)) v + fderiv ℝ Γ x (Y x) (X x) v)) := by
    rw [lieBracket, hXh, hYh, fd_horiz Γ Y x v hΓ hY, fd_horiz Γ X x v hΓ hX]
    ext
    · rfl
    · simp only [Prod.snd_sub]
      abel
  have hsym := hZ.isSymmSndFDerivAt (by simp)
  have hR : riemannCurv Γ X Y Z x =
      fderiv ℝ Γ x (X x) (Y x) v - fderiv ℝ Γ x (Y x) (X x) v +
        Γ x (X x) (Γ x (Y x) v) - Γ x (Y x) (Γ x (X x) v) := by
    rw [riemannCurv, cov_apply Γ X (covDeriv Γ Y Z), cov_apply Γ Y (covDeriv Γ X Z),
      fd_cov Γ Y Z x hΓ hY hZ, fd_cov Γ X Z x hΓ hX hZ]
    simp only [cov_apply, lieBracket, hZv, hsym (Y x) (X x), map_add, map_sub, map_neg,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    abel
  have hK : dombrowskiK Γ (x, v) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) =
      -riemannCurv Γ X Y Z x := by
    rw [domK, hB, hR]
    simp only [map_add, map_sub, map_neg,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    abel
  refine ⟨?_, ?_, ?_, hK, ?_⟩
  · rw [lieBracket, hXv, hYv, fd_vert Y x v hY, fd_vert X x v hX]
    simp
  · rw [hB]; rfl
  · rw [lieBracket, hXh, hYv, fd_vert Y x v hY, fd_horiz Γ X x v hΓ hX]
    ext
    · simp [vertLift]
    · simp [vertLift, cov_apply]
  · have h2 := hK
    rw [domK, ← neg_eq_iff_eq_neg] at h2
    ext
    · rw [hB]; simp [horizLift, vertLift, lieBracket]
    · simp only [Prod.snd_sub, horizLift, vertLift]
      rw [← h2, hB]
      simp only [lieBracket]
      abel

end X177w6E

theorem OMA.solution : type_of% @OMA.S_mo_489655.main :=
  ⟨X177w6E.part1, X177w6E.part2, X177w6E.part3, X177w6E.part4⟩
