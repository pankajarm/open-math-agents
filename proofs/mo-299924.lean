import OMAStatements.S_mo_299924
import Mathlib

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_299924.main := by
  intro E F A B _ _ _ _ _ _ _ _ _ _ _ _ X Y _ _ _ _ hsX hsY hiX hiY f hf x
  let P : E →L[ℝ] A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (fun z : X => (z : A)) x
  let Q : E →L[ℝ] B := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (fun z : X => (f z : B)) x
  have hP : Function.Injective (P : E →ₗ[ℝ] A) := hiX x
  let e := LinearEquiv.ofInjective (P : E →ₗ[ℝ] A) hP
  refine ⟨LinearMap.range (P : E →ₗ[ℝ] A), (Q : E →ₗ[ℝ] B) ∘ₗ e.symm.toLinearMap, ?_⟩
  intro c d hxs hcx hfs hdf hcm hcsm hdm hdsm
  have h0t : (0 : E) ∈ c.target := by rw [← hcx]; exact c.map_source hxs
  have h0t' : (0 : F) ∈ d.target := by rw [← hdf]; exact d.map_source hfs
  have hx0 : c.symm 0 = x := by rw [← hcx]; exact c.left_inv hxs
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm 0 :=
    (hcsm.contMDiffAt (c.open_target.mem_nhds h0t)).mdifferentiableAt hinf
  have hcd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
    (hcm.contMDiffAt (c.open_source.mem_nhds hxs)).mdifferentiableAt hinf
  have hdsd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) d.symm 0 :=
    (hdsm.contMDiffAt (d.open_target.mem_nhds h0t')).mdifferentiableAt hinf
  have hdd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) d (f x) :=
    (hdm.contMDiffAt (d.open_source.mem_nhds hfs)).mdifferentiableAt hinf
  have hiXd : ∀ y : X, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A) (fun z : X => (z : A)) y :=
    fun y => hsX.mdifferentiableAt hinf
  have hiYd : ∀ y : Y, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, B) (fun z : Y => (z : B)) y :=
    fun y => hsY.mdifferentiableAt hinf
  have hfd : ∀ y : X, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f y :=
    fun y => hf.mdifferentiableAt hinf
  subst hx0
  let M : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm 0
  let N : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm 0)
  -- M is surjective
  have hMN : ∀ w, M (N w) = w := by
    intro w
    have heq : (c.symm ∘ c) =ᶠ[nhds (c.symm 0)] id := by
      filter_upwards [c.open_source.mem_nhds hxs] with z hz
      exact c.left_inv hz
    have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      (g := c.symm) (f := c) (x := c.symm 0) hcsd hcd hcx w
    rw [heq.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  have hfirst : ∀ v, fderiv ℝ (fun z : E => (c.symm z : A)) (0 : E) v = P (M v) := by
    intro v
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply_of_eq (g := fun z : X => (z : A)) (f := c.symm) (x := 0)
      (hiXd _) hcsd rfl v
  have hsecond : ∀ v, fderiv ℝ (fun z : F => (d.symm z : B)) (0 : F)
      (fderiv ℝ (fun z : E => d (f (c.symm z))) (0 : E) v) = Q (M v) := by
    intro v
    have hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, B) (fun z : F => (d.symm z : B)) 0 :=
      (hiYd _).comp 0 hdsd
    have hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun z : E => d (f (c.symm z))) 0 :=
      (hdd.comp _ (hfd _)).comp 0 hcsd
    rw [← mfderiv_eq_fderiv, ← mfderiv_eq_fderiv]
    have h1 := mfderiv_comp_apply_of_eq (g := fun z : F => (d.symm z : B))
      (f := fun z : E => d (f (c.symm z))) (x := 0) hg hh hdf v
    refine Eq.trans h1.symm ?_
    have heq : ((fun z : F => (d.symm z : B)) ∘ (fun z : E => d (f (c.symm z))))
        =ᶠ[nhds 0] ((fun z : X => (f z : B)) ∘ c.symm) := by
      have hcont : ContinuousAt (fun z : E => f (c.symm z)) 0 :=
        hf.continuous.continuousAt.comp (c.continuousAt_symm h0t)
      filter_upwards [hcont.preimage_mem_nhds (d.open_source.mem_nhds hfs)] with z hz
      simp only [Function.comp_apply]
      rw [d.left_inv hz]
    rw [heq.mfderiv_eq]
    exact mfderiv_comp_apply_of_eq (g := fun z : X => (f z : B)) (f := c.symm) (x := 0)
      ((hiYd _).comp _ (hfd _)) hcsd rfl v
  ext ⟨a, b⟩
  simp only [Set.mem_range, Prod.mk.injEq, hfirst, hsecond]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨e (M v), ?_, ?_⟩
    · rfl
    · simp
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨N (e.symm t), ?_, ?_⟩
    · rw [hMN]
      have := LinearEquiv.ofInjective_apply (P : E →ₗ[ℝ] A) (h := hP) (e.symm t)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this.symm
    · rw [hMN]; rfl
