import OMAStatements.S_mo_157536_c2
import Mathlib

namespace MO157536C2
open OMA.S_mo_157536_c2
open scoped ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map with invertible derivative at `x`, smooth on an open set, is a smooth chart near `x`. -/
theorem chart (h : E → E) (Ω : Set E) (x : E) (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hh : ContDiffOn ℝ ∞ h Ω)
    (hd : fderiv ℝ h x = ContinuousLinearMap.id ℝ E) :
    ∃ φ : OpenPartialHomeomorph E E, (φ : E → E) = h ∧ x ∈ φ.source ∧ φ.source ⊆ Ω ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ p ∈ φ.source, ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = fderiv ℝ h p := by
  have hat : ∀ p ∈ Ω, ContDiffAt ℝ ∞ h p := fun p hp => hh.contDiffAt (hΩ.mem_nhds hp)
  have hD : HasFDerivAt h ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
    have := ((hat x hx).differentiableAt (by simp)).hasFDerivAt
    rw [hd] at this
    exact this
  let e := (hat x hx).toOpenPartialHomeomorph h hD (by simp)
  have he : (e : E → E) = h := (hat x hx).toOpenPartialHomeomorph_coe hD (by simp)
  have hxe : x ∈ e.source := (hat x hx).mem_toOpenPartialHomeomorph_source hD (by simp)
  have hc : ContinuousOn (fderiv ℝ h) Ω := hh.continuousOn_fderiv_of_isOpen hΩ (by simp)
  let S := Ω ∩ fderiv ℝ h ⁻¹' (Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E))
  have hS : IsOpen S := hc.isOpen_inter_preimage hΩ ContinuousLinearEquiv.isOpen
  have hxS : x ∈ S := ⟨hx, ContinuousLinearEquiv.refl ℝ E, by rw [hd]; rfl⟩
  refine ⟨e.restrOpen S hS, by simpa using he, by simp [hxe, hxS], ?_, ?_, ?_⟩
  · intro p hp
    simp at hp
    exact hp.2.1
  · intro q hq
    apply ContDiffAt.contDiffWithinAt
    have hq' := (e.restrOpen S hS).map_target hq
    have hpS : (e.restrOpen S hS).symm q ∈ S := by
      have := hq'
      rw [OpenPartialHomeomorph.restrOpen_source] at this
      exact this.2
    obtain ⟨A, hA⟩ := hpS.2
    have hco : ((e.restrOpen S hS : OpenPartialHomeomorph E E) : E → E) = h := by simpa using he
    refine (e.restrOpen S hS).contDiffAt_symm (f₀' := A) hq ?_ ?_
    · rw [hco, hA]
      exact ((hat _ hpS.1).differentiableAt (by simp)).hasFDerivAt
    · rw [hco]; exact hat _ hpS.1
  · intro p hp
    rw [OpenPartialHomeomorph.restrOpen_source] at hp
    exact hp.2.2

/-- Transversality makes the joint derivative surjective. -/
theorem joint_surj {ι : Type} [Fintype ι] {F : ι → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] (L : ∀ i, E →L[ℝ] F i) (hs : ∀ i, Function.Surjective (L i))
    (ht : Module.finrank ℝ (E ⧸ ⨅ i, LinearMap.ker (L i : E →ₗ[ℝ] F i)) =
      ∑ i, Module.finrank ℝ (E ⧸ LinearMap.ker (L i : E →ₗ[ℝ] F i))) :
    Function.Surjective (LinearMap.pi fun i => (L i : E →ₗ[ℝ] F i)) := by
  have hq : ∀ i, Module.finrank ℝ (E ⧸ LinearMap.ker (L i : E →ₗ[ℝ] F i)) = Module.finrank ℝ (F i) :=
    fun i => ((L i : E →ₗ[ℝ] F i).quotKerEquivOfSurjective (hs i)).finrank_eq
  have : ∀ i, FiniteDimensional ℝ (F i) := fun i =>
    Module.Finite.of_surjective (L i : E →ₗ[ℝ] F i) (hs i)
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi_fintype, ← Finset.sum_congr rfl (fun i _ => hq i), ← ht, ← LinearMap.ker_pi]
  exact ((LinearMap.pi fun i => (L i : E →ₗ[ℝ] F i)).quotKerEquivRange.finrank_eq).symm

/-- A curve with zero second derivative, starting at zero with zero velocity, is zero. -/
theorem zero_of_acc {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (u : ℝ → G) (J : Set ℝ)
    (hJ : IsOpen J) (hp : IsPreconnected J) (h1 : ContDiffOn ℝ ∞ u J)
    (h2 : ∀ t ∈ J, deriv (deriv u) t = 0) (t₀ : ℝ) (h0 : t₀ ∈ J) (a : u t₀ = 0) (b : deriv u t₀ = 0) :
    ∀ t ∈ J, u t = 0 := by
  have d1 : DifferentiableOn ℝ u J := h1.differentiableOn (by simp)
  have d2 : DifferentiableOn ℝ (deriv u) J :=
    (h1.deriv_of_isOpen (m := 1) hJ (by norm_cast)).differentiableOn (by simp)
  have e1 : ∀ t ∈ J, deriv u t = 0 := fun t ht => by
    rw [hJ.is_const_of_deriv_eq_zero hp d2 h2 ht h0, b]
  intro t ht
  rw [hJ.is_const_of_deriv_eq_zero hp d1 e1 ht h0, a]

end MO157536C2

open OMA.S_mo_157536_c2 MO157536C2 in
open scoped ContDiff InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_157536_c2.main := by
  intro E _ _ _ ι _ F _ _ f Ω x hΩ hx hf h0 hs ht
  have : ∀ i, FiniteDimensional ℝ (F i) := fun i =>
    Module.Finite.of_surjective (fderiv ℝ (f i) x : E →ₗ[ℝ] F i) (hs i)
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.2 (joint_surj (fun i => fderiv ℝ (f i) x) hs ht))
  have hR' : ∀ (y : ∀ i, F i) i, fderiv ℝ (f i) x (R y) = y i := fun y i => by
    have := congrFun (LinearMap.congr_fun hR y) i
    simpa using this
  let R' : (∀ i, F i) →L[ℝ] E := LinearMap.toContinuousLinearMap R
  let L : E →L[ℝ] (∀ i, F i) := ContinuousLinearMap.pi fun i => fderiv ℝ (f i) x
  let h : E → E := fun y => R' (fun i => f i y) + ((y - x) - R' (L (y - x)))
  have hL : ∀ y i, fderiv ℝ (f i) x (h y) = f i y := fun y i => by
    have a := hR' (fun i => f i y) i
    have b := hR' (L (y - x)) i
    have c : L (y - x) i = fderiv ℝ (f i) x (y - x) := rfl
    show fderiv ℝ (f i) x (R (fun i => f i y) + ((y - x) - R (L (y - x)))) = f i y
    rw [map_add, map_sub (fderiv ℝ (f i) x) (y - x), a, b, c, sub_self, add_zero]
  have hsm : ContDiffOn ℝ ∞ h Ω := by
    refine (R'.contDiff.comp_contDiffOn (contDiffOn_pi.2 hf)).add ?_
    exact ContDiff.contDiffOn (by fun_prop)
  have hda : ∀ p ∈ Ω, ∀ i, DifferentiableAt ℝ (f i) p := fun p hp i =>
    ((hf i).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hdh : ∀ p ∈ Ω, DifferentiableAt ℝ h p := fun p hp =>
    (hsm.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hDx : fderiv ℝ h x = ContinuousLinearMap.id ℝ E := by
    have a : HasFDerivAt (fun y => fun i => f i y) L x :=
      hasFDerivAt_pi.2 fun i => (hda x hx i).hasFDerivAt
    have b : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x
    have c := (R'.hasFDerivAt.comp x a).add (b.sub ((R'.comp L).hasFDerivAt.comp x b))
    have d : HasFDerivAt h _ x := c
    rw [d.fderiv]
    ext v
    simp
  -- derivative form of `hL`
  have hLd : ∀ p ∈ Ω, ∀ i v, fderiv ℝ (f i) x (fderiv ℝ h p v) = fderiv ℝ (f i) p v := by
    intro p hp i v
    have a := (fderiv ℝ (f i) x).hasFDerivAt.comp p (hdh p hp).hasFDerivAt
    have b : (fun y => fderiv ℝ (f i) x (h y)) = f i := funext fun y => hL y i
    have a' : HasFDerivAt (fun y => fderiv ℝ (f i) x (h y)) _ p := a
    rw [b] at a'
    rw [a'.fderiv]; rfl
  obtain ⟨φ, hφ, hxs, hsub, hsymm, hinv⟩ := chart h Ω x hΩ hx hsm hDx
  refine ⟨φ, hxs, hsub, hφ ▸ hsm.mono hsub, hsymm, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    obtain ⟨A, hA⟩ := hinv p hp
    rw [metric, hφ, ← hA]
    exact real_inner_self_pos.2 (by simpa using hv)
  · intro v w
    rw [metric, hφ, hDx]; rfl
  · intro i p _
    rw [hφ, tangent, LinearMap.mem_ker]
    exact ⟨fun H => (hL p i).trans H, fun H => (hL p i).symm.trans H⟩
  · intro i γ J hJ hJp hm hg t₀ ht₀ hz hv
    obtain ⟨hg1, hg2⟩ := hg
    rw [hφ] at hg2
    have hmΩ : Set.MapsTo γ J Ω := fun t ht => hsub (hm ht)
    have hu : ContDiffOn ℝ ∞ (h ∘ γ) J := hsm.comp hg1 hmΩ
    have hw : (f i ∘ γ) = fun t => fderiv ℝ (f i) x ((h ∘ γ) t) := funext fun t => (hL (γ t) i).symm
    have hdu : ∀ t ∈ J, DifferentiableAt ℝ (h ∘ γ) t := fun t ht =>
      (hu.contDiffAt (hJ.mem_nhds ht)).differentiableAt (by simp)
    have hd1 : ∀ t ∈ J, deriv (f i ∘ γ) t = fderiv ℝ (f i) x (deriv (h ∘ γ) t) := fun t ht => by
      rw [hw]
      exact ((fderiv ℝ (f i) x).hasFDerivAt.comp_hasDerivAt t (hdu t ht).hasDerivAt).deriv
    refine zero_of_acc (f i ∘ γ) J hJ hJp ((hf i).comp hg1 hmΩ) ?_ t₀ ht₀ hz ?_
    · intro t ht
      have hev : deriv (f i ∘ γ) =ᶠ[nhds t] fun s => fderiv ℝ (f i) x (deriv (h ∘ γ) s) :=
        Filter.eventually_of_mem (hJ.mem_nhds ht) hd1
      have d2 : DifferentiableAt ℝ (deriv (h ∘ γ)) t :=
        ((hu.deriv_of_isOpen (m := 1) hJ (by norm_cast)).differentiableOn (by simp)).differentiableAt
          (hJ.mem_nhds ht)
      have d3 : deriv (fun s => fderiv ℝ (f i) x (deriv (h ∘ γ) s)) t = _ :=
        ((fderiv ℝ (f i) x).hasFDerivAt.comp_hasDerivAt t d2.hasDerivAt).deriv
      rw [hev.deriv_eq, d3, hg2 t ht, map_zero]
    · have dγ : DifferentiableAt ℝ γ t₀ :=
        (hg1.contDiffAt (hJ.mem_nhds ht₀)).differentiableAt (by simp)
      rw [((hda _ (hmΩ ht₀) i).hasFDerivAt.comp_hasDerivAt t₀ dγ.hasDerivAt).deriv]
      exact hv
  · intro i p hp hz v hv hT
    have e : h (expMap φ p v) = φ p + fderiv ℝ φ p v := by
      rw [← hφ]; exact φ.right_inv hT
    rw [← hL, e, hφ, map_add, hL, hz, zero_add, hLd p (hsub hp)]
    exact hv
