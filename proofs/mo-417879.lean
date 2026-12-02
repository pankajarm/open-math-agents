import OMAStatements.S_mo_417879
import Mathlib

namespace OMA.S_mo_417879.Pf

open CategoryTheory Topology Filter

universe u v

variable {O : Type u} [Groupoid.{v} O]

def pairOf (a γ : Arrow O) (h : source γ = source a) : Composable O :=
  ⟨(multiply ⟨(a, inverse γ), h⟩, γ), rfl⟩

theorem mult_pairOf (a γ : Arrow O) (h : source γ = source a) :
    multiply (pairOf a γ h) = a := by
  obtain ⟨X, Y, φ⟩ := a
  obtain ⟨X', Y', ψ⟩ := γ
  simp only [source] at h
  subst h
  refine congrArg (Sigma.mk X') (congrArg (Sigma.mk Y) ?_)
  simp only [pairOf, multiply, inverse, source, target]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Groupoid.inv_eq_inv,
    IsIso.hom_inv_id_assoc]

theorem eq_pairOf (p : Composable O) : p = pairOf (multiply p) p.1.2 rfl := by
  obtain ⟨⟨⟨X1, Y1, φ1⟩, ⟨X2, Y2, φ2⟩⟩, h⟩ := p
  simp only [target, source] at h
  subst h
  apply Subtype.ext
  simp [pairOf, multiply, inverse, source, target]

def fiberEquiv (a : Arrow O) :
    {p : Composable O // multiply p = a} ≃ {γ : Arrow O // source γ = source a} where
  toFun p := ⟨p.1.1.2, by have h := congrArg source p.2; exact h⟩
  invFun γ := ⟨pairOf a γ.1 γ.2, mult_pairOf a γ.1 γ.2⟩
  left_inv p := by
    obtain ⟨p, rfl⟩ := p
    apply Subtype.ext
    exact (eq_pairOf p).symm
  right_inv γ := rfl

theorem conv_eq (f g : Arrow O → ℂ) (a : Arrow O) :
    convolution f g a =
      ∑ᶠ γ : {γ : Arrow O // source γ = source a}, f (pairOf a γ.1 γ.2).1.1 * g γ.1 :=
  (finsum_comp_equiv (fiberEquiv a).symm).symm

variable [TopologicalSpace O] [TopologicalSpace (Arrow O)]

open Classical in
noncomputable def termFun (e : OpenPartialHomeomorph (Arrow O) O)
    (hse : (source : Arrow O → O) = e) (f g : Arrow O → ℂ) (a : Arrow O) : ℂ :=
  if h : source a ∈ e.target then
    f (pairOf a (e.symm (source a))
      (by rw [congrFun hse (e.symm (source a))]; exact e.right_inv h)).1.1 *
      g (e.symm (source a))
  else 0

theorem termFun_cont (e : OpenPartialHomeomorph (Arrow O) O)
    (hse : (source : Arrow O → O) = e) (f g : Arrow O → ℂ)
    (hsc : Continuous (source : Arrow O → O))
    (hi : Continuous (inverse : Arrow O → Arrow O))
    (hm : Continuous (multiply : Composable O → Arrow O))
    (hf : Continuous f) (hg : Continuous g) (a₀ : Arrow O) (ha₀ : source a₀ ∈ e.target) :
    ContinuousAt (termFun e hse f g) a₀ := by
  set N : Set (Arrow O) := source ⁻¹' e.target with hN
  have hNo : IsOpen N := e.open_target.preimage hsc
  refine ContinuousOn.continuousAt ?_ (hNo.mem_nhds ha₀)
  rw [continuousOn_iff_continuous_domRestrict]
  have hh : ∀ a : N, source (e.symm (source a.1)) = source a.1 := by
    intro a
    rw [congrFun hse (e.symm (source a.1))]
    exact e.right_inv a.2
  have hσ : Continuous (fun a : N => e.symm (source a.1)) :=
    e.continuousOn_symm.comp_continuous (hsc.comp continuous_subtype_val) (fun a => a.2)
  have heq : N.domRestrict (termFun e hse f g) = fun a : N =>
      f (multiply ⟨(a.1, inverse (e.symm (source a.1))), hh a⟩) * g (e.symm (source a.1)) := by
    funext a
    simp only [Set.domRestrict_apply, termFun, dif_pos (show source a.1 ∈ e.target from a.2)]
    rfl
  rw [heq]
  refine (hf.comp (hm.comp ?_)).mul (hg.comp hσ)
  exact Continuous.subtype_mk (continuous_subtype_val.prodMk (hi.comp hσ)) _

theorem main' [T2Space (Arrow O)]
    (hs : IsLocalHomeomorph (source : Arrow O → O))
    (hu : Continuous (unit : O → Arrow O))
    (hi : Continuous (inverse : Arrow O → Arrow O))
    (hm : Continuous (multiply : Composable O → Arrow O))
    (f g : Arrow O → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hcg : HasCompactSupport g) : Continuous (convolution f g) := by
  have hT2 : T2Space O := T2Space.of_injective_continuous (f := (unit : O → Arrow O))
    (fun x y h => by have := congrArg source h; exact this) hu
  have hsc : Continuous (source : Arrow O → O) := hs.continuous
  choose e he hse using hs
  have hev : ∀ β γ, e β γ = source γ := fun β γ => (congrFun (hse β) γ).symm
  rw [continuous_iff_continuousAt]
  intro a₀
  set K := tsupport g with hKdef
  have hK : IsCompact K := hcg
  set F : Set (Arrow O) := K ∩ source ⁻¹' {source a₀} with hFdef
  have hFc : IsCompact F := hK.inter_right (isClosed_singleton.preimage hsc)
  obtain ⟨b, hbF, hbfin, hFb⟩ := hFc.elim_finite_subcover_image
    (b := F) (c := fun β => (e β).source) (fun β _ => (e β).open_source)
    (fun γ hγ => Set.mem_iUnion₂.2 ⟨γ, hγ, he γ⟩)
  have hFsub : F ⊆ b := by
    intro γ hγ
    obtain ⟨β, hβ, hγβ⟩ := Set.mem_iUnion₂.1 (hFb hγ)
    have h1 : e β γ = e β β := by
      rw [hev, hev, (hbF hβ).2, hγ.2]
    have : γ = β := (e β).injOn hγβ (he β) h1
    rw [this]; exact hβ
  have hFfin : F.Finite := hbfin.subset hFsub
  obtain ⟨V, hV, hVd⟩ := hFfin.t2_separation
  set U : Arrow O → Set (Arrow O) := fun β => V β ∩ (e β).source with hUdef
  have hUo : ∀ β, IsOpen (U β) := fun β => (hV β).2.inter (e β).open_source
  set K' := K \ ⋃ β ∈ F, U β with hK'def
  have hK' : IsCompact K' := hK.diff (isOpen_biUnion fun β _ => hUo β)
  have hcl : IsClosed (source '' K') := (hK'.image hsc).isClosed
  have hx₀ : source a₀ ∉ source '' K' := by
    rintro ⟨γ, ⟨hγK, hγU⟩, hγ⟩
    exact hγU (Set.mem_iUnion₂.2 ⟨γ, ⟨hγK, hγ⟩, (hV γ).1, he γ⟩)
  have hN1 : ∀ᶠ a in 𝓝 a₀, source a ∉ source '' K' :=
    hsc.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hx₀)
  have hN2 : ∀ᶠ a in 𝓝 a₀, ∀ β ∈ F, source a ∈ (e β) '' U β := by
    refine (Filter.eventually_all_finite hFfin).2 fun β hβ => ?_
    have hW : IsOpen ((e β) '' U β) :=
      (e β).isOpen_image_of_subset_source (hUo β) Set.inter_subset_right
    have hx : source a₀ ∈ (e β) '' U β := ⟨β, ⟨(hV β).1, he β⟩, by rw [hev, hβ.2]⟩
    exact hsc.continuousAt.preimage_mem_nhds (hW.mem_nhds hx)
  have hN3 : ∀ β ∈ F, source a₀ ∈ (e β).target := by
    intro β hβ
    rw [← hβ.2, ← hev]
    exact (e β).map_source (he β)
  have hsum : convolution f g =ᶠ[𝓝 a₀]
      fun a => ∑ β ∈ hFfin.toFinset, termFun (e β) (hse β) f g a := by
    classical
    filter_upwards [hN1, hN2] with a ha1 ha2
    have hT : ∀ β ∈ F, source a ∈ (e β).target := by
      intro β hβ
      obtain ⟨γ, hγ, hγe⟩ := ha2 β hβ
      rw [← hγe]; exact (e β).map_source hγ.2
    have hσU : ∀ β ∈ F, (e β).symm (source a) ∈ U β := by
      intro β hβ
      obtain ⟨γ, hγ, hγe⟩ := ha2 β hβ
      rw [← hγe, (e β).left_inv hγ.2]; exact hγ
    have hss : ∀ β ∈ F, source ((e β).symm (source a)) = source a := by
      intro β hβ
      rw [congrFun (hse β) ((e β).symm (source a))]
      exact (e β).right_inv (hT β hβ)
    rw [conv_eq]
    set S := {γ : Arrow O // source γ = source a}
    let φ : {β // β ∈ hFfin.toFinset} → S := fun β =>
      ⟨(e β.1).symm (source a), hss β.1 (hFfin.mem_toFinset.1 β.2)⟩
    have hφinj : Function.Injective φ := by
      intro β₁ β₂ h12
      have h1 := hσU β₁.1 (hFfin.mem_toFinset.1 β₁.2)
      have h2 := hσU β₂.1 (hFfin.mem_toFinset.1 β₂.2)
      have h12' : (e β₁.1).symm (source a) = (e β₂.1).symm (source a) := congrArg Subtype.val h12
      by_contra hne
      have hne' : β₁.1 ≠ β₂.1 := fun h => hne (Subtype.ext h)
      have hd := hVd (hFfin.mem_toFinset.1 β₁.2) (hFfin.mem_toFinset.1 β₂.2) hne'
      rw [h12'] at h1
      exact Set.disjoint_left.1 hd h1.1 h2.1
    have hsupp : Function.support
        (fun γ : S => f (pairOf a γ.1 γ.2).1.1 * g γ.1) ⊆
          ↑(hFfin.toFinset.attach.image φ) := by
      intro γ hγ
      have hgγ : g γ.1 ≠ 0 := by
        intro h0; apply hγ; simp [h0]
      have hγK : γ.1 ∈ K := subset_tsupport g hgγ
      have hγU : γ.1 ∈ ⋃ β ∈ F, U β := by
        by_contra hc
        exact ha1 ⟨γ.1, ⟨hγK, hc⟩, γ.2⟩
      obtain ⟨β, hβ, hγβ⟩ := Set.mem_iUnion₂.1 hγU
      have hσ := hσU β hβ
      have heq : (e β).symm (source a) = γ.1 := by
        apply (e β).injOn hσ.2 hγβ.2
        rw [hev, hev, hss β hβ, γ.2]
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
      exact ⟨⟨β, by simpa using hβ⟩, Subtype.ext heq⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image (fun x _ y _ h => hφinj h),
      ← Finset.sum_attach hFfin.toFinset]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hβ : β.1 ∈ F := hFfin.mem_toFinset.1 β.2
    simp only [termFun, dif_pos (hT β.1 hβ)]
    rfl
  refine ContinuousAt.congr_of_eventuallyEq ?_ hsum
  refine tendsto_finsetSum _ fun β hβ => ?_
  exact termFun_cont (e β) (hse β) f g hsc hi hm hf hg a₀ (hN3 β (hFfin.mem_toFinset.1 hβ))

end OMA.S_mo_417879.Pf

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_417879.main := by
  intro O _ _ _ _ hs _ hu hi hm f g hf hg _ hcg
  exact OMA.S_mo_417879.Pf.main' hs hu hi hm f g hf hg hcg
