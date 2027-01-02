import OMAStatements.S_mo_231743_c2
import Mathlib

namespace IndNorm

open OMA.S_mo_231743_c2 Representation

variable {k G W : Type} [Field k] [Group G] [AddCommGroup W] [Module k W] {H : Subgroup G}

private lemma mk_act (σ : Representation k H W) (g x : G) (w : W) :
    ind H.subtype σ g (IndV.mk H.subtype σ x w) = IndV.mk H.subtype σ (x * g⁻¹) w := ind_mk _ _ _ _ _

private lemma mk_one_sig (σ : Representation k H W) (h : H) (w : W) :
    IndV.mk H.subtype σ 1 (σ h w) = ind H.subtype σ h (IndV.mk H.subtype σ 1 w) := by
  rw [mk_act, one_mul]
  have := Coinvariants.mk_inv_tmul (ρ := (leftRegular k G).comp H.subtype) (τ := σ) (MonoidAlgebra.single 1 1) w h
  have e : ((leftRegular k G).comp H.subtype) h⁻¹ (MonoidAlgebra.single 1 1) = MonoidAlgebra.single ((h : G)⁻¹) 1 := by
    simp
  rw [e] at this
  exact this.symm

private lemma mk_eq (σ : Representation k H W) (x : G) (w : W) :
    IndV.mk H.subtype σ x w = ind H.subtype σ x⁻¹ (IndV.mk H.subtype σ 1 w) := by
  rw [mk_act, one_mul, inv_inv]

private lemma el_mul (σ : Representation k H W) (g g' : G) : el σ (g * g') = el σ g * el σ g' :=
  Subtype.ext (map_mul (indGL σ) g g')

/-- The map from the induced space given by Frobenius reciprocity. -/
private noncomputable def frob (σ : Representation k H W) (α : MulAut (Gam σ)) (S : W →ₗ[k] IndSp σ)
    (hS : ∀ h : H, S ∘ₗ σ h = ((α (el σ h)).1 : Module.End k (IndSp σ)) ∘ₗ S) : IndSp σ →ₗ[k] IndSp σ :=
  Coinvariants.lift _ (TensorProduct.lift ((Finsupp.lift (W →ₗ[k] IndSp σ) k G
      (fun x => ((α (el σ x⁻¹)).1 : Module.End k (IndSp σ)) ∘ₗ S)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) (by
    intro h
    ext x w
    have h1 := LinearMap.congr_fun (hS h) w
    simp only [LinearMap.comp_apply] at h1
    have h2 : α (el σ ((h : G) * x)⁻¹) * α (el σ h) = α (el σ x⁻¹) := by
      rw [← map_mul, ← el_mul]; congr 2; group
    have h3 : ∀ v, ((α (el σ ((h : G) * x)⁻¹)).1 : Module.End k (IndSp σ)) (((α (el σ h)).1 : Module.End k (IndSp σ)) v) =
        ((α (el σ x⁻¹)).1 : Module.End k (IndSp σ)) v := by
      intro v; rw [← h2]; rfl
    rw [mul_inv_rev] at h3
    simp [h1, h3])

private lemma frob_mk (σ : Representation k H W) (α : MulAut (Gam σ)) (S : W →ₗ[k] IndSp σ)
    (hS : ∀ h : H, S ∘ₗ σ h = ((α (el σ h)).1 : Module.End k (IndSp σ)) ∘ₗ S) (x : G) (w : W) :
    frob σ α S hS (IndV.mk H.subtype σ x w) = ((α (el σ x⁻¹)).1 : Module.End k (IndSp σ)) (S w) := by
  simp [frob]

private lemma nm (σ : Representation k H W) (T : Subgroup.normalizer (Gam σ : Set (Module.End k (IndSp σ))ˣ)) (γ : Gam σ) :
    (((Gam σ).normalizerMonoidHom T) γ).1 = T.1 * γ.1 * T.1⁻¹ := rfl

private lemma nmE (σ : Representation k H W) (T : Subgroup.normalizer (Gam σ : Set (Module.End k (IndSp σ))ˣ)) (γ : Gam σ)
    (v : IndSp σ) :
    (T.1 : Module.End k (IndSp σ)) ((γ.1 : Module.End k (IndSp σ)) v) =
      ((((Gam σ).normalizerMonoidHom T) γ).1 : Module.End k (IndSp σ)) ((T.1 : Module.End k (IndSp σ)) v) := by
  have : T.1 * γ.1 = (((Gam σ).normalizerMonoidHom T) γ).1 * T.1 := by rw [nm]; group
  exact LinearMap.congr_fun (congrArg Units.val this) v

private lemma schur [IsAlgClosed k] (σ : Representation k H W) [FiniteDimensional k (IndSp σ)] (hI : Irr σ)
    (T : Module.End k (IndSp σ)) (hT : ∀ g v, T (ind H.subtype σ g v) = ind H.subtype σ g (T v)) :
    ∃ c : k, T = c • 1 := by
  haveI := hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  rcases hI.2 (Module.End.eigenspace T c) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hT, hv, map_smul]) with h | h
  · exact absurd h hc
  · refine LinearMap.ext fun v => ?_
    have : v ∈ Module.End.eigenspace T c := by rw [h]; trivial
    exact Module.End.mem_eigenspace_iff.1 this

private lemma kerTriv [IsAlgClosed k] (σ : Representation k H W) [FiniteDimensional k (IndSp σ)] (hI : Irr σ)
    (T : Subgroup.normalizer (Gam σ : Set (Module.End k (IndSp σ))ˣ)) : (Gam σ).normalizerMonoidHom T = 1 ↔
      ∃ c : k, (T.1 : Module.End k (IndSp σ)) = c • 1 := by
  constructor
  · intro h
    refine schur σ hI _ fun g v => ?_
    have := nmE σ T (el σ g) v
    rw [h] at this
    exact this
  · rintro ⟨c, hc⟩
    ext1 γ
    apply Subtype.ext
    rw [nm]
    have : T.1 * γ.1 = γ.1 * T.1 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [this, mul_assoc, mul_inv_cancel, mul_one]; rfl

private lemma mk1_ne (σ : Representation k H W) (hI : Irr σ) : IndV.mk H.subtype σ 1 ≠ 0 := by
  intro h
  haveI := hI.1
  obtain ⟨v, hv⟩ := exists_ne (0 : IndSp σ)
  have : (LinearMap.id : IndSp σ →ₗ[k] IndSp σ) = 0 := by
    apply IndV.hom_ext
    intro x
    apply LinearMap.ext
    intro w
    change IndV.mk H.subtype σ x w = 0
    rw [mk_eq, h]; simp
  exact hv (LinearMap.congr_fun this v)

private lemma crit (σ : Representation k H W) [FiniteDimensional k (IndSp σ)] (hI : Irr σ) (α : MulAut (Gam σ)) :
    α ∈ A σ ↔ ∃ S : W →ₗ[k] IndSp σ, S ≠ 0 ∧
      ∀ h : H, S ∘ₗ σ h = ((α (el σ h)).1 : Module.End k (IndSp σ)) ∘ₗ S := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨(T.1 : Module.End k (IndSp σ)) ∘ₗ IndV.mk H.subtype σ 1, ?_, ?_⟩
    · intro h
      apply mk1_ne σ hI
      refine LinearMap.ext fun w => ?_
      have h1 := congrArg ((T.1⁻¹ : (Module.End k (IndSp σ))ˣ) : Module.End k (IndSp σ)) (LinearMap.congr_fun h w)
      have h2 : ∀ v, ((T.1⁻¹ : (Module.End k (IndSp σ))ˣ) : Module.End k (IndSp σ)) ((T.1 : Module.End k (IndSp σ)) v) = v :=
        fun v => LinearMap.congr_fun (Units.inv_mul T.1) v
      rw [LinearMap.comp_apply, h2] at h1
      rw [h1]; simp
    · intro h
      refine LinearMap.ext fun w => ?_
      change (T.1 : Module.End k (IndSp σ)) (IndV.mk H.subtype σ 1 (σ h w)) = _
      rw [mk_one_sig]
      exact nmE σ T (el σ h) _
  · rintro ⟨S, hS0, hS⟩
    let F := frob σ α S hS
    have hF : ∀ (g : G) v, F (ind H.subtype σ g v) = ((α (el σ g)).1 : Module.End k (IndSp σ)) (F v) := by
      intro g v
      have : F ∘ₗ ind H.subtype σ g = ((α (el σ g)).1 : Module.End k (IndSp σ)) ∘ₗ F := by
        apply IndV.hom_ext
        intro x
        apply LinearMap.ext
        intro w
        change F (ind H.subtype σ g (IndV.mk H.subtype σ x w)) =
          ((α (el σ g)).1 : Module.End k (IndSp σ)) (F (IndV.mk H.subtype σ x w))
        rw [mk_act, frob_mk, frob_mk, mul_inv_rev, inv_inv, el_mul, map_mul]; rfl
      exact LinearMap.congr_fun this v
    have hinj : LinearMap.ker F = ⊥ := by
      rcases hI.2 (LinearMap.ker F) (fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; rw [hF, hv, map_zero]) with h | h
      · exact h
      · exfalso; apply hS0; refine LinearMap.ext fun w => ?_
        have h1 : F (IndV.mk H.subtype σ 1 w) = 0 := by
          rw [← LinearMap.mem_ker, h]; trivial
        rw [frob_mk, inv_one] at h1
        have h2 : α (el σ 1) = 1 := by
          have : el σ 1 = 1 := Subtype.ext (map_one (indGL σ))
          rw [this, map_one]
        rw [h2] at h1
        exact h1
    let T := LinearMap.GeneralLinearGroup.generalLinearEquiv k (IndSp σ) |>.symm
      (LinearEquiv.ofInjectiveEndo F (LinearMap.ker_eq_bot.1 hinj))
    have hT : (T : Module.End k (IndSp σ)) = F := rfl
    have hc : ∀ γ : Gam σ, T * γ.1 * T⁻¹ = (α γ).1 := by
      rintro ⟨_, g, rfl⟩
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      refine LinearMap.ext fun v => ?_
      exact hF g v
    refine ⟨⟨T, ?_⟩, ?_⟩
    · rw [Subgroup.mem_normalizer_iff]
      intro u
      constructor
      · intro hu
        have := hc ⟨u, hu⟩
        rw [show T * u * T⁻¹ = _ from this]; exact (α _).2
      · intro hu
        have := hc (α.symm ⟨_, hu⟩)
        rw [MulEquiv.apply_symm_apply] at this
        have h3 : u = (α.symm ⟨_, hu⟩).1 := mul_left_cancel (mul_right_cancel this.symm)
        rw [h3]; exact (α.symm _).2
    · ext1 γ
      exact Subtype.ext (hc γ)

end IndNorm

open OMA.S_mo_231743_c2 IndNorm Representation in
theorem OMA.solution : type_of% @OMA.S_mo_231743_c2.main := by
  intro k G W _ _ _ _ _ H σ hfd hI
  haveI := hfd
  refine ⟨kerTriv σ hI, crit σ hI, ?_, ?_⟩
  · intro α γ S h
    rw [crit σ hI]
    refine ⟨((γ⁻¹).1 : Module.End k (IndSp σ)) ∘ₗ IndV.mk H.subtype σ 1 ∘ₗ S.toLinearMap, ?_, ?_⟩
    · intro h0
      apply mk1_ne σ hI
      refine LinearMap.ext fun w => ?_
      have h1 := congrArg (γ.1 : Module.End k (IndSp σ)) (LinearMap.congr_fun h0 (S.symm w))
      have h2 : ∀ v, (γ.1 : Module.End k (IndSp σ)) (((γ⁻¹).1 : Module.End k (IndSp σ)) v) = v :=
        fun v => LinearMap.congr_fun (Units.mul_inv γ.1) v
      simp only [LinearMap.comp_apply, h2, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
      refine h1.trans ?_; simp
    · intro x
      obtain ⟨h', e1, e2⟩ := h x
      refine LinearMap.ext fun w => ?_
      change ((γ⁻¹).1 : Module.End k (IndSp σ)) (IndV.mk H.subtype σ 1 (S (σ x w))) =
        ((α (el σ x)).1 : Module.End k (IndSp σ)) (((γ⁻¹).1 : Module.End k (IndSp σ)) (IndV.mk H.subtype σ 1 (S w)))
      rw [e2, mk_one_sig]
      have e3 : γ⁻¹ * el σ h' = α (el σ x) * γ⁻¹ := by rw [← e1]; group
      exact LinearMap.congr_fun (congrArg (fun t : Gam σ => (t.1 : Module.End k (IndSp σ))) e3) _
  · constructor
    · rintro h _ ⟨T, rfl⟩
      obtain ⟨c, γ, e⟩ := h T
      refine ⟨γ, ?_⟩
      ext1 δ
      apply Subtype.ext
      rw [nm]
      change _ = γ.1 * δ.1 * γ.1⁻¹
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      have e' : ((γ.1 * δ.1 * γ.1⁻¹ * γ.1 : (Module.End k (IndSp σ))ˣ) : Module.End k (IndSp σ)) = γ.1 * δ.1 := by
        rw [inv_mul_cancel_right, Units.val_mul]
      rw [Units.val_mul, Units.val_mul, e, smul_mul_assoc, mul_smul_comm, ← e', Units.val_mul]
    · intro h T
      obtain ⟨γ, e⟩ := h _ ⟨T, rfl⟩
      let T' : Subgroup.normalizer (Gam σ : Set (Module.End k (IndSp σ))ˣ) := ⟨γ.1, Subgroup.le_normalizer γ.2⟩
      have hT' : (Gam σ).normalizerMonoidHom T' = MulAut.conj γ := by ext1 δ; rfl
      obtain ⟨c, hc⟩ := (kerTriv σ hI (T'⁻¹ * T)).1 (by rw [map_mul, map_inv, hT', e, inv_mul_cancel])
      refine ⟨c, γ, ?_⟩
      have : T.1 = γ.1 * (T'⁻¹ * T).1 := by
        change T.1 = γ.1 * (γ.1⁻¹ * T.1); group
      rw [this, Units.val_mul, hc, mul_smul_comm, mul_one]
