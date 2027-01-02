import OMAStatements.S_mo_211449_c2
import Mathlib

open OMA.S_mo_211449_c2

theorem OMA.W5_mo_211449.all : ∀ (F C₁ C₀ K₁ K₀ : Type) [Field F]
    [AddCommGroup C₁] [Module F C₁] [AddCommGroup C₀] [Module F C₀]
    [AddCommGroup K₁] [Module F K₁] [AddCommGroup K₀] [Module F K₀]
    [FiniteDimensional F C₁] [FiniteDimensional F C₀]
    [FiniteDimensional F K₁] [FiniteDimensional F K₀]
    (d : C₁ →ₗ[F] C₀) (e : K₁ →ₗ[F] K₀),
    Module.finrank F (chainMaps d e) +
        Module.finrank F (LinearMap.range d) * Module.finrank F (K₀ ⧸ LinearMap.range e) =
      Module.finrank F C₁ * Module.finrank F (LinearMap.ker e) +
        Module.finrank F C₀ * Module.finrank F K₀ := by
  intro F C₁ C₀ K₁ K₀ _ _ _ _ _ _ _ _ _ _ _ _ _ d e
  let W := chainMaps d e
  let π : W →ₗ[F] (C₀ →ₗ[F] K₀) := (LinearMap.snd F _ _).comp W.subtype
  let ρ : (C₀ →ₗ[F] K₀) →ₗ[F] (LinearMap.range d →ₗ[F] K₀ ⧸ LinearMap.range e) :=
    { toFun := fun h => (LinearMap.range e).mkQ ∘ₗ h ∘ₗ (LinearMap.range d).subtype
      map_add' := fun a b => by ext; simp
      map_smul' := fun a b => by ext; simp }
  -- surjectivity of ρ
  have hρ : LinearMap.range ρ = ⊤ := by
    obtain ⟨σQ, hσQ⟩ := LinearMap.exists_rightInverse_of_surjective (LinearMap.range e).mkQ
      (Submodule.range_mkQ _)
    obtain ⟨τ, hτ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range d).subtype
      (Submodule.ker_subtype _)
    rw [eq_top_iff]
    rintro ψ -
    refine ⟨σQ ∘ₗ ψ ∘ₗ τ, ?_⟩
    ext x
    have h1 := LinearMap.congr_fun hτ x
    have h2 := LinearMap.congr_fun hσQ (ψ x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    show (LinearMap.range e).mkQ (σQ (ψ (τ ((LinearMap.range d).subtype x)))) = ψ x
    rw [h1, h2]
  -- range π = ker ρ
  have hπ : LinearMap.range π = LinearMap.ker ρ := by
    ext h
    constructor
    · rintro ⟨p, rfl⟩
      rw [LinearMap.mem_ker]
      ext ⟨x, y, rfl⟩
      have hp : e ∘ₗ p.val.1 = p.val.2 ∘ₗ d := p.prop
      have := LinearMap.congr_fun hp y
      simp only [LinearMap.comp_apply] at this
      simp [ρ, π, ← this]
    · intro hh
      rw [LinearMap.mem_ker] at hh
      have hmem : ∀ y, h (d y) ∈ LinearMap.range e := by
        intro y
        have := LinearMap.congr_fun hh ⟨d y, y, rfl⟩
        simpa [ρ, Submodule.Quotient.mk_eq_zero] using this
      obtain ⟨σe, hσe⟩ := LinearMap.exists_rightInverse_of_surjective e.rangeRestrict
        (LinearMap.range_rangeRestrict e)
      let k : C₁ →ₗ[F] LinearMap.range e := LinearMap.codRestrict _ (h ∘ₗ d) hmem
      refine ⟨⟨(σe ∘ₗ k, h), ?_⟩, rfl⟩
      show e ∘ₗ (σe ∘ₗ k) = h ∘ₗ d
      ext y
      have := LinearMap.congr_fun hσe (k y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      have h3 : e (σe (k y)) = ((e.rangeRestrict (σe (k y)) : LinearMap.range e) : K₀) := rfl
      simp only [LinearMap.comp_apply]
      rw [h3, this]
      rfl
  -- ker π ≃ (C₁ →ₗ ker e)
  let κ : LinearMap.ker π →ₗ[F] (C₁ →ₗ[F] LinearMap.ker e) :=
    { toFun := fun p => LinearMap.codRestrict _ p.val.val.1 (by
        intro y
        have hp : e ∘ₗ p.val.val.1 = p.val.val.2 ∘ₗ d := p.val.prop
        have h0 : p.val.val.2 = 0 := p.prop
        have := LinearMap.congr_fun hp y
        simp only [LinearMap.comp_apply, h0, LinearMap.zero_apply] at this
        exact this)
      map_add' := fun a b => by ext; rfl
      map_smul' := fun a b => by ext; rfl }
  have hκ : Function.Bijective κ := by
    constructor
    · intro a b hab
      have h1 : a.val.val.1 = b.val.val.1 := by
        ext y
        have := LinearMap.congr_fun hab y
        exact congrArg Subtype.val this
      have h2 : a.val.val.2 = b.val.val.2 := by
        have ha : a.val.val.2 = 0 := a.prop
        have hb : b.val.val.2 = 0 := b.prop
        rw [ha, hb]
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    · intro g
      have hW : ((LinearMap.ker e).subtype ∘ₗ g, (0 : C₀ →ₗ[F] K₀)) ∈ W := by
        show e ∘ₗ ((LinearMap.ker e).subtype ∘ₗ g) = 0 ∘ₗ d
        ext y
        simp
      refine ⟨⟨⟨_, hW⟩, rfl⟩, ?_⟩
      ext y
      rfl
  have e1 := LinearMap.finrank_range_add_finrank_ker π
  have e2 := LinearMap.finrank_range_add_finrank_ker ρ
  have e3 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective κ hκ)
  rw [hρ, finrank_top, Module.finrank_linearMap, Module.finrank_linearMap] at e2
  rw [hπ] at e1
  rw [Module.finrank_linearMap] at e3
  change Module.finrank F W + _ = _
  rw [← e1, e3]
  nlinarith [e2]


theorem OMA.solution : type_of% @OMA.S_mo_211449_c2.main := OMA.W5_mo_211449.all
