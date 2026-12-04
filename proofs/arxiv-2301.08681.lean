import OMAStatements.S_arxiv_2301_08681
import Mathlib

open CategoryTheory in
theorem OMA.W236.aux.{u, v} : ∀ {Λ : Type u} [Ring Λ] (S : ShortComplex (ModuleCat.{v} Λ)),
    S.ShortExact → OMA.S_arxiv_2301_08681.IsBrick S.X₁ → OMA.S_arxiv_2301_08681.IsBrick S.X₃ →
    (∀ f : S.X₁ ⟶ S.X₃, f = 0) →
    (∀ f : S.X₃ ⟶ S.X₁, f = 0) →
    (¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) →
    OMA.S_arxiv_2301_08681.IsBrick S.X₂ := by
  intro Λ _ S hS h1 h3 h13 h31 hns
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨?_, ?_⟩
  · intro hz
    apply h1.1
    rw [Limits.IsZero.iff_id_eq_zero]
    rw [← cancel_mono S.f]
    exact hz.eq_of_tgt _ _
  intro φ
  have ha0 : (S.f ≫ φ) ≫ S.g = 0 := h13 _
  let a := hS.exact.lift (S.f ≫ φ) ha0
  have ha : a ≫ S.f = S.f ≫ φ := hS.exact.lift_f _ _
  have hb0 : S.f ≫ (φ ≫ S.g) = 0 := by rw [← Category.assoc]; exact h13 _
  let b := hS.exact.desc (φ ≫ S.g) hb0
  have hb : S.g ≫ b = φ ≫ S.g := hS.exact.g_desc _ _
  rcases h1.2 a with ha' | ha' <;> rcases h3.2 b with hb' | hb'
  · -- both zero
    left
    have e1 : S.f ≫ φ = 0 := by rw [← ha, ha', Limits.zero_comp]
    let h := hS.exact.desc φ e1
    have hh : S.g ≫ h = φ := hS.exact.g_desc _ _
    have e2 : h ≫ S.g = 0 := by
      rw [← cancel_epi S.g, ← Category.assoc, hh, ← hb, hb', Limits.comp_zero]
    let c := hS.exact.lift h e2
    have hc : c ≫ S.f = h := hS.exact.lift_f _ _
    rw [← hh, ← hc, h31 c, Limits.zero_comp, Limits.comp_zero]
  · -- a = 0, b iso
    exfalso
    have e1 : S.f ≫ φ = 0 := by rw [← ha, ha', Limits.zero_comp]
    let h := hS.exact.desc φ e1
    have hh : S.g ≫ h = φ := hS.exact.g_desc _ _
    have e2 : h ≫ S.g = b := by
      rw [← cancel_epi S.g, ← Category.assoc, hh, hb]
    exact hns ⟨inv b ≫ h, by rw [Category.assoc, e2, IsIso.inv_hom_id]⟩
  · -- a iso, b = 0
    exfalso
    have e1 : φ ≫ S.g = 0 := by rw [← hb, hb', Limits.comp_zero]
    let k := hS.exact.lift φ e1
    have hk : k ≫ S.f = φ := hS.exact.lift_f _ _
    have e2 : S.f ≫ k = a := by
      rw [← cancel_mono S.f, Category.assoc, hk, ha]
    let sp := ShortComplex.Splitting.ofExactOfRetraction S hS.exact (k ≫ inv a)
      (by rw [← Category.assoc, e2, IsIso.hom_inv_id]) inferInstance
    exact hns ⟨sp.s, sp.s_g⟩
  · right
    let ψ : S ⟶ S := { τ₁ := a, τ₂ := φ, τ₃ := b, comm₁₂ := ha, comm₂₃ := hb.symm }
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' ψ hS hS ha' hb'

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := OMA.W236.aux
