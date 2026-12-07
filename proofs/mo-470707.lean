import OMAStatements.S_mo_470707
import Mathlib

namespace OMA.W242

abbrev pbACG {B B' K : Type*} [FunLike K B' B] (f : K) (E : B → Type*) [∀ x, AddCommGroup (E x)]
    (x : B') : AddCommGroup ((Bundle.Pullback f E) x) :=
  inferInstanceAs (AddCommGroup (E (f x)))

end OMA.W242

open Bundle in
open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_470707.main := by
  intro E H M F _ _ _ _ I _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ γ s hs
  let _ := OMA.W242.pbACG γ V
  let t : ∀ y : OMA.S_mo_470707.Square, Set ((γ *ᵖ V) y) :=
    fun y => {v | ∀ τ : unitInterval, ∀ h : (τ, (0 : unitInterval)) = y, h ▸ s τ = v}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y x hx z hz a b ha hb hab τ h
    subst h
    have h1 := hx τ rfl
    have h2 := hz τ rfl
    simp only at h1 h2 ⊢
    rw [← h1, ← h2, ← add_smul, hab, one_smul]
  have hloc : ∀ y₀ : OMA.S_mo_470707.Square, ∃ U ∈ nhds y₀, ∃ sl : (y : OMA.S_mo_470707.Square) → (γ *ᵖ V) y,
      ContMDiffOn OMA.S_mo_470707.squareModel (OMA.S_mo_470707.squareModel.prod 𝓘(ℝ, F)) (⊤ : ℕ∞)
        (fun y => TotalSpace.mk' F (E := γ *ᵖ V) y (sl y)) U ∧ ∀ y ∈ U, sl y ∈ t y := by
    intro y₀
    by_cases hy : y₀.2 = 0
    · let e := trivializationAt F (γ *ᵖ V) y₀
      let v : unitInterval → F := fun τ => (e ⟨(τ, 0), s τ⟩).2
      let U : Set OMA.S_mo_470707.Square := {y | y ∈ e.baseSet ∧ ((y.1, 0) : OMA.S_mo_470707.Square) ∈ e.baseSet}
      have hcont : Continuous (fun y : OMA.S_mo_470707.Square => ((y.1, 0) : OMA.S_mo_470707.Square)) :=
        continuous_fst.prodMk continuous_const
      have hUo : IsOpen U := e.open_baseSet.inter (e.open_baseSet.preimage hcont)
      have hy₀e : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
      have hy₀U : y₀ ∈ U := by
        refine ⟨hy₀e, ?_⟩
        have : ((y₀.1, 0) : OMA.S_mo_470707.Square) = y₀ := by
          ext1
          · rfl
          · exact hy.symm
        rw [this]; exact hy₀e
      let O : Set unitInterval := {τ | ((τ, 0) : OMA.S_mo_470707.Square) ∈ e.baseSet}
      have hv : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, F) ∞ v O := by
        have h0 := (e.contMDiffOn_iff (IM := 𝓡∂ 1) (n := ∞)
          (f := fun τ => TotalSpace.mk' F (E := γ *ᵖ V) (τ, 0) (s τ)) (s := O)
          (fun τ hτ => e.mem_source.mpr hτ)).mp hs.contMDiffOn
        exact h0.2
      refine ⟨U, hUo.mem_nhds hy₀U, fun y => e.symm y (v y.1), ?_, ?_⟩
      · rw [e.contMDiffOn_section_iff hUo (fun y hy => hy.1)]
        have hvc : ContMDiffOn OMA.S_mo_470707.squareModel 𝓘(ℝ, F) ∞ (fun y : OMA.S_mo_470707.Square => v y.1) U :=
          hv.comp contMDiff_fst.contMDiffOn (fun y hy => hy.2)
        refine hvc.congr (fun y hy => ?_)
        rw [e.apply_mk_symm hy.1]
      · rintro y hyU τ rfl
        simp only
        exact (e.symm_apply_apply_mk hyU.1 (s τ)).symm
    · refine ⟨{y | y.2 ≠ 0}, ?_, fun y => 0, ?_, ?_⟩
      · exact (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hy
      · exact (contMDiff_zeroSection ℝ (γ *ᵖ V)).contMDiffOn
      · rintro y hy τ rfl
        exact absurd rfl hy
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) (F_fiber := F) OMA.S_mo_470707.squareModel (γ *ᵖ V) t ht hloc
  · refine ⟨fun y => S y, S.contMDiff, fun τ => ?_⟩
    exact (hS (τ, 0) τ rfl).symm
