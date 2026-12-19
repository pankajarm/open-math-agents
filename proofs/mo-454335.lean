import OMAStatements.S_mo_454335
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_454335

theorem ext_ok {R : Type} [Ring R] {I : Type} [AddCommGroup I] [Module R I]
    [Module.Injective R I] {Y : Type} [AddCommGroup Y] [Module R Y] (S : Submodule R Y)
    (g : S →ₗ[R] I) : ∃ ψ : Y →ₗ[R] I, ∀ s : S, ψ s = g s := by
  obtain ⟨ψ, hψ⟩ := Module.Injective.out S.subtype Subtype.val_injective g
  exact ⟨ψ, hψ⟩

theorem solution_aux : ∀ (R : Type) [Ring R] (I : Type) [AddCommGroup I] [Module R I]
    [Module.Injective R I] (X : Submodule R I),
    (∀ N : Submodule R I, N ≠ ⊥ → N ⊓ X ≠ ⊥) →
    ((∀ (A : Submodule R X) (h : A →ₗ[R] X), ∃ f : X →ₗ[R] X, ∀ a : A, f a = h a) ↔
      ∀ φ : I →ₗ[R] I, X.map φ ≤ X) := by
  intro R _ I _ _ _ X hess
  constructor
  · intro hq φ
    let A : Submodule R X := (X.comap φ).comap X.subtype
    let h : A →ₗ[R] X :=
      (φ ∘ₗ X.subtype ∘ₗ A.subtype).codRestrict X (fun a => a.prop)
    obtain ⟨f, hf⟩ := hq A h
    obtain ⟨ψ, hψ⟩ := ext_ok (I := I) X (X.subtype ∘ₗ f)
    let θ := φ - ψ
    have hN : X.map θ = ⊥ := by
      by_contra hne
      apply hess _ hne
      rw [eq_bot_iff]
      rintro y ⟨⟨x, hxX, rfl⟩, hyX⟩
      have hψx : ψ x = (f ⟨x, hxX⟩ : I) := hψ ⟨x, hxX⟩
      have hφx : φ x ∈ X := by
        have : φ x = θ x + ψ x := by simp [θ]
        rw [this, hψx]
        exact X.add_mem hyX (f ⟨x, hxX⟩).prop
      have hxA : (⟨x, hxX⟩ : X) ∈ A := hφx
      have := hf ⟨⟨x, hxX⟩, hxA⟩
      have h2 : (f ⟨x, hxX⟩ : I) = φ x := by
        rw [this]; rfl
      show θ x ∈ (⊥ : Submodule R I)
      simp [θ, hψx, h2]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : θ x ∈ X.map θ := Submodule.mem_map_of_mem hx
    rw [hN, Submodule.mem_bot] at h1
    have : φ x = ψ x := sub_eq_zero.mp h1
    rw [this, hψ ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).prop
  · intro hinv A h
    obtain ⟨φ, hφ⟩ := Module.Injective.out (X.subtype ∘ₗ A.subtype)
      (Subtype.val_injective.comp Subtype.val_injective) (X.subtype ∘ₗ h)
    refine ⟨(φ ∘ₗ X.subtype).codRestrict X
      (fun x => hinv φ (Submodule.mem_map_of_mem x.prop)), ?_⟩
    intro a
    apply Subtype.ext
    exact hφ a

end OMA.S_mo_454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main :=
  OMA.S_mo_454335.solution_aux
