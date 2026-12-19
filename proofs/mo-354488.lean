import OMAStatements.S_mo_354488
import Mathlib
-- Credit: @pankajarm

open CongruenceSubgroup

namespace OMA.X290w2B

open OMA.S_mo_354488

theorem solve : ∀ (K : Type) [Field K] [CharZero K]
    (V U W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (D : Submodule K V) (E : Submodule K W)
    (pull : W →ₗ[K] V × U) (push : V × U →ₗ[K] W)
    (a : Representation K G V) (b : Representation K G W)
    (t : Representation K G (V ⧸ D)) (s : Representation K G (W ⧸ E))
    (attached : ∀ N : ℕ, CuspForm Γ(N) 3 → Representation K G (Fin 2 → K) → Prop),
    Module.finrank K V = 6 → Module.finrank K W = 22 → Module.finrank K D = 4 →
    (∀ w, push (pull w) = (2 : K) • w) →
    (∀ p, pull (push p) = (2 : K) • p) →
    (∀ w, w ∈ E → (pull w).1 ∈ D) →
    (∀ p : V × U, p.1 ∈ D → push p ∈ E) →
    (∀ g w, (pull (b g w)).1 = a g (pull w).1) →
    (∀ g v, t g (D.mkQ v) = D.mkQ (a g v)) →
    (∀ g w, s g (E.mkQ w) = E.mkQ (b g w)) →
    (Module.finrank K E = 20 → weightThree attached s) →
    Module.finrank K E = 20 ∧ Module.finrank K (V ⧸ D) = 2 ∧
    (∃ i : (W ⧸ E) ≃ₗ[K] (V ⧸ D),
      (∀ w, i (E.mkQ w) = D.mkQ (pull w).1) ∧ ∀ g x, i (s g x) = t g (i x)) ∧
    weightThree attached t := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hV hW hD hpp hpp' hE1 hE2
    hab hta hsb hwt
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  -- the map φ : W → V/D
  let φ : W →ₗ[K] V ⧸ D := D.mkQ ∘ₗ (LinearMap.fst K V U) ∘ₗ pull
  have hφ : ∀ w, φ w = D.mkQ (pull w).1 := fun w => rfl
  have hker : LinearMap.ker φ = E := by
    ext w
    simp only [LinearMap.mem_ker, hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      have := hE2 (pull w) h
      rw [hpp] at this
      have h' := E.smul_mem (2 : K)⁻¹ this
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h'
    · exact hE1 w
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨v, rfl⟩ := D.mkQ_surjective q
    refine ⟨(2 : K)⁻¹ • push (v, 0), ?_⟩
    rw [hφ, map_smul, hpp']
    simp [smul_smul, inv_mul_cancel₀ h2]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  -- quotient iso
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((LinearMap.quotKerEquivRange φ).trans (LinearEquiv.ofTop _ hrange))
  have hi : ∀ w, i (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hVD : Module.finrank K (V ⧸ D) = 2 := by
    have := Submodule.finrank_quotient_add_finrank D
    omega
  have hE : Module.finrank K E = 20 := by
    have h1 := Submodule.finrank_quotient_add_finrank E
    have h3 := i.finrank_eq
    omega
  refine ⟨hE, hVD, ⟨i, hi, ?_⟩, ?_⟩
  · intro g x
    obtain ⟨w, rfl⟩ := E.mkQ_surjective x
    rw [hsb, hi, hi, hab, hta]
  · obtain ⟨N, f, ρ, hN, hf, hat, e, he⟩ := hwt hE
    refine ⟨N, f, ρ, hN, hf, hat, e.trans i, fun g x => ?_⟩
    simp only [LinearEquiv.trans_apply, he]
    obtain ⟨w, hw⟩ := E.mkQ_surjective (e x)
    rw [← hw, hsb, hi, hi, hab, hta]

end OMA.X290w2B

theorem OMA.solution : type_of% @OMA.S_mo_354488.main := OMA.X290w2B.solve
