import OMAStatements.S_mo_48219
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_48219

theorem cf_zero_left {k Γ : Type} [CommRing k] [AddCommGroup Γ]
    (ε : Γ → Γ → k) (hε : IsCommutationFactor ε) (a : Γ) : ε 0 a = 1 := by
  obtain ⟨h1, _, h3⟩ := hε
  have e1 := h1 0 0 a
  rw [add_zero] at e1
  have e3 := h3 0 a
  linear_combination (1 - ε 0 a) * e3 - ε a 0 * e1

theorem cf_zero_right {k Γ : Type} [CommRing k] [AddCommGroup Γ]
    (ε : Γ → Γ → k) (hε : IsCommutationFactor ε) (a : Γ) : ε a 0 = 1 := by
  have := cf_zero_left ε hε a
  obtain ⟨_, _, h3⟩ := hε
  have e3 := h3 a 0
  rw [this, mul_one] at e3
  exact e3

theorem part_one {k Γ : Type} [CommRing k] [AddCommGroup Γ]
    (ε : Γ → Γ → k) (hε : IsCommutationFactor ε) :
    ((∀ a : Γ, ε 0 a = 1 ∧ ε a 0 = 1) ∧
     (∀ a : Γ, ε a a * ε a a = 1) ∧
     (∀ a b : Γ, ε (a + b) (a + b) = ε a a * ε b b)) := by
  refine ⟨fun a => ⟨cf_zero_left ε hε a, cf_zero_right ε hε a⟩, fun a => hε.2.2 a a, ?_⟩
  intro a b
  obtain ⟨h1, h2, h3⟩ := hε
  rw [h1, h2, h2]
  have := h3 b a
  linear_combination (ε a a * ε b b) * this

theorem part_two {k Γ L : Type} [CommRing k] [AddCommGroup Γ] [AddCommGroup L] [Module k L]
    (H : Γ → L → Prop) (ε : Γ → Γ → k) (br : L → L → L)
    (hε : IsCommutationFactor ε) (hL : IsColoredLieAlgebra k H ε br) :
    IsHybridAlgebra k H br := by
  obtain ⟨_, _, _, _, _, hH, hskew, hjac⟩ := hL
  have z0 : ∀ a, ε 0 a = 1 := cf_zero_left ε hε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    have := hH 0 0 x y hx hy
    rwa [add_zero] at this
  · intro x y hx hy
    have := hskew 0 0 x y hx hy
    rwa [z0, one_smul] at this
  · intro x y z hx hy _
    have := hjac 0 0 x y z hx hy
    rwa [z0, one_smul] at this
  · intro a x v hx hv
    have := hH 0 a x v hx hv
    rwa [zero_add] at this
  · intro a x y v hx hy _
    have := hjac 0 0 x y v hx hy
    rw [z0, one_smul] at this
    rw [this]
    abel
  · intro a b x u v hx hu _
    have := hjac 0 a x u v hx hu
    rwa [z0, one_smul] at this

theorem part_three {k Γ L : Type} [CommRing k] [AddCommGroup Γ] [AddCommGroup L] [Module k L]
    (H : Γ → L → Prop) (ε : Γ → Γ → k) (br : L → L → L)
    (hε : IsCommutationFactor ε) (hL : IsColoredLieAlgebra k H ε br) :
    (∀ σ σInv : Γ → Γ → k, IsTwoCocycle σ σInv →
      (∀ a : Γ, twistedFactor ε σ σInv a a = ε a a) ∧
      (∀ a b : Γ, twistedFactor ε σ σInv a b * twistedFactor ε σ σInv b a = 1) ∧
      (∀ a b : Γ, ∀ x y : L, H a x → H b y → H (a + b) (twistedBr σ br a b x y)) ∧
      (∀ a b : Γ, ∀ x y : L, H a x → H b y →
        twistedBr σ br a b x y =
          -(twistedFactor ε σ σInv a b • twistedBr σ br b a y x)) ∧
      (∀ a b c : Γ, ∀ x y z : L, H a x → H b y → H c z →
        twistedBr σ br a (b + c) x (twistedBr σ br b c y z) =
          twistedBr σ br (a + b) c (twistedBr σ br a b x y) z +
          twistedFactor ε σ σInv a b •
            twistedBr σ br b (a + c) y (twistedBr σ br a c x z)) ∧
      ((∀ a : Γ, σ 0 a = 1) →
        ∀ a : Γ, ∀ x v : L, twistedBr σ br 0 a x v = br x v)) := by
  obtain ⟨⟨_, _, hsm⟩, _, _, hl, hr, hH, hskew, hjac⟩ := hL
  intro σ σInv ⟨hinv, hcoc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold twistedFactor
    have := hinv a a
    linear_combination (ε a a) * this
  · intro a b
    unfold twistedFactor
    have e1 := hinv a b
    have e2 := hinv b a
    have e0 := hε.2.2 a b
    linear_combination (σ a b * σInv a b * (σ b a * σInv b a)) * e0 + (σ b a * σInv b a) * e1 + e2
  · intro a b x y hx hy
    exact hsm _ _ _ (hH a b x y hx hy)
  · intro a b x y hx hy
    unfold twistedBr twistedFactor
    rw [hskew a b x y hx hy, smul_neg, smul_smul, smul_smul]
    congr 2
    have := hinv b a
    linear_combination -(ε a b * σ a b) * this
  · intro a b c x y z hx hy _
    unfold twistedBr twistedFactor
    rw [hr, hl, hr, hjac a b x y z hx hy]
    simp only [smul_add, smul_smul]
    congr 2
    · have := hcoc a b c
      linear_combination -this
    · have e1 := hcoc a b c
      have e2 := hcoc b a c
      have e3 := hinv b a
      rw [add_comm b a] at e2
      linear_combination ε a b * (-e1 + σ a b * σInv b a * e2 - σ a b * σ (a + b) c * e3)
  · intro h0 a x v
    unfold twistedBr
    rw [h0, one_smul]

theorem part_four {k Γ : Type} [CommRing k] [AddCommGroup Γ]
    (ε : Γ → Γ → k) (hε : IsCommutationFactor ε) :
    (∀ σ σInv : Γ → Γ → k,
      (∀ a b c : Γ, σ (a + b) c = σ a c * σ b c) →
      (∀ a b c : Γ, σ a (b + c) = σ a b * σ a c) →
      (∀ a b : Γ, σ a b * σInv a b = 1) →
      IsTwoCocycle σ σInv ∧ IsCommutationFactor (twistedFactor ε σ σInv)) := by
  intro σ σInv hl hr hinv
  obtain ⟨h1, h2, h3⟩ := hε
  have invl : ∀ a b c : Γ, σInv (a + b) c = σInv a c * σInv b c := by
    intro a b c
    have e1 := hinv (a + b) c
    have e2 := hinv a c
    have e3 := hinv b c
    rw [hl] at e1
    linear_combination (σInv a c * σInv b c) * e1 - σInv (a + b) c * σ a c * σInv a c * e3
      - σInv (a + b) c * e2
  have invr : ∀ a b c : Γ, σInv a (b + c) = σInv a b * σInv a c := by
    intro a b c
    have e1 := hinv a (b + c)
    have e2 := hinv a b
    have e3 := hinv a c
    rw [hr] at e1
    linear_combination (σInv a b * σInv a c) * e1 - σInv a (b + c) * σ a b * σInv a b * e3
      - σInv a (b + c) * e2
  refine ⟨⟨hinv, ?_⟩, ?_, ?_, ?_⟩
  · intro a b c
    rw [hl, hr]
    ring
  · intro a b c
    unfold twistedFactor
    rw [h1, hl, invr]
    ring
  · intro a b c
    unfold twistedFactor
    rw [h2, hr, invl]
    ring
  · intro a b
    unfold twistedFactor
    have e1 := hinv a b
    have e2 := hinv b a
    have e0 := h3 a b
    linear_combination (σ a b * σInv a b * (σ b a * σInv b a)) * e0 + (σ b a * σInv b a) * e1 + e2

end OMA.S_mo_48219

theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  intro k Γ L _ _ _ _ H ε br hε hL
  exact ⟨OMA.S_mo_48219.part_one ε hε, OMA.S_mo_48219.part_two H ε br hε hL,
    OMA.S_mo_48219.part_three H ε br hε hL, OMA.S_mo_48219.part_four ε hε⟩
