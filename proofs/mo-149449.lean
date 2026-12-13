import OMAStatements.S_mo_149449
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_149449.main := by
  intro V _ mem Code memVar eqVar impCode andCode iffCode allCode exCode Sat
    hmem heq himp hand hiff hall hex sepCode repCode
  have P1 : ∀ (φ : Code) (ρ : ℕ → V),
      (∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
      (Sat (sepCode φ) ρ ↔
        ∀ a : V, ∃ b : V, ∀ x : V,
          mem x b ↔ (mem x a ∧ Sat φ (Function.update (Function.update ρ 0 a) 2 x))) := by
    intro φ ρ h1
    simp only [sepCode, hall, hex, hiff, hand, hmem]
    refine forall_congr' fun a => exists_congr fun b => forall_congr' fun x => ?_
    have e : Function.update (Function.update (Function.update ρ 0 a) 1 b) 2 x =
        Function.update (Function.update (Function.update ρ 0 a) 2 x) 1 b :=
      Function.update_comm (by decide) _ _ _
    rw [e, h1]
    simp
  have P2 : ∀ (φ : Code) (ρ : ℕ → V),
      (∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
      (∀ σ x, Sat φ (Function.update σ 4 x) ↔ Sat φ σ) →
      (Sat (repCode φ) ρ ↔
        ∀ a : V,
          (∀ x : V, mem x a → ∀ y₁ y₂ : V,
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₁) →
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₂) →
            y₁ = y₂) →
          ∃ b : V, ∀ y : V,
            mem y b ↔ ∃ x : V, mem x a ∧
              Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y)) := by
    intro φ ρ h1 h4
    simp only [repCode, hall, hex, hiff, hand, hmem, himp, heq]
    refine forall_congr' fun a => ?_
    apply imp_congr
    · refine forall_congr' fun x => ?_
      have hx : ∀ w y, Sat φ (Function.update (Function.update (Function.update
          (Function.update ρ 0 a) 2 x) 4 w) 3 y) ↔
          Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y) := by
        intro w y
        rw [Function.update_comm (show (4:ℕ) ≠ 3 by decide), h4]
      simp only [hx, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      apply imp_congr_right
      intro _
      constructor
      · rintro ⟨w, hw⟩ y₁ y₂ h₁ h₂
        rw [hw y₁ h₁, hw y₂ h₂]
      · intro h
        by_cases hne : ∃ y, Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y)
        · obtain ⟨y, hy⟩ := hne
          exact ⟨y, fun y' hy' => h y' y hy' hy⟩
        · push Not at hne
          obtain ⟨w⟩ := ‹Nonempty V›
          exact ⟨w, fun y hy => absurd hy (hne y)⟩
    · refine exists_congr fun b => forall_congr' fun y => ?_
      have hx : ∀ x, Sat φ (Function.update (Function.update (Function.update
          (Function.update ρ 0 a) 1 b) 3 y) 2 x) ↔
          Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y) := by
        intro x
        rw [Function.update_comm (show (3:ℕ) ≠ 2 by decide),
          Function.update_comm (show (1:ℕ) ≠ 2 by decide),
          Function.update_comm (show (1:ℕ) ≠ 3 by decide), h1]
      simp only [hx]
      simp
  refine ⟨P1, P2, ?_⟩
  intro hsep hrep φ ρ
  exact ⟨fun h1 => (P1 φ ρ h1).2 (hsep φ ρ), fun h1 h4 => (P2 φ ρ h1 h4).2 (hrep φ ρ)⟩
