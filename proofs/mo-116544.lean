import OMAStatements.S_mo_116544

/-! `φ x (2^x)` by induction; functionality gives the characterization, and `2^x` is monotone. -/

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ h0 h1 hfun hmul
  have hp : ∀ x, φ x (2 ^ x) := by
    intro x
    induction x with
    | zero => simpa using h0
    | succ n ih =>
      have := hmul n 1 (2 ^ n) 2 ih h1
      simpa [Nat.pow_succ] using this
  have hiff : ∀ x y, φ x y ↔ y = 2 ^ x :=
    fun x y => ⟨fun h => hfun x y (2 ^ x) h (hp x), fun h => h ▸ hp x⟩
  refine ⟨hiff, fun x₁ x₂ y₁ y₂ hle hy₁ hy₂ => ?_⟩
  rw [(hiff _ _).1 hy₁, (hiff _ _).1 hy₂]
  exact Nat.pow_le_pow_right (by decide) hle
