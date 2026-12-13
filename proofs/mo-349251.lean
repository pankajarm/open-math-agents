import OMAStatements.S_mo_349251
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_349251

section X198b

variable {k L : Type} [CommRing k] [LieRing L] [LieAlgebra k L]

theorem x198b_br_single (a b : ℤ) (x y : L) :
    loopBracket (Finsupp.single a x) (Finsupp.single b y) = Finsupp.single (a + b) ⁅x, y⁆ := by
  unfold loopBracket
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem x198b_br_zero_left (v : ℤ →₀ L) : loopBracket 0 v = 0 := by
  unfold loopBracket; simp

theorem x198b_br_zero_right (u : ℤ →₀ L) : loopBracket u 0 = 0 := by
  unfold loopBracket; simp

theorem x198b_br_add_left (u₁ u₂ v : ℤ →₀ L) :
    loopBracket (u₁ + u₂) v = loopBracket u₁ v + loopBracket u₂ v := by
  unfold loopBracket
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m x₁ x₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro n _
    rw [add_lie, Finsupp.single_add]

theorem x198b_br_add_right (u v₁ v₂ : ℤ →₀ L) :
    loopBracket u (v₁ + v₂) = loopBracket u v₁ + loopBracket u v₂ := by
  unfold loopBracket
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro m _
  rw [Finsupp.sum_add_index']
  · intro n; simp
  · intro n y₁ y₂
    rw [lie_add, Finsupp.single_add]

variable (κ : L →ₗ[k] L →ₗ[k] k)

theorem x198b_co_single (a b : ℤ) (x y : L) :
    loopCocycle κ (Finsupp.single a x) (Finsupp.single b y) =
      if a + b = 0 then (a : k) * κ x y else 0 := by
  unfold loopCocycle
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem x198b_co_zero_left (v : ℤ →₀ L) : loopCocycle κ 0 v = 0 := by
  unfold loopCocycle; simp

theorem x198b_co_zero_right (u : ℤ →₀ L) : loopCocycle κ u 0 = 0 := by
  unfold loopCocycle; simp

theorem x198b_co_add_left (u₁ u₂ v : ℤ →₀ L) :
    loopCocycle κ (u₁ + u₂) v = loopCocycle κ u₁ v + loopCocycle κ u₂ v := by
  unfold loopCocycle
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m x₁ x₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro n _
    split_ifs <;> simp [mul_add]

theorem x198b_co_add_right (u v₁ v₂ : ℤ →₀ L) :
    loopCocycle κ u (v₁ + v₂) = loopCocycle κ u v₁ + loopCocycle κ u v₂ := by
  unfold loopCocycle
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro m _
  rw [Finsupp.sum_add_index']
  · intro n; simp
  · intro n y₁ y₂
    split_ifs <;> simp [mul_add]

theorem x198b_co_antisymm (hs : ∀ x y : L, κ x y = κ y x) (u v : ℤ →₀ L) :
    loopCocycle κ v u = -loopCocycle κ u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp [x198b_co_zero_left, x198b_co_zero_right]
  | add u₁ u₂ h₁ h₂ => rw [x198b_co_add_left, x198b_co_add_right, h₁, h₂, neg_add]
  | single a x =>
    induction v using Finsupp.induction_linear with
    | zero => simp [x198b_co_zero_left, x198b_co_zero_right]
    | add v₁ v₂ h₁ h₂ => rw [x198b_co_add_left, x198b_co_add_right, h₁, h₂, neg_add]
    | single b y =>
      rw [x198b_co_single, x198b_co_single]
      by_cases h : a + b = 0
      · have h' : b + a = 0 := by omega
        have hb : (b : k) = -(a : k) := by
          have : b = -a := by omega
          rw [this]; push_cast; ring
        rw [if_pos h, if_pos h', hb, hs y x]; ring
      · have h' : ¬ b + a = 0 := by omega
        rw [if_neg h, if_neg h', neg_zero]

theorem x198b_alt (hs : ∀ x y : L, κ x y = κ y x) (u : ℤ →₀ L) : loopCocycle κ u u = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp [x198b_co_zero_left]
  | add u₁ u₂ h₁ h₂ =>
    rw [x198b_co_add_left, x198b_co_add_right, x198b_co_add_right, h₁, h₂,
      x198b_co_antisymm κ hs u₁ u₂]
    ring
  | single a x =>
    rw [x198b_co_single]
    split_ifs with h
    · have : a = 0 := by omega
      subst this; simp
    · rfl

theorem x198b_cyc_single (hs : ∀ x y : L, κ x y = κ y x)
    (hi : ∀ x y z : L, κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0) (a b c : ℤ) (x y z : L) :
    loopCocycle κ (loopBracket (Finsupp.single a x) (Finsupp.single b y)) (Finsupp.single c z) +
    loopCocycle κ (loopBracket (Finsupp.single b y) (Finsupp.single c z)) (Finsupp.single a x) +
    loopCocycle κ (loopBracket (Finsupp.single c z) (Finsupp.single a x)) (Finsupp.single b y)
      = 0 := by
  rw [x198b_br_single, x198b_br_single, x198b_br_single, x198b_co_single, x198b_co_single,
    x198b_co_single]
  by_cases h : a + b + c = 0
  · have h2 : b + c + a = 0 := by omega
    have h3 : c + a + b = 0 := by omega
    rw [if_pos h, if_pos h2, if_pos h3]
    have hK1 : κ ⁅x, y⁆ z = κ ⁅z, x⁆ y := by
      have := hi y z x
      rw [hs ⁅z, x⁆ y]
      have e : ⁅x, z⁆ = -⁅z, x⁆ := (lie_skew x z).symm
      rw [e, map_neg] at this
      linear_combination this
    have hK2 : κ ⁅y, z⁆ x = κ ⁅x, y⁆ z := by
      have := hi z x y
      rw [hs ⁅x, y⁆ z]
      have e : ⁅y, x⁆ = -⁅x, y⁆ := (lie_skew y x).symm
      rw [e, map_neg] at this
      linear_combination this
    have hc : (c : k) = -(a : k) - (b : k) := by
      have : c = -a - b := by omega
      rw [this]; push_cast; ring
    rw [hK2, hK1]
    push_cast
    rw [hc]; ring
  · have h2 : ¬ b + c + a = 0 := by omega
    have h3 : ¬ c + a + b = 0 := by omega
    rw [if_neg h, if_neg h2, if_neg h3]; simp

theorem x198b_cyc (hs : ∀ x y : L, κ x y = κ y x)
    (hi : ∀ x y z : L, κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0) (u v w : ℤ →₀ L) :
    loopCocycle κ (loopBracket u v) w + loopCocycle κ (loopBracket v w) u +
      loopCocycle κ (loopBracket w u) v = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp [x198b_co_zero_left, x198b_co_zero_right, x198b_br_zero_left,
      x198b_br_zero_right]
  | add u₁ u₂ h₁ h₂ =>
    simp only [x198b_br_add_left, x198b_br_add_right, x198b_co_add_left, x198b_co_add_right]
    linear_combination h₁ + h₂
  | single a x =>
    induction v using Finsupp.induction_linear with
    | zero => simp [x198b_co_zero_left, x198b_co_zero_right, x198b_br_zero_left,
        x198b_br_zero_right]
    | add v₁ v₂ h₁ h₂ =>
      simp only [x198b_br_add_left, x198b_br_add_right, x198b_co_add_left, x198b_co_add_right]
      linear_combination h₁ + h₂
    | single b y =>
      induction w using Finsupp.induction_linear with
      | zero => simp [x198b_co_zero_left, x198b_co_zero_right, x198b_br_zero_left,
          x198b_br_zero_right]
      | add w₁ w₂ h₁ h₂ =>
        simp only [x198b_br_add_left, x198b_br_add_right, x198b_co_add_left,
          x198b_co_add_right]
        linear_combination h₁ + h₂
      | single c z => exact x198b_cyc_single κ hs hi a b c x y z

end X198b

theorem OMA.solution : type_of% @OMA.S_mo_349251.main := by
  intro k L _ _ _ κ hs hi
  exact ⟨x198b_alt κ hs, x198b_cyc κ hs hi⟩
