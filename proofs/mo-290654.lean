import OMAStatements.S_mo_290654
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

open OMA.S_mo_290654 Polynomial

namespace OMA_mo_290654

private lemma ratPow_eq_pow (x : ℚ) (n : ℕ) : ratPow x n = x ^ n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => simp [ratPow, pow_succ, ih]

private lemma ratSum_append (l₁ l₂ : List ℚ) :
    ratSum (l₁ ++ l₂) = ratSum l₁ + ratSum l₂ := by
  induction l₁ with
  | nil => simp [ratSum]
  | cons a l ih => simp [ratSum, ih, add_assoc]

private lemma ratSum_replicate (k : ℕ) (c : ℚ) :
    ratSum (List.replicate k c) = (k : ℚ) * c := by
  induction k with
  | zero => simp [ratSum]
  | succ k ih =>
    simp [List.replicate_succ, ratSum, ih]
    ring

private lemma ratProd_eq_prod (l : List ℚ) : ratProd l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ratProd, ih]

private def rVal (g : ℕ) : ℚ := (1 / 2 : ℚ) * (2 : ℚ) ^ g

private lemma rVal_injective : Function.Injective rVal := by
  intro g₁ g₂ h
  unfold rVal at h
  have h2 : (2 : ℚ) ^ g₁ = (2 : ℚ) ^ g₂ := by linarith
  have hnat : (2 : ℕ) ^ g₁ = (2 : ℕ) ^ g₂ := by exact_mod_cast h2
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hnat

private lemma frobGenus_half (g : ℕ) : frobGenus [1 / 2] g = rVal g := by
  simp [frobGenus, ratSum, ratPow_eq_pow, rVal]

private lemma frobGenus_weights (k g : ℕ) :
    frobGenus (List.replicate k (1 : ℚ) ++ [1 / 2]) g = (k : ℚ) + rVal g := by
  unfold frobGenus
  rw [List.map_append, ratSum_append, List.map_replicate]
  have h1 : (1 : ℚ) * ratPow (1 : ℚ)⁻¹ g = 1 := by
    rw [ratPow_eq_pow]; simp
  rw [h1, ratSum_replicate, mul_one]
  simp [ratSum, ratPow_eq_pow, rVal]

private noncomputable def polyM (M : List ℕ) : ℚ[X] :=
  (M.map (fun g => X + C (rVal g))).prod

private lemma polyM_ne_zero (M : List ℕ) : polyM M ≠ 0 := by
  induction M with
  | nil => simp [polyM]
  | cons a l ih =>
    simp only [polyM, List.map_cons, List.prod_cons]
    refine mul_ne_zero ?_ ih
    have h : X + C (rVal a) = X - C (-rVal a) := by simp [sub_eq_add_neg]
    rw [h]
    exact X_sub_C_ne_zero (-rVal a)

private lemma polyM_eval (M : List ℕ) (k : ℕ) :
    (polyM M).eval (k : ℚ) = frobSurface (List.replicate k (1 : ℚ) ++ [1 / 2]) M := by
  induction M with
  | nil => simp [polyM, frobSurface, ratProd]
  | cons a l ih =>
    simp only [polyM, frobSurface, List.map_cons, List.prod_cons, ratProd, eval_mul, eval_add,
      eval_X, eval_C]
    rw [← frobGenus_weights k a]
    congr 1

private lemma polyM_rootMultiplicity (M : List ℕ) (g : ℕ) :
    (polyM M).rootMultiplicity (-rVal g) = M.count g := by
  induction M with
  | nil => simp [polyM]
  | cons a l ih =>
    have hcons : polyM (a :: l) = (X - C (-rVal a)) * polyM l := by
      simp [polyM, sub_eq_add_neg]
    rw [hcons, List.count_cons,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero (-rVal a)) (polyM_ne_zero l)),
      rootMultiplicity_X_sub_C, ih]
    by_cases h : a = g
    · subst h; simp [add_comm]
    · have hne : -rVal g ≠ -rVal a := fun heq => h (rVal_injective (neg_inj.mp heq)).symm
      simp [hne, h]

private lemma part1 :
    ∃ θ : ℚ, θ ≠ 0 ∧ ∀ g₁ g₂ : ℕ, frobGenus [θ] g₁ = frobGenus [θ] g₂ → g₁ = g₂ := by
  refine ⟨1 / 2, by norm_num, fun g₁ g₂ h => ?_⟩
  rw [frobGenus_half, frobGenus_half] at h
  exact rVal_injective h

private lemma part2 :
    ∀ θ : ℚ, θ ≠ 0 → frobSurface [θ] [0, 2] = frobSurface [θ] [1, 1] := by
  intro θ hθ
  simp only [frobSurface, frobGenus, List.map_cons, List.map_nil, ratProd, ratSum, ratPow,
    add_zero, mul_one]
  field_simp

private lemma part3 :
    ∀ M₁ M₂ : List ℕ,
      (∀ weights : List ℚ, (∀ θ ∈ weights, θ ≠ 0) →
        frobSurface weights M₁ = frobSurface weights M₂) →
      ∀ g : ℕ, M₁.count g = M₂.count g := by
  intro M₁ M₂ hM g
  have hpoly : polyM M₁ = polyM M₂ := by
    have hsub : polyM M₁ - polyM M₂ = 0 := by
      apply eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_setOf_eq, IsRoot.def, eval_sub, polyM_eval]
      have hne : ∀ θ ∈ List.replicate k (1 : ℚ) ++ [1 / 2], θ ≠ 0 := by
        intro θ hθ
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hθ
        rcases hθ with ⟨_, rfl⟩ | rfl <;> norm_num
      rw [hM _ hne, sub_self]
    exact sub_eq_zero.mp hsub
  rw [← polyM_rootMultiplicity M₁ g, ← polyM_rootMultiplicity M₂ g, hpoly]

end OMA_mo_290654

theorem OMA.solution : type_of% @OMA.S_mo_290654.main :=
  ⟨OMA_mo_290654.part1, OMA_mo_290654.part2, OMA_mo_290654.part3⟩
