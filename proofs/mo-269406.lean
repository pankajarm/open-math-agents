import OMAStatements.S_mo_269406
import Mathlib
-- Credit: @pankajarm

namespace OMA.X269406

open Filter Topology

variable {A : Type*} [AddCommGroup A] (l : A → ℝ)

theorem subadd (hl0 : ∀ x : A, 0 ≤ l x) (hsub : ∀ x y : A, l (x + y) ≤ l x + l y) (h : A) :
    Subadditive (fun n : ℕ => l (n • h)) := by
  intro m n
  simp only [add_nsmul]
  exact hsub _ _

theorem bdd (hl0 : ∀ x : A, 0 ≤ l x) (h : A) :
    BddBelow (Set.range fun n : ℕ => (fun n : ℕ => l (n • h)) n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (hl0 _) (Nat.cast_nonneg _)

theorem tend (hl0 : ∀ x : A, 0 ≤ l x) (hsub : ∀ x y : A, l (x + y) ≤ l x + l y) (h : A) :
    Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) atTop
      (𝓝 ((subadd l hl0 hsub h).lim)) :=
  (subadd l hl0 hsub h).tendsto_lim (bdd l hl0 h)

theorem solve (hl0 : ∀ x : A, 0 ≤ l x) (hsub : ∀ x y : A, l (x + y) ≤ l x + l y) :
    ∃ s : A → ℝ,
        (∀ h : A, Filter.Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) Filter.atTop (nhds (s h))) ∧
        (∀ h : A, 0 ≤ s h ∧ s h ≤ l h) ∧
        (∀ h₁ h₂ : A, s (h₁ + h₂) ≤ s h₁ + s h₂) ∧
        (∀ (k : ℕ) (h : A), s (k • h) = (k : ℝ) * s h) := by
  set s : A → ℝ := fun h => (subadd l hl0 hsub h).lim with hs
  have T : ∀ h, Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) atTop (𝓝 (s h)) :=
    fun h => tend l hl0 hsub h
  refine ⟨s, T, ?_, ?_, ?_⟩
  · intro h
    constructor
    · exact ge_of_tendsto' (T h) fun n => div_nonneg (hl0 _) (Nat.cast_nonneg _)
    · have := (subadd l hl0 hsub h).lim_le_div (bdd l hl0 h) (n := 1) one_ne_zero
      simpa using this
  · intro h₁ h₂
    refine le_of_tendsto_of_tendsto' (T (h₁ + h₂)) ((T h₁).add (T h₂)) fun n => ?_
    rw [nsmul_add, ← add_div]
    exact div_le_div_of_nonneg_right (hsub _ _) (Nat.cast_nonneg _)
  · intro k h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_smul, Nat.cast_zero, zero_mul]
      have h0 : Tendsto (fun n : ℕ => l ((n : ℕ) • (0 : A)) / (n : ℝ)) atTop (𝓝 0) := by
        simp only [smul_zero]
        exact tendsto_const_div_atTop_nhds_zero_nat (l 0)
      exact tendsto_nhds_unique (T 0) h0
    · have hc : Tendsto (fun n : ℕ => k * n) atTop atTop :=
        tendsto_id.const_mul_atTop' hk
      have h1 := ((T h).comp hc).const_mul (k : ℝ)
      have h2 : (fun n : ℕ => l (n • (k • h)) / (n : ℝ)) =
          (fun n : ℕ => (k : ℝ) * ((fun n : ℕ => l (n • h) / (n : ℝ)) ∘ (fun n => k * n)) n) := by
        funext n
        simp only [Function.comp, smul_smul, Nat.cast_mul]
        rw [mul_comm n k]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          field_simp
      have T' := T (k • h)
      rw [h2] at T'
      exact tendsto_nhds_unique T' h1

end OMA.X269406

theorem OMA.solution : type_of% @OMA.S_mo_269406.main := by
  intro A _ l h1 h2
  exact OMA.X269406.solve l h1 h2
