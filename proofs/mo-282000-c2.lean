import OMAStatements.S_mo_282000_c2
import Mathlib

open Matrix

private lemma build {K : Type} [Field K] {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (i₀ : Fin n) (j₀ : Fin m)
    (h0 : M i₀ j₀ ≠ 0) (h : ∀ i i' j j', M i j * M i' j' = M i j' * M i' j) :
    M = vecMulVec (fun i => M i j₀) (fun j => M i₀ j / M i₀ j₀) := by
  ext i j
  rw [vecMulVec_apply, eq_comm, mul_div_assoc', div_eq_iff h0]
  have := h i i₀ j₀ j
  linear_combination this

theorem OMA.solution : type_of% @OMA.S_mo_282000_c2.main := by
  intro K _ n m M
  refine ⟨⟨?_, ?_⟩, fun i₀ j₀ h0 h => build M i₀ j₀ h0 h, ?_⟩
  · rintro ⟨u, v, rfl⟩ i i' j j'
    simp only [vecMulVec_apply]
    ring
  · intro h
    by_cases hz : M = 0
    · exact ⟨0, 0, by ext i j; simp [hz]⟩
    · obtain ⟨i₀, j₀, h0⟩ : ∃ i j, M i j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hz (by ext i j; exact hc i j)
      exact ⟨_, _, build M i₀ j₀ h0 h⟩
  · intro hz u v u' v' h1 h2
    obtain ⟨i₀, j₀, h0⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (by ext i j; exact hc i j)
    have e1 : ∀ i j, M i j = u i * v j := fun i j => by rw [h1]; rfl
    have e2 : ∀ i j, M i j = u' i * v' j := fun i j => by rw [h2]; rfl
    have hu : u i₀ ≠ 0 := fun h => h0 (by rw [e1, h, zero_mul])
    have hv : v j₀ ≠ 0 := fun h => h0 (by rw [e1, h, mul_zero])
    have hu' : u' i₀ ≠ 0 := fun h => h0 (by rw [e2, h, zero_mul])
    have hv' : v' j₀ ≠ 0 := fun h => h0 (by rw [e2, h, mul_zero])
    refine ⟨u' i₀ / u i₀, div_ne_zero hu' hu, ?_, ?_⟩
    · funext i
      have a := (e1 i j₀).symm.trans (e2 i j₀)
      have b := (e1 i₀ j₀).symm.trans (e2 i₀ j₀)
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      apply mul_left_cancel₀ hv'
      linear_combination u i * b - u i₀ * a
    · funext j
      have a := (e1 i₀ j).symm.trans (e2 i₀ j)
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination a
