import OMAStatements.S_mo_377151
import Mathlib
-- Credit: @pankajarm

open BigOperators

theorem OMA.x207w6_part2 (V : Type) [AddCommGroup V] [Module ℝ V]
    (I : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ x y : V, I x y = I y x)
    (r : ℕ) (C : Fin r → V) (a : Fin r → ℝ) (P_D : V)
    (hOrth : ∀ i : Fin r, I P_D (C i) = 0)
    (hNegDef : ∀ v : Fin r → ℝ, v ≠ 0 →
      ∑ i : Fin r, ∑ j : Fin r, v i * v j * I (C i) (C j) < 0) :
    I (P_D + ∑ i : Fin r, a i • C i) (P_D + ∑ i : Fin r, a i • C i) ≤ I P_D P_D ∧
      (a ≠ 0 → I (P_D + ∑ i : Fin r, a i • C i) (P_D + ∑ i : Fin r, a i • C i) < I P_D P_D) := by
  have h1 : I P_D (∑ i : Fin r, a i • C i) = 0 := by
    simp [map_sum, map_smul, hOrth]
  have h2 : I (∑ i : Fin r, a i • C i) P_D = 0 := by rw [hSym]; exact h1
  have h3 : I (∑ i : Fin r, a i • C i) (∑ i : Fin r, a i • C i) =
      ∑ i : Fin r, ∑ j : Fin r, a i * a j * I (C i) (C j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hSym (C j) (C i)]; ring
  have hexp : I (P_D + ∑ i : Fin r, a i • C i) (P_D + ∑ i : Fin r, a i • C i) =
      I P_D P_D + ∑ i : Fin r, ∑ j : Fin r, a i * a j * I (C i) (C j) := by
    simp only [map_add, LinearMap.add_apply]
    rw [h1, h2, h3]; ring
  rw [hexp]
  refine ⟨?_, fun ha => by linarith [hNegDef a ha]⟩
  by_cases ha : a = 0
  · subst ha; simp
  · linarith [hNegDef a ha]

theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ Eff Nef Amp hEff hAN
    refine ⟨?_, ?_⟩
    · rintro D ⟨A, hA, E, hE, rfl⟩ E' hE'
      exact ⟨A, hA, E + E', hEff _ hE _ hE', by abel⟩
    · rintro D ⟨A, hA, E, hE, rfl⟩ P_D hmax
      have h := hmax A (hAN hA) (by simpa using hE)
      exact ⟨A, hA, P_D - A, h, by abel⟩
  · intro V _ _ I hSym r C a P_D hOrth hNegDef
    exact OMA.x207w6_part2 V I hSym r C a P_D hOrth hNegDef
