import OMAStatements.S_mo_315588
import Mathlib
-- Credit: @pankajarm
-- Witness: the twisted-cubic set-theoretic complete intersection (Hartshorne I, Ex. 2.17(c)).

namespace OMA.X278w3A

lemma coord_analytic (k : Fin 4) :
    AnalyticOnNhd ℂ (fun p : Fin 4 → ℂ => p k) Set.univ := by
  intro x _
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).analyticAt x

lemma f_analytic : AnalyticOnNhd ℂ (fun p : Fin 4 → ℂ => p 0 * p 2 - p 1 ^ 2) Set.univ :=
  ((coord_analytic 0).mul (coord_analytic 2)).sub ((coord_analytic 1).pow 2)

lemma g_analytic : AnalyticOnNhd ℂ
    (fun p : Fin 4 → ℂ => 2 * p 1 * p 2 * p 3 - p 2 ^ 3 - p 0 * p 3 ^ 2) Set.univ := by
  have h2 : AnalyticOnNhd ℂ (fun _ : Fin 4 → ℂ => (2 : ℂ)) Set.univ :=
    fun x _ => analyticAt_const
  exact ((((h2.mul (coord_analytic 1)).mul (coord_analytic 2)).mul (coord_analytic 3)).sub
    ((coord_analytic 2).pow 3)).sub ((coord_analytic 0).mul ((coord_analytic 3).pow 2))

end OMA.X278w3A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315588.main) := by
  intro h
  apply h
  refine ⟨Set.univ, Filter.univ_mem, fun p => p 0 * p 2 - p 1 ^ 2,
    fun p => 2 * p 1 * p 2 * p 3 - p 2 ^ 3 - p 0 * p 3 ^ 2,
    OMA.X278w3A.f_analytic, OMA.X278w3A.g_analytic, ?_⟩
  intro p _
  simp only [OMA.S_mo_315588.wallSurface, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have : 2 * p 1 * p 2 * p 3 - p 2 ^ 3 - p 0 * p 3 ^ 2 =
        p 2 * (p 1 * p 3 - p 2 ^ 2) - p 3 * (p 0 * p 3 - p 1 * p 2) := by ring
    rw [this, h2, h3]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      have : (p 0 * p 3 - p 1 * p 2) ^ 2 =
          -(p 0) * (2 * p 1 * p 2 * p 3 - p 2 ^ 3 - p 0 * p 3 ^ 2)
            - p 2 ^ 2 * (p 0 * p 2 - p 1 ^ 2) := by ring
      rw [this, h1, h2]; ring
    · apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      have : (p 1 * p 3 - p 2 ^ 2) ^ 2 =
          -(p 2) * (2 * p 1 * p 2 * p 3 - p 2 ^ 3 - p 0 * p 3 ^ 2)
            - p 3 ^ 2 * (p 0 * p 2 - p 1 ^ 2) := by ring
      rw [this, h1, h2]; ring
