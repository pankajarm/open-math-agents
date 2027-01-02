import OMAStatements.S_mo_433491_c2
import Mathlib

namespace MahlerEasy433491

open Module

lemma int_abs_lt_one (k : ℤ) (h : |(k : ℝ)| < 1) : k = 0 := by
  have : |k| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  omega

end MahlerEasy433491

open MahlerEasy433491 Module in
theorem OMA.solution : type_of% @OMA.S_mo_433491_c2.main := by
  intro n a b Λ x y hx hy hxi hyi hab
  by_contra hcon
  push Not at hcon
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range y) with hK
  set L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range x) with hL
  have horth : ∀ i j, inner ℝ (y j) (x i) = 0 := by
    intro i j
    obtain ⟨k, hk⟩ := hy j (x i) (hx i)
    have hb : |inner ℝ (y j) (x i)| < 1 := by
      calc |inner ℝ (y j) (x i)| ≤ ‖y j‖ * ‖x i‖ := abs_real_inner_le_norm _ _
        _ = ‖x i‖ * ‖y j‖ := mul_comm _ _
        _ < 1 := hcon i j
    rw [hk] at hb ⊢
    simp [int_abs_lt_one k hb]
  have hle : L ≤ Kᗮ := by
    rw [hL, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    rw [hK] at hu
    refine Submodule.span_induction (p := fun u _ => inner ℝ u (x i) = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩; exact horth i j
    · simp
    · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
    · intro c u _ hu; rw [real_inner_smul_left, hu, mul_zero]
  have h1 : finrank ℝ L = a := by
    rw [hL, finrank_span_eq_card hxi, Fintype.card_fin]
  have h2 : finrank ℝ K = b := by
    rw [hK, finrank_span_eq_card hyi, Fintype.card_fin]
  have h3 : finrank ℝ K + finrank ℝ Kᗮ = n := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have h4 : finrank ℝ L ≤ finrank ℝ Kᗮ := Submodule.finrank_mono hle
  omega
