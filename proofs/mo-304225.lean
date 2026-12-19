import OMAStatements.S_mo_304225
import Mathlib
-- Credit: @pankajarm

namespace OMA.W7_304225
open OMA.S_mo_304225

noncomputable def Q : Fin 6 → Pt
  | 0 => (0, 0)
  | 1 => (2, 0)
  | 2 => (0, 2)
  | 3 => (-2, 0)
  | 4 => (0, 0)
  | 5 => (0, 0)

noncomputable def A : Fin 3 → Fin 6 → Pt := fun i j => if i = 0 then (0, 0) else Q j

noncomputable def CC : Fin 3 → Circ
  | 0 => (-1, 0, 1)
  | 1 => (1, 0, 1)
  | 2 => (0, 1, 1)

noncomputable def D : Fin 5 → Circ
  | 0 => (1, 0, 1)
  | 1 => (1, 1, Real.sqrt 2)
  | 2 => (-1, 1, Real.sqrt 2)
  | 3 => (-1, 0, 1)
  | 4 => (0, 0, 0)

lemma s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma hC : ∀ (i : Fin 3) (j : Fin 6), On (CC ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩) (A i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [On, A, CC, Q] <;> norm_num

lemma h0 : ∃ c, ∀ j, On c (A 0 j) := ⟨(0, 0, 0), by intro j; simp [On, A]⟩

lemma hF : ∀ (i : Fin 2) (j : Fin 5), Face A i j := by
  intro i j
  refine ⟨D j, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [On, A, D, Q] <;> norm_num

lemma bad : ¬ ∃ c, ∀ j, On c (A 1 j) := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  simp [On, A, Q] at h0 h1 h3
  nlinarith

end OMA.W7_304225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304225.main) := by
  intro h
  have := (h 2 OMA.W7_304225.A OMA.W7_304225.CC OMA.W7_304225.hC OMA.W7_304225.h0
    OMA.W7_304225.hF 1).2
  exact OMA.W7_304225.bad this
