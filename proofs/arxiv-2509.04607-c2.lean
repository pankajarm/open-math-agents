import OMAStatements.S_arxiv_2509_04607_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2509_04607_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607_c2.main := by
  intro u v d grows
  have estimate (m) (hm : 0 < m) (j) :
      leading u v j * m^2 ≤ betti u v m j ∧
      betti u v m j ≤ leading u v j * m^2 + (6+4*u+4*v)*m := by
    by_cases h : j = 0
    · simp only [leading, betti, if_pos h]
      have eq : 2 + 2*(1+m*u)*(2*(1+m*v)) =
          4*u*v*m^2 + (6 + 4*u*m + 4*v*m) := by ring
      rw [eq, Nat.add_mul, Nat.add_mul]
      omega
    · simp only [leading, betti, if_neg h, Nat.zero_mul, Nat.zero_add, Nat.zero_le, true_and]
      rw [Nat.add_mul, Nat.add_mul]
      split
      · have eq : 2*(1+m*u) + 2*(1+m*v) = 4 + 2*u*m + 2*v*m := by ring
        rw [eq]
        rw [Nat.mul_assoc, Nat.mul_assoc 2 v, Nat.mul_assoc 4 u, Nat.mul_assoc 4 v]
        omega
      · split <;> omega
  refine ⟨estimate, ?_⟩
  intro k _
  obtain ⟨N, hN⟩ := grows (k*(6+4*u+4*v)+1)
  refine ⟨N, ?_⟩
  intro n hn j
  have big : k*(6+4*u+4*v) < d n := hN n hn
  have pos : 0 < d n := by omega
  have bound := (estimate (d n) pos j).2
  have err : betti u v (d n) j - leading u v j * (d n)^2 ≤ (6+4*u+4*v)*d n := by
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left k err)
  rw [← Nat.mul_assoc, pow_two]
  exact Nat.mul_lt_mul_of_pos_right big pos
