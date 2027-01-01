import OMAStatements.S_arxiv_2510_20533_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_2510_20533_c2

private lemma stationary (x c : ℝ) (h : ∀ t : ℝ, 2*t*x ≤ c) : x = 0 := by
  by_contra hx
  have e : 2*((c+1)/(2*x))*x = c+1 := by
    field_simp
  linarith [h ((c+1)/(2*x))]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_20533_c2.main := by
  intro X I P F _ _ ip T Γ B μ Λ period dual trace grad
    sym pos adj bound _ norm energy orth stokes exactness critical optimal
  have le : μ⁻¹ ≤ Λ := by simpa [energy,norm] using bound B
  refine lt_of_le_of_ne le ?_
  intro eq
  have first : ∀ v, ip v (T B) = Λ * ip v B := by
    intro v
    apply sub_eq_zero.mp
    apply stationary _ (Λ * ip v v - ip v (T v))
    intro t
    have h := bound (t • B + v)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,energy,norm,eq] at h
    rw [adj B v,sym (T B) v,sym B v] at h
    linarith
  have eigen : T B = Λ • B := by
    apply sub_eq_zero.mp
    apply pos
    rw [map_sub,map_smul,smul_eq_mul,first]
    exact sub_self _
  have curl : T B = μ⁻¹ • B := by rw [eq,eigen]
  have zero : ∀ i, period B i = 0 ∧ dual B i = 0 := by
    intro i
    obtain ⟨a,b⟩ := stokes B curl i
    rw [a,b,curl,map_smul,smul_eq_mul,orth]
    simp
  obtain ⟨f,hf⟩ := exactness B curl zero
  obtain ⟨p,hp⟩ := critical f
  exact optimal B norm eigen p (by rw [hf,hp])
