import OMAStatements.S_mo_220421_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

open OMA.S_mo_220421_c2

theorem OMA.solution : type_of% @OMA.S_mo_220421_c2.main := by
  intro n
  have deriv (z : Z n) (X : Fin n → Fin n → ℂ) (i j : Fin n) :
      tangent z X i j = X i j * (z j - z i) := by
    simp [tangent, mul_sub, mul_comm]
  have block (z : Z n) (i j : Fin n) (_ : i < j) :
      area (plane z i j) = (z j-z i) * star (z j-z i) := by
    have aux (w : ℂ) : plane z i j w = w * (z j - z i) := by
      unfold plane
      rw [deriv]
      simp
    unfold area
    rw [aux,aux,one_mul]
    generalize z j - z i = w
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have formula (z : Z n) : jac z = delta z * star (delta z) := by
    unfold jac delta
    simp only [star_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j hj
    exact block z i j (Finset.mem_filter.mp hj).2
  refine ⟨deriv,block,formula,?_,?_⟩
  · intro z a
    have scale : delta (fun i => a*z i) =
        a^(∑ i : Fin n, (above i).card) * delta z := by
      unfold delta
      simp only [← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.prod_pow_eq_pow_sum]
    rw [formula,scale,formula,star_mul,star_pow,mul_pow]
    ring
  intro M alt orth
  have eps (s : Perm n) : sign s * star (sign s) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h|h <;> simp [sign,h]
  let H := fun (s t : Perm n) (z : Z n) => term s z * star (term t z)
  have expn : (jac : Z n → ℂ) =
      ∑ s : Perm n, ∑ t : Perm n, (sign s * star (sign t)) • H s t := by
    funext z
    rw [formula,alt,star_sum]
    simp only [Finset.sum_apply,Finset.sum_mul,Finset.mul_sum,star_mul,
      Pi.smul_apply,smul_eq_mul,H]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have pair (s t : Perm n) :
      M ((sign s * star (sign t)) • H s t) = if s=t then 1 else 0 := by
    have eq : M (H s t) = if s=t then 1 else 0 := orth s t
    rw [map_smul,smul_eq_mul,eq]
    by_cases h : s=t
    · subst t
      rw [eps,one_mul]
    · simp [h]
  have mass : M jac = (n.factorial : ℂ) := by
    rw [expn]
    simp only [map_sum,pair]
    simp [Perm,Fintype.card_perm]
  refine ⟨mass,?_⟩
  intro c hc
  rw [mass] at hc
  exact eq_inv_of_mul_eq_one_left hc
