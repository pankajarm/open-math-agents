import OMAStatements.S_mo_224357_c2
import Mathlib

namespace CorrC2

open ZMod Finset

lemma dft_corr (N : ℕ) [NeZero N] (a b : ZMod N → ℝ) :
    𝓕 (fun k => ((OMA.S_mo_224357_c2.corr a b k : ℝ) : ℂ)) =
      (fun u => 𝓕 (fun j => (a j : ℂ)) (-u) * 𝓕 (fun j => (b j : ℂ)) u) := by
  funext u
  simp only [dft_apply, smul_eq_mul, OMA.S_mo_224357_c2.corr]
  push_cast
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun k => ?_
  simp only [Equiv.coe_addLeft]
  have e : -(k * u) = -(j * -u) + -((j + k) * u) := by ring
  rw [e, AddChar.map_add_eq_mul]
  ring

end CorrC2

open ZMod in
theorem OMA.solution : type_of% @OMA.S_mo_224357_c2.main := by
  intro N _ a b
  rw [← CorrC2.dft_corr N a b, LinearEquiv.symm_apply_apply]
