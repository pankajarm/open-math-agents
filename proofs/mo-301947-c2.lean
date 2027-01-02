import OMAStatements.S_mo_301947_c2
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_301947_c2

namespace PrincipalLevel

private lemma rescale (N : ℤ) (hN : 0 < N) (k : ℕ) (ι : Type) [Fintype ι]
    (χ : ι → ℤ → ℂ) (g : ι → ℂ → ℂ) (hg : ∀ i, levelSquare N k (χ i) (g i))
    (a b c d : ℤ) (hdet : a*d - (N*b)*(N*c) = 1) (z : ℂ) (hz : 0 < z.im) :
    slash k (fun w => ∑ i, g i (w / N)) a (N*b) (N*c) d (N*z) =
    ∑ i, χ i d * g i z := by
  have hd : a*d - b*(N^2*c) = 1 := by
    rw [show b*(N^2*c) = (N*b)*(N*c) by ring]
    exact hdet
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfrac : ((a : ℂ) * (N*z) + ↑(N*b)) / (↑(N*c) * (N*z) + d) / N =
      (a*z + b) / (↑(N^2*c) * z + d) := by
    rw [div_right_comm, Int.cast_mul,
      show (a : ℂ) * (N*z) + N*b = (a*z + b) * N by ring,
      mul_div_cancel_right₀ _ hn]
    push_cast
    congr 1
    ring
  unfold slash
  simp only [hfrac, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [show (↑(N*c) : ℂ) * (N*z) = ↑(N^2*c) * z by push_cast; ring]
  exact hg i a b c d hd z hz

end PrincipalLevel

theorem OMA.solution : type_of% @OMA.S_mo_301947_c2.main := by
  intro N hN k ι _ χ g hg hi
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro hp i t
    have hd : (1 + N*(-t))*(1 + N*t) - (N*(-t^2))*(N*1) = 1 := by ring
    apply sub_eq_zero.mp
    apply hi (fun j => χ j (1 + N*t) - 1) _ i
    intro z hz
    have hz' : 0 < ((N : ℂ)*z).im := by
      simpa [Complex.mul_im] using mul_pos hn' hz
    have he := hp (-t) (-t^2) 1 t hd (N*z) hz'
    rw [PrincipalLevel.rescale N hN k ι χ g hg _ _ _ _ hd z hz] at he
    simp only [mul_div_cancel_left₀ _ hn] at he
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, he, sub_self]
  · intro hχ a b c d hd z hz
    have hz' : 0 < (z / N).im := by
      rw [Complex.div_intCast_im]
      exact div_pos hz hn'
    have he := PrincipalLevel.rescale N hN k ι χ g hg _ _ _ _ hd _ hz'
    simpa only [mul_div_cancel₀ _ hn, hχ, one_mul] using he
