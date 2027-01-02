import OMAStatements.S_arxiv_2505_24387_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2505_24387_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_24387_c2.main := by
  intro I _ non H s G _ sym pos row Q
  have ident (v : I → ℝ) :
      2*Q v = 2*(H-s)*(∑ i, (v i)^2) + ∑ i, ∑ j, G i j * (v i - v j)^2 := by
    have a : (∑ i, ∑ j, G i j * (v i)^2) = s*(∑ i, (v i)^2) := by
      simp_rw [← Finset.sum_mul,row]
      rw [Finset.mul_sum]
    have b : (∑ i, ∑ j, G i j * (v j)^2) = s*(∑ i, (v i)^2) := by
      rw [Finset.sum_comm,← a]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [sym j i]))
    have expand (i j : I) : G i j * (v i-v j)^2 =
        G i j*(v i)^2 + G i j*(v j)^2 - 2*(G i j*v i*v j) := by ring
    simp_rw [expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    unfold Q
    linarith [a,b]
  refine ⟨ident,?_,?_⟩
  · intro defpos
    obtain ⟨i⟩ := non
    have hk := defpos (fun _ => 1) ⟨i,one_ne_zero⟩
    have he := ident (fun _ => 1)
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,add_zero] at he
    by_contra! bad
    have w := mul_nonpos_of_nonpos_of_nonneg
      (show 2*(H-s) ≤ 0 by linarith) (show 0 ≤ ∑ _i : I, (1:ℝ)^2 from
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · rintro gt v ⟨i,hi⟩
    have a : 0 < ∑ j, (v j)^2 := Finset.sum_pos'
      (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    have b : 0 ≤ ∑ i, ∑ j, G i j * (v i - v j)^2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (pos i j) (sq_nonneg _)
    linarith [ident v,mul_pos (sub_pos.mpr gt) a]
