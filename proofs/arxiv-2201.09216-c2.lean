import OMAStatements.S_arxiv_2201_09216_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2201_09216_c2

open Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216_c2.main := by
  intro I _ a E h C z ha hc hz hn e0 half unit period b m n hb pos comm
  have start : flow a E z 0 = z := by
    funext i
    simp [flow, e0]
  have active : ∃ i, z i ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    have zero : ∀ i, z i = 0 := fun i => Classical.byContradiction (fun nz => bad ⟨i,nz⟩)
    have eq : level a z = 0 := by simp [level, zero]
    exact hc.ne' (hz.symm.trans eq)
  dsimp only
  refine ⟨?_,by rw [start]; exact hn,?_,?_⟩
  · intro s
    simp only [level, flow, normSq_mul, unit, one_mul]
    exact hz
  · obtain ⟨i,hi⟩ := active
    refine ⟨(1/2)*a i,?_⟩
    intro eq
    rw [start] at eq
    have same := congrFun eq i
    unfold flow at same
    rw [mul_div_cancel_right₀ _ (ha i).ne'] at same
    exact half (mul_right_cancel₀ hi (same.trans (one_mul _).symm))
  · let N := ∏ i, n i
    have np : 0 < N := Finset.prod_pos (fun i _ => pos i)
    refine ⟨(N : ℝ)*b,mul_pos (Nat.cast_pos.mpr np) hb,?_⟩
    intro s
    funext i
    by_cases hi : z i = 0
    · simp [flow,hi]
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    have turns : (N : ℝ)*b / a i = ((m i*k : Nat) : ℝ) := by
      apply (div_eq_iff (ha i).ne').mpr
      unfold N
      rw [hk,Nat.cast_mul,Nat.cast_mul]
      calc
        _ = (n i*b)*(k : ℝ) := by ring
        _ = _ := by rw [← comm i hi]; ring
    unfold flow
    rw [add_div,turns,period]
