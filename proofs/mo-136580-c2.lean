import OMAStatements.S_mo_136580_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_136580_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_136580_c2.main := by
  intro d hd hs p hp hrec
  have dlow : 173 < 100*d := by nlinarith
  have dhigh : d < 2 := by nlinarith
  have pos (x : ℤ) : 0 < law d x :=
    mul_pos (by linarith) (pow_pos (by linarith) _)
  have top (x : ℤ) : law d x ≤ 1 := by
    unfold law
    exact mul_le_one₀ (by linarith) (pow_nonneg (by linarith) _)
      (pow_le_one₀ (by linarith) (by linarith))
  have edge (n : ℕ) :
      4 * (d/3 * (2-d)^(n+1)) =
        d/3 * (2-d)^n + d/3 * (2-d)^(n+2) := by
    rw [pow_succ _ (n+1),pow_succ _ n]
    linear_combination -(d/3 * (2-d)^n) * hs
  have recLaw (x : ℤ) :
      4 * law d x = (if x = 0 then 2 else 0) + law d (x-1) + law d (x+1) := by
    by_cases h : x = 0
    · subst x
      norm_num [law]
      nlinarith
    rw [if_neg h,zero_add]
    unfold law
    by_cases hx : 0 < x
    · rw [show (x+1).natAbs = (x-1).natAbs+2 by omega,
          show x.natAbs = (x-1).natAbs+1 by omega]
      exact edge _
    · rw [show (x-1).natAbs = (x+1).natAbs+2 by omega,
          show x.natAbs = (x+1).natAbs+1 by omega,add_comm (_ * _) (_ * _)]
      exact edge _
  let S : Set ℝ := Set.range (fun x => |p x - law d x|)
  have nonempty : S.Nonempty := ⟨_,0,rfl⟩
  have bounded : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    apply abs_le.mpr
    constructor <;> linarith [(hp x).1,(hp x).2,pos x,top x]
  have ub (x : ℤ) : |p x - law d x| ≤ sSup S :=
    le_csSup bounded ⟨x,rfl⟩
  have contr : sSup S ≤ sSup S / 2 := by
    apply csSup_le nonempty
    rintro _ ⟨x,rfl⟩
    have h₁ := abs_le.mp (ub (x-1))
    have h₂ := abs_le.mp (ub (x+1))
    apply abs_le.mpr
    constructor <;> linarith [hrec x,recLaw x]
  have eq : p = law d := by
    funext x
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (by linarith [ub x]) (abs_nonneg _)
  refine ⟨eq,?_,?_⟩
  · intro i j _ h1 h2
    rw [eq,joint,if_neg h1,if_neg h2]
    have hh := mul_pos (add_pos (pos (i-1)) (pos (i+1)))
      (add_pos (pos (j-1)) (pos (j+1)))
    unfold empty
    linarith
  · rw [eq]
    have haux : d/3 * (2-d)^2 = 7*d/3 - 4 := by
      linear_combination ((d-4)/3) * hs
    norm_num [joint,empty,law,haux]
    <;> nlinarith
