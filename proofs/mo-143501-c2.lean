import OMAStatements.S_mo_143501_c2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_143501_c2 RatFunc

namespace Clutch
variable {K : Type} [Field K]

private lemma parity {A B : Mat K} (h : Move A B) :
    intDegree A.det % 2 = intDegree B.det % 2 := by
  induction h with
  | same => rfl
  | rev _ ih => exact ih.symm
  | chain _ _ ih ij => exact ih.trans ij
  | basis A U V ha hu hv =>
    obtain ⟨_,u,c,ec⟩ := hu
    obtain ⟨_,v,d,ed⟩ := hv
    rw [Matrix.det_mul, Matrix.det_mul, intDegree_mul (mul_ne_zero u ha) v,
      intDegree_mul u ha, ec, ed, intDegree_C, intDegree_C, zero_add, add_zero]
  | twist A t ha ht =>
    rw [Matrix.det_smul,Fintype.card_fin,pow_two,intDegree_mul (mul_ne_zero ht ht) ha,
      intDegree_mul ht ht]
    omega
  | graded => simp [Matrix.det_fin_two_of]

private lemma jump (n : ℕ) : Move (family K n) (family K (n+2)) := by
  let t : RatFunc K := X
  have nt : t ≠ 0 := RatFunc.X_ne_zero
  let U : Mat K := !![1,0;-t^(n+1),1]
  let V : Mat K := !![t⁻¹,-1;1,0]
  have u : chart t U := by
    refine ⟨?_,by simp [U,Matrix.det_fin_two_of],1,by simp [U,Matrix.det_fin_two_of]⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1,by simp [U]⟩
    · exact ⟨0,by simp [U]⟩
    · exact ⟨-Polynomial.X^(n+1),by simp [U]⟩
    · exact ⟨1,by simp [U]⟩
  have v : chart t⁻¹ V := by
    refine ⟨?_,by simp [V,Matrix.det_fin_two_of],1,by simp [V,Matrix.det_fin_two_of]⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨Polynomial.X,by simp [V]⟩
    · exact ⟨-1,by simp [V]⟩
    · exact ⟨1,by simp [V]⟩
    · exact ⟨0,by simp [V]⟩
  have ha : (family K n).det ≠ 0 := by
    simpa [family,Matrix.det_fin_two_of] using pow_ne_zero n nt
  have det : (U * family K n * V).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero u.2.1 ha) v.2.1
  have eq : t • (U * family K n * V) = !![1,-t;0,t^(n+2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,V,family,Matrix.mul_apply,Fin.sum_univ_two,← show t = X from rfl,
        nt,pow_succ] <;> field_simp <;> ring
  have h := Move.chain (Move.basis _ _ _ ha u v) (Move.twist _ t det nt)
  rw [eq] at h
  exact h.chain (.graded _ _ _)

private lemma reduce (n : ℕ) : Move (family K (n%2)) (family K n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 2
    · rw [Nat.mod_eq_of_lt lt]
      exact .same _
    have prev := ih (n-2) (by omega)
    rw [show (n-2)%2 = n%2 by omega] at prev
    have next : Move (family K (n-2)) (family K (n-2+2)) := jump _
    rw [show n-2+2 = n by omega] at next
    exact prev.chain next

end Clutch

theorem OMA.solution : type_of% @OMA.S_mo_143501_c2.main := by
  intro k _ m n
  have deg (r : ℕ) : intDegree (family k r).det = r := by
    simp only [family,Matrix.det_fin_two_of,one_mul,zero_mul,sub_zero]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,
        ih,intDegree_X]
      omega
  constructor
  · intro h
    have p := Clutch.parity h
    rw [deg,deg] at p
    omega
  · intro h
    have hm : Move (family k (m%2)) (family k m) := Clutch.reduce m
    rw [h] at hm
    exact hm.rev.chain (Clutch.reduce n)
