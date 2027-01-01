import OMAStatements.S_arxiv_2009_13934_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2009_13934_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_13934_c2.main := by
  intro q left K _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a b
    constructor
    · intro h
      cases left
      · have e : a + ((q : ℤ) + 1) * b = 0 ∧ 0 ≤ a := by simpa [chart] using h
        have hb : b ≤ 0 := by
          by_contra! hn
          have p := mul_pos (show 0 < (q : ℤ) + 1 by omega) hn
          omega
        refine ⟨(-b).toNat, ?_, ?_⟩
        · have z : ((-b).toNat : ℤ) = -b := by omega
          simp [expo,z]
          <;> linarith
        · intro k hk
          simp [expo] at hk
          omega
      · have e : a + ((q : ℤ) + 1) * b = 0 ∧ 0 ≤ b := by simpa [chart] using h
        refine ⟨b.toNat, ?_, ?_⟩
        · have z : (b.toNat : ℤ) = b := by omega
          simp [expo,z]
          <;> linarith
        · intro k hk
          simp [expo] at hk
          omega
    · rintro ⟨j,hj,_⟩
      cases left <;> simp [expo] at hj <;> obtain ⟨rfl,rfl⟩ := hj
      · simp [chart]
        <;> exact mul_nonneg (by omega) (by omega)
      · simp [chart]
        <;> ring
  · intro i j
    cases left <;> simp [expo,Prod.mk_add_mk,mul_add,add_comm]
  · intro f g h
    funext i j
    exact congrFun (congrFun h (i+1)) j
  · intro f g e
    refine ⟨fun i j => f (i+1) j, ?_⟩
    funext i j
    cases i with
    | zero => exact congrFun (congrFun e 0) (j+1)
    | succ i => rfl
  · intro f
    constructor
    · intro e
      refine ⟨fun i j => f (i+1) j, fun i j => if i = 0 then f 0 (j+1) else 0, ?_⟩
      funext i j
      cases i <;> cases j <;> simp [base,ratio,e]
    · rintro ⟨g,h,rfl⟩
      simp [base,ratio]
  · intro f g
    constructor
    · intro e
      have atij : ∀ i j, base f i j + ratio g i j = 0 :=
        fun i j => congrFun (congrFun e i) j
      refine ⟨fun i j => f i (j+1), ⟨?_,?_⟩, ?_⟩
      · funext i j
        cases j with
        | zero => simpa [base,ratio] using atij (i+1) 0
        | succ j => rfl
      · funext i j
        cases i with
        | zero => simpa [base,ratio] using atij 0 (j+1)
        | succ i =>
          change g (i+1) j = -f i (j+1)
          exact eq_neg_of_add_eq_zero_right (atij (i+1) (j+1))
      · intro k hk
        funext i j
        exact (congrFun (congrFun hk.1 i) (j+1)).symm
    · rintro ⟨h,⟨rfl,rfl⟩,_⟩
      funext i j
      cases i <;> cases j <;> simp [base,ratio]
