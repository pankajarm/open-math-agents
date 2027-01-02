import OMAStatements.S_arxiv_2610_02604_c2
import Mathlib.Init

open OMA.S_arxiv_2610_02604_c2

private theorem recur {F : Coeff} (h : InKernel F) (i j k l u p q : Nat) :
    rest F i j k l u (p+1) (q+1) + ((u+1 : Nat) : Int) * F i j k l (u+1) p q = 0 := by
  simpa using h i j k l u (p+1) (q+1)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02604_c2.main := by
  constructor
  · intro F G d hf hg base i j k l u p q hi
    induction u using Nat.strongRecOn generalizing i j k l p q with
    | ind u ih =>
      cases u with
      | zero => exact base i j k l p q hi
      | succ u =>
        have layer (t : Nat) (ht : t ≤ u) (a b c e r s : Nat) (ha : d ≤ a) :
            F a b c e t r s = G a b c e t r s :=
          ih t (by omega) a b c e r s ha
        have hrest : rest F i j k l u (p+1) (q+1) = rest G i j k l u (p+1) (q+1) := by
          unfold rest
          rw [layer u (by omega) (i+1) (j-1) (k-1) l (p+1) (q+1) (by omega),
            layer u (by omega) i (j+1) (k-1) (l-1) (p+1) (q+1) hi,
            layer (u-1) (by omega) i j (k+1) (l-1) (p+1) (q+1) hi,
            layer (u-1) (by omega) i j k (l+1) (p+1-1) (q+1) hi]
        have hf' := recur hf i j k l u p q
        have hg' := recur hg i j k l u p q
        rw [hrest] at hf'
        exact Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero u))
          (Int.add_left_cancel (hf'.trans hg'.symm))
  · intro F h i p
    constructor
    · have e := h i 1 1 0 0 p 0
      simp [rest] at e
      apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero i))
      rw [Int.mul_zero]
      exact e
    · simpa [rest] using h i 0 0 0 1 (p+1) 0
