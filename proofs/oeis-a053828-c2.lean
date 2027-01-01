import OMAStatements.S_oeis_a053828_c2
import Mathlib.Init

open OMA.S_oeis_a053828_c2

private theorem shift (n k : Nat) : floors n (k+1) = n/7 + floors (n/7) k := by
  induction k with
  | zero => simp [floors]
  | succ k ih =>
    rw [floors,ih,floors,Nat.div_div_eq_div_mul,
      show 7^(k+1+1) = 7 * 7^(k+1) by rw [Nat.pow_succ,Nat.mul_comm]]
    omega

private theorem formula (n k : Nat) (h : n < 7^k) : digits n + 6*floors n k = n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    rw [digits,floors]
    decide
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hs := ih (n/7) (by omega)
    rw [shift]
    have hd : digits n = digits (n/7) + n%7 := by
      by_cases hz : n = 0
      · subst n
        simp
      · rw [digits,if_neg hz]
    omega

private theorem addFloor (m n d : Nat) (hd : 0 < d) :
    (m+n)/d = m/d + n/d + if d ≤ m%d+n%d then 1 else 0 := by
  have he : m+n = (m%d+n%d) + d*(m/d+n/d) := by
    rw [Nat.mul_add]
    have hm := Nat.mod_add_div m d
    have hn := Nat.mod_add_div n d
    omega
  rw [he,Nat.add_mul_div_left _ _ hd]
  have hm := Nat.mod_lt m hd
  have hn := Nat.mod_lt n hd
  split
  · next h =>
    have hh : (m%d+n%d)/d = 1 := Nat.div_eq_of_lt_le (by simp; omega) (by simp; omega)
    omega
  · next h =>
    rw [Nat.div_eq_of_lt (by omega : m%d+n%d < d)]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a053828_c2.main := by
  refine ⟨formula,?_⟩
  intro m n k h
  have he (j : Nat) : floors (m+n) j = floors m j + floors n j + carries m n j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [floors, carries]
      rw [ih,addFloor m n _ (Nat.pow_pos (by decide))]
      omega
  have ha := formula m k (by omega)
  have hb := formula n k (by omega)
  have hc := formula (m+n) k h
  have hq := he k
  omega
