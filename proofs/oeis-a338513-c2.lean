import OMAStatements.S_oeis_a338513_c2
import Mathlib.Init

open OMA.S_oeis_a338513_c2

private theorem constantTotal (f : Nat → Nat) (k c : Nat) (h : ∀ j, j < k → f j = c) :
    total f k = k*c := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih (fun i hi => h i (by omega)), h k (by omega), Nat.succ_mul]

private theorem missing (f : Nat → Bool) (k : Nat) :
    total (fun i => (f i).toNat) k ≤ k ∧
    (∀ j, j < k → f j = false → total (fun i => (f i).toNat) k < k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total]
    have hb : (f k).toNat ≤ 1 := by cases f k <;> decide
    constructor
    · omega
    · intro j hj hf
      by_cases he : j = k
      · subst j
        simp only [hf, Bool.toNat_false]
        omega
      · have := ih.2 j (by omega) hf
        omega

theorem OMA.solution : type_of% @OMA.S_oeis_a338513_c2.main := by
  intro n hn
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij hj
    unfold degrees
    split <;> split <;> omega
  · unfold sum
    rw [constantTotal (fun i => degrees n (i+1)) (n-1) (n-1) (fun j _ => by simp [degrees])]
    rw [degrees, if_pos rfl]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod]
    rcases (show (n-1)%2 = 0 ∨ (n-1)%2 = 1 by omega) with h | h <;> rw [h] <;> omega
  · intro i hi hi'
    right
    rw [degrees,if_neg (by omega : n-i-1 ≠ 0)]
    omega
  · rintro ⟨A,hloop,hsym,hdeg⟩
    have all (i : Nat) (hi : i < n-1) : A 0 (i+1) = true := by
      have he := hdeg (i+1) (by omega)
      rw [degrees, if_neg (by omega : i+1 ≠ 0),sum] at he
      have hm := (missing (fun j => A (i+1) (j+1)) (n-1)).2 i hi (hloop _ (by omega))
      rw [hsym 0 (i+1) (by omega) (by omega)]
      cases hx : A (i+1) 0
      · rw [hx] at he
        simp only [Bool.toNat_false] at he
        omega
      · rfl
    have he := hdeg 0 (by omega)
    rw [degrees,if_pos rfl,sum,
        constantTotal (fun i => (A 0 (i+1)).toNat) (n-1) 1 (fun j hj => by rw [all j hj]; rfl)] at he
    omega
