import OMAStatements.S_oeis_a387201_c2
import Mathlib.Init

open OMA.S_oeis_a387201_c2

private theorem trial (p : Nat) (hp : 1 < p) (hmax : p < 52*52)
    (h : ∀ d : Fin 52, d.val ∣ p → d.val = 1) : prime p := by
  refine ⟨hp,?_⟩
  rintro d ⟨e,rfl⟩
  by_cases hd : d < 52
  · exact Or.inl (h ⟨d,hd⟩ ⟨e,rfl⟩)
  have he : e < 52 := by
    by_cases he : 52 ≤ e
    · have := Nat.mul_le_mul (Nat.le_of_not_gt hd) he
      omega
    omega
  have he1 : e = 1 := h ⟨e,he⟩ ⟨d,Nat.mul_comm d e⟩
  exact Or.inr (by rw [he1,Nat.mul_one])

private theorem step (k d : Nat) : center (k+d) = center k * 3^d := by
  rw [center,center,Nat.pow_add,Nat.mul_assoc]

private theorem modFive (j : Nat) :
    center (2*j+1)%5 = 1 ∨ center (2*j+1)%5 = 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,step,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem modSeven (j : Nat) :
    center (3*j+2)%7 = 1 ∨ center (3*j+2)%7 = 6 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3*(j+1)+2 = (3*j+2)+3 by omega,step,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem modEleven (j : Nat) : center (5*j)%11 = 10 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 5*(j+1) = 5*j+5 by omega,step,Nat.mul_mod,ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a387201_c2.main := by
  refine ⟨by decide,⟨?_,?_⟩,?_⟩
  · exact trial 2591 (by decide) (by decide) (by decide +kernel)
  · exact trial 2593 (by decide) (by decide) (by decide +kernel)
  · rintro k ⟨hm,hp⟩
    have lo : 32 ≤ center k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have no (d : Nat) (h1 : 1 < d) (h2 : d < 30) :
        ¬d ∣ center k - 1 ∧ ¬d ∣ center k + 1 := by
      constructor
      · intro hd
        have := hm.2 d hd
        omega
      · intro hd
        have := hp.2 d hd
        omega
    refine ⟨?_,?_,?_⟩
    · have hn := no 5 (by decide) (by decide)
      by_cases h : k%2 = 0
      · exact h
      have hh := modFive (k/2)
      rw [show 2*(k/2)+1 = k by omega] at hh
      omega
    · intro h
      have hn := no 7 (by decide) (by decide)
      have hh := modSeven (k/3)
      rw [show 3*(k/3)+2 = k by omega] at hh
      omega
    · intro h
      have hn := no 11 (by decide) (by decide)
      have hh := modEleven (k/5)
      rw [show 5*(k/5) = k by omega] at hh
      omega
