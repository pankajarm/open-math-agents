import OMAStatements.S_oeis_a053827_c2
import Mathlib.Init

open OMA.S_oeis_a053827_c2

private theorem block (q r : Nat) (hr : r < 6) : a (6*q+r) = a q + r := by
  by_cases hz : 6*q+r = 0
  · have hq : q = 0 := by omega
    have hr' : r = 0 := by omega
    simp [hq,hr']
  · rw [a,if_neg hz,show (6*q+r)/6 = q by omega,show (6*q+r)%6 = r by omega]

private theorem aligned (q : Nat) : window (6*q) = 15 + 6*a q := by
  have h₀ : a (6*q) = a q := block q 0 (by decide)
  unfold window
  rw [h₀,block q 1 (by decide),block q 2 (by decide),block q 3 (by decide),
    block q 4 (by decide),block q 5 (by decide)]
  omega

private theorem slide (n : Nat) : window (n+1) + a n = window n + a (n+6) := by
  unfold window
  simp only [Nat.add_assoc, show 1+1 = (2:Nat) by decide, show 1+2 = (3:Nat) by decide,
    show 1+3 = (4:Nat) by decide, show 1+4 = (5:Nat) by decide, show 1+5 = (6:Nat) by decide]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a053827_c2.main := by
  constructor
  · intro f
    constructor
    · rintro ⟨h0,h⟩
      funext n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases hn : n = 0
        · rw [hn,h0,a,if_pos rfl]
        have hv := h (n/6) (n%6) (by omega)
        rw [show 6*(n/6)+n%6 = n by omega,ih (n/6) (by omega)] at hv
        have ha := block (n/6) (n%6) (by omega)
        rw [show 6*(n/6)+n%6 = n by omega] at ha
        exact hv.trans ha.symm
    · rintro rfl
      exact ⟨by rw [a,if_pos rfl],block⟩
  · intro q r hr
    induction r with
    | zero => simp [aligned]
    | succ r ih =>
      have ht : r < 6 := by omega
      have hp := slide (6*q+r)
      rw [block q r ht, show 6*q+r+6 = 6*(q+1)+r by omega,block (q+1) r ht,
        ih (by omega)] at hp
      have hm : (6-r)*a q = (6-(r+1))*a q + a q := by
        rw [show 6-r = (6-(r+1))+1 by omega,Nat.succ_mul]
      rw [Nat.succ_mul r,← Nat.add_assoc (6*q) r 1]
      omega
