import OMAStatements.S_oeis_a144652_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a144652_c2

private theorem sorted (h m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (he : entry m n = h) : occurs h := by
  by_cases hs : n ≤ m
  · exact ⟨m,n,hn,hs,he⟩
  · refine ⟨n,m,hm,by omega,?_⟩
    unfold entry at he ⊢
    rw [show 2*n*m+n+m = 2*m*n+m+n by grind]
    exact he

private theorem primeOfMissing (h p : Nat) (hh : 0 < h) (hx : ¬ occurs h)
    (hp : p = 4*h+1 ∨ p = 4*h+3) : p.Prime := by
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega,?_⟩
  rintro d hd ⟨e,hde⟩
  by_cases he : d = 1
  · exact he
  have hodd : ¬2 ∣ p := by omega
  have ho1 : ¬2 ∣ d := fun ha => hodd (by rw [hde]; exact Nat.dvd_mul_right_of_dvd ha e)
  have ho2 : ¬2 ∣ e := fun ha => hodd (by rw [hde]; exact Nat.dvd_mul_left_of_dvd ha d)
  have he1 : e ≠ 1 := by
    intro he1
    rw [he1,Nat.mul_one] at hde
    omega
  let m := d/2
  let n := e/2
  have hm : d = 2*m+1 := by unfold m; omega
  have hn : e = 2*n+1 := by unfold n; omega
  have hid : p = 2*(2*m*n+m+n)+1 := by
    rw [hde,hm,hn]
    grind
  exact False.elim (hx (sorted h m n (by omega) (by omega) (by unfold entry; omega)))

theorem OMA.solution : type_of% @OMA.S_oeis_a144652_c2.main := by
  intro h hh
  constructor
  · intro hx
    exact ⟨primeOfMissing h _ hh hx (Or.inl rfl),
      primeOfMissing h _ hh hx (Or.inr rfl)⟩
  · rintro ⟨hp,hq⟩ ⟨m,n,hn,hm,he⟩
    unfold entry at he
    have hid : (2*m+1)*(2*n+1) = 2*(2*m*n+m+n)+1 := by grind
    have hnprime : ¬ ((2*m+1)*(2*n+1)).Prime := by
      intro hprod
      have heq := hprod.eq_one_or_self_of_dvd _ (Nat.dvd_mul_right (2*m+1) (2*n+1))
      have hlarge := Nat.mul_le_mul_left (2*m+1) (show 2 ≤ 2*n+1 by omega)
      omega
    have hc : (2*m+1)*(2*n+1) = 4*h+1 ∨ (2*m+1)*(2*n+1) = 4*h+3 := by omega
    rcases hc with e|e <;> rw [e] at hnprime <;> contradiction
