import OMAStatements.S_oeis_a362552_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_oeis_a362552_c2

private theorem above (N : Nat) : ∃ q : Nat, q.Prime ∧ N < q := by
  have f := Nat.factorial_pos N
  obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd (by omega : N.factorial+1 ≠ 1)
  refine ⟨q,p,?_⟩
  by_cases h : q ≤ N
  · exact False.elim (p.not_dvd_one ((Nat.dvd_add_iff_right
      (Nat.dvd_factorial p.pos h)).mpr d))
  · omega

private theorem shares {p q z : Nat} (hp : p.Prime) (hq : q.Prime) (hz : ¬q ∣ z) :
    share (p*q) z ↔ p ∣ z := by
  constructor
  · rintro ⟨r,hr,h,d⟩
    rcases hr.dvd_mul.mp h with e | e
    · rwa [← (Nat.prime_dvd_prime_iff_eq hr hp).mp e]
    · exact False.elim (hz (by rwa [← (Nat.prime_dvd_prime_iff_eq hr hq).mp e]))
  · exact fun d => ⟨p,hp,Nat.dvd_mul_right _ _,d⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a362552_c2.main := by
  classical
  rintro x y hx hy ⟨p,hp,e⟩ used
  have many (B : Nat) : ∃ m, B < m ∧ eligible x y used m := by
    obtain ⟨q,hq,h⟩ := above (x+y+B+used.sum)
    have qx : ¬q ∣ x := fun d => by have := Nat.le_of_dvd hx d; omega
    have qy : ¬q ∣ y := fun d => by have := Nat.le_of_dvd hy d; omega
    have high : q ≤ p*q := Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (Nat.dvd_mul_left _ _)
    refine ⟨p*q, by omega, by omega, ?_, ⟨q,hq,iff_of_true (Nat.dvd_mul_left _ _) qx⟩, ?_⟩
    · intro mem
      have bound : ∀ u : List Nat, p*q ∈ u → p*q ≤ u.sum := by
        intro u
        induction u with
        | nil => simp
        | cons a t ih =>
          simp only [List.mem_cons,List.sum_cons]
          rintro (h1|h2)
          · omega
          · have := ih h2
            omega
      have := bound used mem
      omega
    · rw [shares hp hq qx, shares hp hq qy]
      exact e
  obtain ⟨m,_,hm⟩ := many 0
  have ex : ∃ n, eligible x y used n := ⟨m,hm⟩
  exact ⟨many, Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
