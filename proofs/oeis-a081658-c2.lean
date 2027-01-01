import OMAStatements.S_oeis_a081658_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_oeis_a081658_c2

private theorem smallFact (p : Nat) (hp : p.Prime) (n : Nat) (hn : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]
    rintro (h|h)
    · exact Nat.not_le_of_gt hn (Nat.le_of_dvd (by omega) h)
    · exact ih (by omega) h

private theorem once (p k : Nat) (hp : p.Prime) (hk : 0 < k) (hl : k < p) :
    ∃ q, p.choose k = p*q ∧ ¬p ∣ q := by
  have ha := Nat.add_one_mul_choose_eq (p-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.sub_add_cancel hk] at ha
  have hh : p ∣ p.choose k * k := ⟨(p-1).choose (k-1),ha.symm⟩
  have he := (hp.dvd_mul.mp hh).resolve_right (fun h => Nat.not_le_of_gt hl (Nat.le_of_dvd hk h))
  obtain ⟨q,hq⟩ := he
  refine ⟨q,hq,?_⟩
  intro hd
  rw [hq,Nat.mul_assoc] at ha
  have hc := Nat.mul_left_cancel hp.pos ha
  apply smallFact p hp (p-1) (by omega)
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : k-1 ≤ p-1),hc]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _

theorem OMA.solution : type_of% @OMA.S_oeis_a081658_c2.main := by
  intro p k hp hk hl
  obtain ⟨q,hq,hu⟩ := once p k hp hk hl
  simp only [entry,Int.natAbs_mul, Int.natAbs_natCast,hq,Nat.mul_assoc]
  refine ⟨⟨_,rfl⟩,?_⟩
  constructor
  · rintro ⟨d,hd⟩
    rw [Nat.mul_assoc] at hd
    have h : p ∣ q * (euler k).natAbs := ⟨d,Nat.mul_left_cancel hp.pos hd⟩
    exact (hp.dvd_mul.mp h).resolve_left hu
  · rintro ⟨d,hd⟩
    refine ⟨q*d,?_⟩
    rw [hd,Nat.mul_assoc,Nat.mul_left_comm q]
