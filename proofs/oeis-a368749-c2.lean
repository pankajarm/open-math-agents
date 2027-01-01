import OMAStatements.S_oeis_a368749_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_oeis_a368749_c2


private theorem dividesPower {p r : Nat} (hp : p.Prime) (hr : r.Prime)
    (n : Nat) (h : p ∣ r^n) : p = r := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one (by simpa using h))
  | succ n ih =>
    rw [Nat.pow_succ,hp.dvd_mul] at h
    exact h.elim ih ((Nat.prime_dvd_prime_iff_eq hp hr).mp)

private theorem block (m d : Nat) (hm : 0 < m) (hd : 2 ≤ d) (h : d ∣ m)
    (r : Nat) (hr : r.Prime) (n : Nat) : m*m+d ≠ r^n := by
  obtain ⟨t,ht⟩ := h
  have htpos : 0 < t := by
    by_cases he : t = 0
    · rw [he,Nat.mul_zero] at ht
      omega
    · omega
  let w := m*t+1
  have hmt := Nat.mul_pos hm htpos
  have hw : w ≠ 1 := by unfold w; omega
  have splitEq : m*m+d = d*w := by
    unfold w
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d m,← ht]
  obtain ⟨a,ha,da⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  obtain ⟨b,hb,db⟩ := Nat.exists_prime_and_dvd hw
  intro eq
  rw [splitEq] at eq
  have ea := dividesPower ha hr n (eq ▸ Nat.dvd_mul_right_of_dvd da w)
  have eb := dividesPower hb hr n (eq ▸ Nat.dvd_mul_left_of_dvd db d)
  subst a
  subst b
  have dr : r ∣ m*t := Nat.dvd_mul_right_of_dvd (Nat.dvd_trans da ⟨t,ht⟩) _
  exact hr.not_dvd_one ((Nat.dvd_add_iff_right dr).mpr db)

private theorem above (N : Nat) : ∃ q : Nat, q.Prime ∧ N < q := by
  have f := Nat.factorial_pos N
  obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd (by omega : N.factorial+1 ≠ 1)
  refine ⟨q,p,?_⟩
  by_cases h : q ≤ N
  · exact False.elim (p.not_dvd_one ((Nat.dvd_add_iff_right
      (Nat.dvd_factorial p.pos h)).mpr d))
  · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a368749_c2.main := by
  intro k
  let m := (k+1).factorial
  let N := m*m+1
  have hm : 0 < m := Nat.factorial_pos _
  have hN : 2 ≤ N := by
    unfold N
    have := Nat.mul_pos hm hm
    omega
  let p := Nat.findGreatest Nat.Prime N
  have pq := above N
  let q := Nat.find pq
  have primeP : p.Prime := Nat.findGreatest_spec hN Nat.prime_two
  have lp : p ≤ N := Nat.findGreatest_le N
  have hq : q.Prime ∧ N < q := Nat.find_spec pq
  have run (i : Nat) (hi : i < k) (r : Nat) (hr : r.Prime) (n : Nat) :
      N+1+i ≠ r^n := by
    rw [show N+1+i=m*m+(i+2) by unfold N; omega]
    exact block m (i+2) hm (by omega) (Nat.dvd_factorial (by omega) (by omega)) r hr n
  refine ⟨p,q,N+1,primeP,hq.1,by omega,?_,?_,run⟩
  · by_cases h : N+1+k ≤ q
    · exact h
    · exact False.elim (run (q-(N+1)) (by omega) q hq.1 1 (by rw [Nat.pow_one]; omega))
  · intro r h1 h2 pr
    by_cases h : r ≤ N
    · have : r ≤ p := Nat.le_findGreatest h pr
      omega
    · exact Nat.find_min pq h2 ⟨pr,by omega⟩
