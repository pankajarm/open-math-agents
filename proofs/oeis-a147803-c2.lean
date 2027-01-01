import OMAStatements.S_oeis_a147803_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a147803_c2

private theorem extend (m k : Nat) (hm : 0 < m) (h : m ≤ k) :
    scan m k = rad m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : m = k+1
    · subst m
      rfl
    have hn : ¬ k+1 ∣ m := fun d => by have := Nat.le_of_dvd hm d; omega
    rw [scan,if_neg (fun a => hn a.2),ih (by omega)]

private theorem scaled (z p n : Nat) (hp : p.Prime) (hz : ¬p ∣ z) (hn : 0 < n)
    (k : Nat) : scan (z*p^n) k = (if p ≤ k then p else 1)*scan z k := by
  induction k with
  | zero => simp [scan, Nat.not_le.mpr hp.pos]
  | succ k ih =>
    rw [scan,scan]
    by_cases he : k+1 = p
    · have hd : p ∣ p^n := by
        cases n with
        | zero => omega
        | succ n => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
      have hx : p ∣ z*p^n := Nat.dvd_mul_left_of_dvd hd _
      simp only [he, hp,hx,hz,ih,if_neg (by omega : ¬ p ≤ k)]
      simp
    · have ht : ((k+1).Prime ∧ k+1 ∣ z*p^n) ↔ ((k+1).Prime ∧ k+1 ∣ z) := by
        constructor
        · rintro ⟨hq,hd⟩
          have hnot : ¬ k+1 ∣ p := fun h => he ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
          exact ⟨hq, ((hq.coprime_iff_not_dvd.mpr hnot).pow_right n).dvd_of_dvd_mul_right hd⟩
        · exact fun ⟨h,hz'⟩ => ⟨h,Nat.dvd_mul_right_of_dvd hz' _⟩
      simp only [ht,ih,show p ≤ k+1 ↔ p ≤ k by omega]
      split <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a147803_c2.main := by
  intro n m hm h
  have hm5 := Nat.prime_five.coprime_iff_not_dvd.mp hm.symm
  have hpos : 0 < m := by omega
  have hn : 0 < n := by
    cases n with
    | zero => simp at h; omega
    | succ n => omega
  have hd : 5 ∣ 5^n := by
    cases n with
    | zero => omega
    | succ n => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have hz : ¬5 ∣ m*(5^n-m) := by
    rw [Nat.prime_five.dvd_mul,Nat.dvd_sub_iff_right (Nat.le_of_lt h) hd]
    exact fun hh => hm5 (hh.elim id id)
  constructor
  · have hh := hm.pow_right n
    unfold Nat.Coprime at hh ⊢
    rw [← Nat.gcd_add_self_right m (5^n-m),Nat.sub_add_cancel (by omega)]
    exact hh
  · let z := m*(5^n-m)
    have hzp : 0 < z := Nat.mul_pos hpos (by omega)
    have hzle : z ≤ z*5^n := Nat.le_mul_of_pos_right _ (by omega)
    have h5 : 5 ≤ z*5^n :=
      Nat.le_trans (Nat.le_of_dvd (by omega : 0 < 5^n) hd)
        (Nat.le_mul_of_pos_left _ hzp)
    change scan (z*5^n) (z*5^n) = 5 * rad z
    rw [scaled z 5 n Nat.prime_five hz hn, if_pos h5,extend z _ hzp hzle]
