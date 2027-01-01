import OMAStatements.S_oeis_a147802_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a147802_c2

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

private theorem identity : ∀ n m : Nat, Nat.Coprime m 3 → m < 3^n →
    Nat.Coprime m (3^n-m) ∧
    rad (m*(3^n-m)*3^n) = 3 * rad (m*(3^n-m)) := by
  intro n m hm h
  have hm3 := Nat.prime_three.coprime_iff_not_dvd.mp hm.symm
  have hpos : 0 < m := by omega
  have hn : 0 < n := by
    cases n with
    | zero => simp at h; omega
    | succ n => omega
  have hd : 3 ∣ 3^n := by
    cases n with
    | zero => omega
    | succ n => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have hz : ¬3 ∣ m*(3^n-m) := by
    rw [Nat.prime_three.dvd_mul,Nat.dvd_sub_iff_right (Nat.le_of_lt h) hd]
    exact fun hh => hm3 (hh.elim id id)
  constructor
  · have hh := hm.pow_right n
    unfold Nat.Coprime at hh ⊢
    rw [← Nat.gcd_add_self_right m (3^n-m),Nat.sub_add_cancel (by omega)]
    exact hh
  · let z := m*(3^n-m)
    have hzp : 0 < z := Nat.mul_pos hpos (by omega)
    have hzle : z ≤ z*3^n := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 3 ≤ z*3^n :=
      Nat.le_trans (Nat.le_of_dvd (by omega : 0 < 3^n) hd)
        (Nat.le_mul_of_pos_left _ hzp)
    change scan (z*3^n) (z*3^n) = 3 * rad z
    rw [scaled z 3 n Nat.prime_three hz hn, if_pos h3,extend z _ hzp hzle]

theorem OMA.solution : type_of% @OMA.S_oeis_a147802_c2.main := by
  refine ⟨fun n m hm h => (identity n m hm h).2,?_⟩
  intro n m
  constructor
  · rintro ⟨hm,hl,h⟩
    refine ⟨hm,hl,?_⟩
    intro j hj hjl
    simp only [(identity n m hm hl).2,(identity n j hj hjl).2]
    exact Nat.mul_le_mul_left _ (h j hj hjl)
  · rintro ⟨hm,hl,h⟩
    refine ⟨hm,hl,?_⟩
    intro j hj hjl
    have he := h j hj hjl
    simp only [(identity n m hm hl).2,(identity n j hj hjl).2] at he
    change rad (m*(3^n-m)) ≤ rad (j*(3^n-j))
    omega
