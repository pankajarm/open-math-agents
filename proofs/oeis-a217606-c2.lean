import OMAStatements.S_oeis_a217606_c2
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_oeis_a217606_c2

private lemma noThree {q : Nat} (hq : q.Prime) (gt : 3 < q) : q % 3 ≠ 0 := by
  intro e
  have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e)
  omega

private lemma residue {p q : Nat} (p3 : 3 < p) (p12 : p % 12 = 1)
    (q3 : 3 < q) (hq : q.Prime) (hs : ((p+q)/2).Prime) : q % 12 = 1 := by
  have oq := hq.eq_two_or_odd
  have tq := noThree hq q3
  have os := hs.eq_two_or_odd
  have ts := noThree hs (by omega)
  have qr : q % 12 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd q (by decide : 2 ∣ 12)]
    omega
  have qt : q % 12 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12)]
    exact tq
  have em : ((1+q%12)%12)/2 = ((p+q)/2)%6 := by
    rw [← Nat.mod_mul_right_div_self]
    change _ = ((p+q)%12)/2
    rw [Nat.add_mod p q, p12]
  have s2 : ((1+q%12)%12)/2%2 = 1 := by
    rw [em, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
    omega
  have s3 : ((1+q%12)%12)/2%3 ≠ 0 := by
    rw [em, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    exact ts
  have table : ∀ t : Fin 12, t.val%2 = 1 → t.val%3 ≠ 0 →
      ((1+t.val)%12)/2%2 = 1 → ((1+t.val)%12)/2%3 ≠ 0 → t.val = 1 := by decide
  exact table ⟨q%12, Nat.mod_lt _ (by decide)⟩ qr qt s2 s3

theorem OMA.solution : type_of% @OMA.S_oeis_a217606_c2.main := by
  intro a n seg
  have h : ∀ i, i ≤ n → 3 < a i ∧ (a i).Prime ∧ a i % 12 = 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [seg.1]
      decide
    | succ i ih =>
      intro le
      obtain ⟨gt,_,rem⟩ := ih (by omega)
      obtain ⟨qgt,pr,_,sm⟩ := (seg.2 i le).1
      exact ⟨qgt,pr,residue gt rem qgt pr sm⟩
  refine ⟨fun i hi => (h i hi).2, ?_⟩
  rintro p ⟨gt,pr,_,sm⟩
  exact residue (h n (Nat.le_refl _)).1 (h n (Nat.le_refl _)).2.2 gt pr sm
