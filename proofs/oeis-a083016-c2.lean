import OMAStatements.S_oeis_a083016_c2
import Mathlib

namespace OMA.P083016c2

open OMA.S_oeis_a083016_c2

private lemma two_dvd_mul_succ (t : ℕ) : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd

private lemma core (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hs : IsSquare (p + q)) : 4 ∣ p + q ∧ p % 4 ≠ q % 4 := by
  obtain ⟨r, hr⟩ := hs
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hre : 2 ∣ r := by
    rcases Nat.even_or_odd r with he | ho
    · exact he.two_dvd
    · exfalso
      obtain ⟨t, ht⟩ := ho
      subst ht
      have hexp : (2 * t + 1) * (2 * t + 1) = 4 * (t * t) + 4 * t + 1 := by ring
      rw [hexp] at hr
      obtain ⟨y, hy⟩ : ∃ y, t * t = y := ⟨_, rfl⟩
      rw [hy] at hr
      omega
  obtain ⟨m, hm⟩ := hre
  subst hm
  have hexp : 2 * m * (2 * m) = 4 * (m * m) := by ring
  rw [hexp] at hr
  obtain ⟨y, hy⟩ : ∃ y, m * m = y := ⟨_, rfl⟩
  rw [hy] at hr
  exact ⟨by omega, by omega⟩

private lemma nbr (q : ℕ) (hq : Nat.Prime q) (hq2 : q ≠ 2) (hs : IsSquare (2 + q)) :
    q % 8 = 7 := by
  obtain ⟨r, hr⟩ := hs
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hro : r % 2 = 1 := by
    rcases Nat.even_or_odd r with he | ho
    · exfalso
      obtain ⟨u, hu⟩ := he
      subst hu
      have hexp : (u + u) * (u + u) = 4 * (u * u) := by ring
      rw [hexp] at hr
      obtain ⟨y, hy⟩ : ∃ y, u * u = y := ⟨_, rfl⟩
      rw [hy] at hr
      omega
    · exact Nat.odd_iff.mp ho
  obtain ⟨t, ht⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
  subst ht
  have hexp : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by ring
  rw [hexp] at hr
  obtain ⟨s, hs2⟩ := two_dvd_mul_succ t
  rw [hs2] at hr
  omega

private lemma step (f : ℕ → ℕ) (hc : IsOddPrimeChain f) (i : ℕ) :
    f (i + 1) % 4 ≠ f i % 4 ∧ f (i + 2) % 4 = f i % 4 := by
  obtain ⟨hprime, hne, hsq⟩ := hc
  have h1 := core (f i) (f (i + 1)) (hprime i) (hprime (i + 1)) (hne i) (hne (i + 1)) (hsq i)
  have h2 := core (f (i + 1)) (f (i + 2)) (hprime (i + 1)) (hprime (i + 2)) (hne (i + 1))
    (hne (i + 2)) (hsq (i + 1))
  have ho0 : f i % 2 = 1 := Nat.odd_iff.mp ((hprime i).odd_of_ne_two (hne i))
  have ho1 : f (i + 1) % 2 = 1 := Nat.odd_iff.mp ((hprime (i + 1)).odd_of_ne_two (hne (i + 1)))
  have ho2 : f (i + 2) % 2 = 1 := Nat.odd_iff.mp ((hprime (i + 2)).odd_of_ne_two (hne (i + 2)))
  exact ⟨fun h => (h1.2) h.symm, by omega⟩

private lemma res_even (f : ℕ → ℕ) (hc : IsOddPrimeChain f) :
    ∀ i : ℕ, f (2 * i) % 4 = f 0 % 4 := by
  intro i
  induction i with
  | zero => norm_num
  | succ n ih =>
    have h := (step f hc (2 * n)).2
    have he : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [he, h, ih]

private lemma res_odd (f : ℕ → ℕ) (hc : IsOddPrimeChain f) :
    ∀ i : ℕ, f (2 * i + 1) % 4 = f 1 % 4 := by
  intro i
  induction i with
  | zero => norm_num
  | succ n ih =>
    have h := (step f hc (2 * n + 1)).2
    have he : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by ring
    rw [he, h, ih]

private lemma res_mod (f : ℕ → ℕ) (hc : IsOddPrimeChain f) (i : ℕ) :
    f i % 4 = f (i % 2) % 4 := by
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, hk⟩ := he
    have hk2 : i = 2 * k := by omega
    rw [hk2, Nat.mul_mod_right]
    exact res_even f hc k
  · obtain ⟨k, hk⟩ := ho
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [hk, hmod]
    exact res_odd f hc k

private lemma alt (f : ℕ → ℕ) (hc : IsOddPrimeChain f) (i j : ℕ) :
    f i % 4 = f j % 4 ↔ i % 2 = j % 2 := by
  have hne01 : f 1 % 4 ≠ f 0 % 4 := (step f hc 0).1
  have hi := res_mod f hc i
  have hj := res_mod f hc j
  constructor
  · intro h
    have hi2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
    have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hi2 with h1 | h1 <;> rcases hj2 with h2 | h2 <;>
      rw [h1] at hi <;> rw [h2] at hj <;> rw [h1, h2] <;> simp_all
  · intro h
    rw [hi, hj, h]

end OMA.P083016c2

open OMA.P083016c2 OMA.S_oeis_a083016_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a083016_c2.main :=
  ⟨core, nbr, step, alt⟩
