import OMAStatements.S_mo_138495_c2
import Mathlib

namespace MO138495B

open OMA.S_mo_138495_c2 PowerSeries

lemma supp_mul {f g : Series} {n : ℕ} (h : coeff n (f * g) ≠ 0) :
    ∃ a b, n = a + b ∧ coeff a f ≠ 0 ∧ coeff b g ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  exact ⟨a, b, hab.symm, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

lemma supp_sq {f : Series} {n : ℕ} (h : coeff n (f * f) ≠ 0) :
    ∃ m, n = 2 * m ∧ coeff m f ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [coeff_mul]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (coeff p.2 f), ← two_mul]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · intro p hp hne heq
    apply hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h12 : p.1 = p.2 := by
      have := congrArg Prod.fst heq; simpa using this.symm
    rw [← h12] at hp ⊢
    rw [hc p.1 (by omega), zero_mul]
  · intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢; simp; omega
  · intro p _; rfl

lemma supp_F {n : ℕ} (h : coeff n F ≠ 0) : ∃ s, Odd s ∧ n = s ^ 2 := by
  classical
  unfold F at h
  rw [coeff_mk] at h
  by_contra hc
  exact h (by convert if_neg hc)

lemma supp_G {N n : ℕ} (h : coeff n (G N) ≠ 0) : ∃ t, Odd t ∧ n = N * t ^ 2 := by
  unfold G at h
  rw [coeff_mk] at h
  by_cases hd : N ∣ n
  · rw [if_pos hd] at h
    obtain ⟨t, ht, he⟩ := supp_F h
    obtain ⟨c, rfl⟩ := hd
    refine ⟨t, ht, ?_⟩
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    · rw [Nat.mul_div_cancel_left c h0] at he; rw [he]
  · exact absurd (if_neg hd) h

lemma odd_sq_mod8 {s : ℕ} (hs : Odd s) : s ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hs
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  rw [h1, hm]; omega

lemma sq_ne (N : ℕ) [Fact N.Prime] (c : ZMod N) (s : ZMod N) (hs : s ≠ 0) :
    IsSquare (c * s ^ 2) ↔ IsSquare c := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / s, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, hr⟩
    exact ⟨r * s, by rw [hr]; ring⟩

lemma legendre_part (N : ℕ) [Fact N.Prime] (c s t : ℕ) (j : ℕ) (hj : (j : ZMod N) = c) :
    ((c * s ^ 2 + N * t ^ 2 : ℕ) : ZMod N) = 0 ∨
      (IsSquare (((c * s ^ 2 + N * t ^ 2 : ℕ) : ZMod N)) ↔ IsSquare (j : ZMod N)) := by
  have e : ((c * s ^ 2 + N * t ^ 2 : ℕ) : ZMod N) = (c : ZMod N) * (s : ZMod N) ^ 2 := by
    push_cast; rw [ZMod.natCast_self]; ring
  rw [e, hj]
  by_cases hs : (s : ZMod N) = 0
  · left; rw [hs]; ring
  · right; exact sq_ne N _ _ hs

end MO138495B

open OMA.S_mo_138495_c2 PowerSeries MO138495B in
theorem OMA.solution : type_of% @OMA.S_mo_138495_c2.main := by
  intro N hN hodd
  have := Fact.mk hN
  have hN8 : N % 2 = 1 := Nat.odd_iff.1 hodd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := supp_F hn
    refine ⟨odd_sq_mod8 hs, ?_⟩
    have := legendre_part N 1 s 0 1 (by simp)
    simpa using this
  · intro n hn
    obtain ⟨t, ht, rfl⟩ := supp_G hn
    have h8 := odd_sq_mod8 ht
    refine ⟨by rw [Nat.mul_mod, h8, mul_one, Nat.mod_mod], Or.inl ?_⟩
    push_cast; rw [ZMod.natCast_self, zero_mul]
  · intro n hn
    obtain ⟨t, _, rfl⟩ := supp_G hn
    exact Dvd.intro _ rfl
  · intro n hn
    obtain ⟨a, b, rfl, ha, hb⟩ := supp_mul hn
    rw [pow_two] at ha
    obtain ⟨m, rfl, hm⟩ := supp_sq ha
    obtain ⟨s, hs, rfl⟩ := supp_F hm
    obtain ⟨t, ht, rfl⟩ := supp_G hb
    have h8s := odd_sq_mod8 hs
    have h8t := odd_sq_mod8 ht
    refine ⟨?_, ?_⟩
    · have : N * t ^ 2 % 8 = N % 8 := by rw [Nat.mul_mod, h8t, mul_one, Nat.mod_mod]
      omega
    · exact legendre_part N 2 s t (N + 2) (by push_cast; rw [ZMod.natCast_self, zero_add])
  · intro n hn
    obtain ⟨a, b, rfl, ha, hb⟩ := supp_mul hn
    rw [show F ^ 4 = (F * F) * (F * F) by ring] at ha
    obtain ⟨m, rfl, hm⟩ := supp_sq ha
    obtain ⟨m', rfl, hm'⟩ := supp_sq hm
    obtain ⟨s, hs, rfl⟩ := supp_F hm'
    obtain ⟨t, ht, rfl⟩ := supp_G hb
    have h8s := odd_sq_mod8 hs
    have h8t := odd_sq_mod8 ht
    refine ⟨?_, ?_⟩
    · have : N * t ^ 2 % 8 = N % 8 := by rw [Nat.mul_mod, h8t, mul_one, Nat.mod_mod]
      omega
    · have := legendre_part N 4 s t (N + 4) (by push_cast; rw [ZMod.natCast_self, zero_add])
      rw [show 2 * (2 * s ^ 2) = 4 * s ^ 2 by ring]
      exact this
