import OMAStatements.S_mo_424900_c2
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_424900_c2

private theorem test_eq {n m : ℕ} (hn : 0 < n) : passes n m ↔ n.Coprime m := by
  constructor
  · intro ht
    by_contra h
    obtain ⟨p,hp,⟨k,hk⟩,⟨d,hd⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hdv : n ∣ m*k := ⟨d, by rw [hk,hd,mul_assoc,mul_assoc,mul_comm d k]⟩
    have hnk : n ∣ k := Nat.modEq_zero_iff_dvd.mp (ht k 0 (by
      rw [mul_zero]
      exact Nat.modEq_zero_iff_dvd.mpr hdv))
    have hkp : 0 < k := by
      by_contra! hz
      simp [show k = 0 by omega] at hk
      omega
    have hkn : k < n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hkp
    exact (Nat.not_le_of_lt hkn) (Nat.le_of_dvd hkp hnk)
  · intro h a b
    exact Nat.ModEq.cancel_left_of_coprime h

theorem OMA.solution : type_of% @OMA.S_mo_424900_c2.main := by
  intro A ha n hn
  have criterion :
      (∀ m, 0 < m → (∀ a, A a → Nat.Coprime a m) → Nat.Coprime n m) ↔
        supported A n := by
    constructor
    · intro H p hp hpn
      by_contra h
      have hcop : n.Coprime p := H p hp.pos (by
        intro a hA
        exact (hp.coprime_iff_not_dvd.mpr (fun hpa => h ⟨a,hA,hpa⟩)).symm)
      exact (hp.coprime_iff_not_dvd.mp hcop.symm) hpn
    · intro H m _ hm
      by_contra h
      obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      obtain ⟨a,hA,hpa⟩ := H p hp hpn
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpm⟩ (hm a hA)
  constructor
  · constructor
    · intro H
      exact criterion.mp fun m hm h => (test_eq hn).mp (H m hm fun a hA =>
        (test_eq (ha a hA)).mpr (h a hA))
    · intro H m hm h
      exact (test_eq hn).mpr (criterion.mpr H m hm fun a hA =>
        (test_eq (ha a hA)).mp (h a hA))
  · constructor
    · intro H
      exact criterion.mp fun m hm h => ((test_eq hm).mp (H m hm fun a hA =>
        (test_eq hm).mpr (h a hA).symm)).symm
    · intro H m hm h
      exact (test_eq hm).mpr (criterion.mpr H m hm fun a hA =>
        ((test_eq hm).mp (h a hA)).symm).symm
