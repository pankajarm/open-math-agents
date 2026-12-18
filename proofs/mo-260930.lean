import OMAStatements.S_mo_260930
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w1A

open OMA.S_mo_260930

theorem realized_gcd {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA) (a b : ℕ)
    (ha : ∃ Z : CH2, U.albaneseAction Z = (a : EndA))
    (hb : ∃ Z : CH2, U.albaneseAction Z = (b : EndA)) :
    ∃ Z : CH2, U.albaneseAction Z = ((Nat.gcd a b : ℕ) : EndA) := by
  obtain ⟨Z1, h1⟩ := ha
  obtain ⟨Z2, h2⟩ := hb
  refine ⟨Nat.gcdA a b • Z1 + Nat.gcdB a b • Z2, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, h1, h2]
  have h := Nat.gcd_eq_gcd_ab a b
  rw [← Int.cast_natCast (R := EndA) (Nat.gcd a b), h]
  push_cast
  rw [zsmul_eq_mul, zsmul_eq_mul]
  rw [(Int.cast_commute (Nat.gcdA a b) (a : EndA)).eq, (Int.cast_commute (Nat.gcdB a b) (b : EndA)).eq]

theorem realized_list {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA) (Ns : List ℕ)
    (h : ∀ n ∈ Ns, HasMultipleUniversalZeroCycle U n) :
    ∃ Z : CH2, U.albaneseAction Z = ((listGcd Ns : ℕ) : EndA) := by
  induction Ns with
  | nil => exact ⟨0, by simp [listGcd]⟩
  | cons n ns ih =>
    have h1 := (h n (by simp)).2
    have h2 := ih (fun m hm => h m (by simp [hm]))
    exact realized_gcd U n (listGcd ns) h1 h2

end OMA.X233w1A

open OMA.S_mo_260930 OMA.X233w1A in
theorem OMA.solution : type_of% @OMA.S_mo_260930.main := by
  refine ⟨?_, fun CH2 EndA _ _ U => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro CH2_C CH2_S EndJC EndA _ _ _ _ P hC
    obtain ⟨Zc, hZc⟩ := hC
    have key : P.uS.albaneseAction (P.pullPush Zc) = (P.indexN : EndA) := by
      rw [P.compat, show P.uC.albaneseAction Zc = 1 from hZc, P.endMap_one]
    refine ⟨⟨P.indexN_pos, _, key⟩, fun h1 => ⟨P.pullPush Zc, ?_⟩⟩
    show _ = _
    rw [key, h1, Nat.cast_one]
  · intro N1 N2 h1 h2
    obtain ⟨Z, hZ⟩ := realized_gcd U N1 N2 h1.2 h2.2
    refine ⟨⟨Nat.gcd_pos_of_pos_left _ h1.1, Z, hZ⟩, fun hc => ⟨Z, ?_⟩⟩
    show _ = _
    rw [hZ, hc, Nat.cast_one]
  · intro Ns h hg
    obtain ⟨Z, hZ⟩ := realized_list U Ns h
    exact ⟨Z, by show _ = _; rw [hZ, hg, Nat.cast_one]⟩
  · intro CH2_1 CH2_2 EndA_1 EndA_2 _ _ _ _ U1 U2 f φ hc
    refine ⟨fun ⟨Z, hZ⟩ => ⟨f Z, ?_⟩, fun N ⟨hN, Z, hZ⟩ => ⟨hN, f Z, ?_⟩⟩
    · show _ = _
      rw [hc, show U1.albaneseAction Z = 1 from hZ, map_one]
    · rw [hc, hZ, map_natCast]
  · intro CH2 EndA _ _ U deg hdeg d hd hdiv
    have degN : ∀ N : ℕ, deg (N : EndA) = (N : ℤ) := by
      intro N
      rw [← nsmul_one, map_nsmul, hdeg, nsmul_eq_mul, mul_one]
    refine ⟨fun ⟨Z, hZ⟩ => ?_, fun N ⟨_, Z, hZ⟩ => ?_⟩
    · have := hdiv Z
      rw [show U.albaneseAction Z = 1 from hZ, hdeg] at this
      have : (d : ℤ) ∣ 1 := this
      have := Int.eq_one_of_dvd_one (by positivity) this
      omega
    · have := hdiv Z
      rw [hZ, degN] at this
      exact_mod_cast this
  · refine ⟨⟨⟨AddMonoidHom.mk' (fun p : ℤ × ℤ => 2 * p.1 + 3 * p.2)
        (fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring), one_ne_zero⟩,
        ⟨by norm_num, (1, 0), by simp⟩, ⟨by norm_num, (0, 1), by simp⟩, ⟨(-1, 1), by
          show _ = _
          simp⟩⟩,
      ⟨⟨AddMonoidHom.mk' (fun k : ℤ => 2 * k) (fun p q => by ring), one_ne_zero⟩,
        ⟨by norm_num, 1, by simp⟩, ?_, ?_⟩⟩
    · rintro ⟨Z, hZ⟩
      change 2 * Z = 1 at hZ
      omega
    · rintro N ⟨_, Z, hZ⟩
      change 2 * Z = (N : ℤ) at hZ
      omega
