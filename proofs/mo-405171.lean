import OMAStatements.S_mo_405171
import Mathlib
-- Credit: @pankajarm

theorem OMA.x405171_card_units (F : Type) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

theorem OMA.x405171_surj (F : Type) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    Function.Surjective (fun x : F => x ^ d) ↔ Nat.Coprime d (Fintype.card F - 1) := by
  constructor
  · intro hs
    have hi : Function.Injective (fun x : F => x ^ d) := Finite.injective_iff_surjective.mpr hs
    by_contra hc
    obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    rw [← OMA.x405171_card_units F] at hpm
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := Fˣ) p hpm
    have h1 : a ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp (ha ▸ hpd)
    have h2 : ((a : F)) ^ d = (1 : F) ^ d := by
      rw [one_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have h3 : (a : F) = 1 := hi h2
    have h4 : a = 1 := Units.ext h3
    rw [h4, orderOf_one] at ha
    exact hp.one_lt.ne ha
  · intro hc y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy, zero_pow (by omega : d ≠ 0)]⟩
    · have hb := Nat.Coprime.pow_left_bijective (G := Fˣ) (n := d)
        (by rw [OMA.x405171_card_units F]; exact hc.symm)
      obtain ⟨u, hu⟩ := hb.2 (Units.mk0 y hy)
      refine ⟨(u : F), ?_⟩
      have := congrArg (fun z : Fˣ => (z : F)) hu
      simpa [Units.val_pow_eq_pow_val] using this

theorem OMA.x405171_frob (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Function.Bijective (fun x : F => x ^ p) := by
  have hi : Function.Injective (fun x : F => x ^ p) := by
    intro x y hxy
    have h : (x - y) ^ p = 0 := by
      rw [sub_pow_char]; exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h)
  exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  intro F _ _
  exact ⟨fun d hd => OMA.x405171_surj F d hd, fun p _ _ => OMA.x405171_frob F p⟩
