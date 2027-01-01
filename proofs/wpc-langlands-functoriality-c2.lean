import OMAStatements.S_wpc_langlands_functoriality_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_wpc_langlands_functoriality_c2

theorem OMA.solution : type_of% @OMA.S_wpc_langlands_functoriality_c2.main := by
  intro q n hq hn χ hχ
  have hpow : Character q (fun a => χ a ^ n) := by
    refine ⟨by simp [hχ.1], ?_, ?_, ?_⟩
    · intro a b
      dsimp only
      rw [hχ.2.1, mul_pow]
    · intro a
      dsimp only
      rw [hχ.2.2.1]
    · intro a
      exact (pow_ne_zero_iff hn.ne').trans (hχ.2.2.2 a)
  refine ⟨fun a => χ a ^ n, ⟨hpow, fun _ _ _ => rfl⟩, ?_⟩
  rintro ψ ⟨hψ, hp⟩
  have same : ∀ a : ℕ, 0 < a → ψ a = χ a ^ n := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      by_cases hone : a = 1
      · simp [hone, hψ.1, hχ.1]
      obtain ⟨p, hpr, b, rfl⟩ := Nat.exists_prime_and_dvd hone
      have hb := Nat.pos_of_mul_pos_left ha
      have hlt : b < p * b := by simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt hb
      have hpp : ψ p = χ p ^ n := by
        by_cases hc : Nat.Coprime p q
        · exact hp p hpr hc
        · exact (not_ne_iff.mp (mt (hψ.2.2.2 p).mp hc)).trans
            (not_ne_iff.mp (mt (hpow.2.2.2 p).mp hc)).symm
      rw [hψ.2.1, hχ.2.1, mul_pow, hpp, ih b hlt hb]
  funext a
  calc
    ψ a = ψ (a + q) := (hψ.2.2.1 a).symm
    _ = χ (a + q) ^ n := same _ (by omega)
    _ = χ a ^ n := by rw [hχ.2.2.1]
