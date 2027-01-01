import OMAStatements.S_oeis_a126693_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a126693_c2

private def factor : Nat → Nat
  | 2 => 2
  | 3 => 13
  | 5 => 5
  | 11 => 7
  | 17 => 67
  | 23 => 11
  | 29 => 13
  | 41 => 23
  | 47 => 37
  | 53 => 7
  | _ => 3

private theorem certificate : ∀ i : Fin 59, Nat.Prime i.val →
    2 ≤ factor i.val ∧ factor i.val ≤ 67 ∧
    factor i.val ∣ 1712220510 ∧ factor i.val ∣ 10000-i.val := by
  decide +kernel

private theorem lower (t p : Nat) (h : term (target t) p) : 59 ≤ p := by
  apply Nat.le_of_not_lt
  intro hp
  have cert := certificate ⟨p,hp⟩ h.1
  change 2 ≤ factor p ∧ factor p ≤ 67 ∧
    factor p ∣ 1712220510 ∧ factor p ∣ 10000-p at cert
  obtain ⟨hd,hu,hm,hq⟩ := cert
  have he : target t-p = 10000-p + 1712220510*t := by unfold target; omega
  have hb : factor p < target t-p := by unfold target; omega
  apply (Nat.prime_def_lt'.mp h.2).2 _ hd hb
  rw [he]
  exact Nat.dvd_add hq (Nat.dvd_mul_right_of_dvd hm t)

private theorem large : Nat.Prime 9941 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,fun m hm hs => ?_⟩
  have ht : Nat.sqrt 9941 < 100 := Nat.sqrt_lt.mpr (by decide)
  have trial : ∀ i : Fin 100, 2 ≤ i.val → ¬ i.val ∣ 9941 := by decide +kernel
  exact trial ⟨m,by omega⟩ hm

theorem OMA.solution : type_of% @OMA.S_oeis_a126693_c2.main := by
  constructor
  · intro t p h
    have hp := lower t p h
    have hq := h.2.two_le
    have hs : term (target t) (target t-p) := by
      refine ⟨h.2,?_⟩
      rw [show target t-(target t-p) = p by omega]
      exact h.1
    have := lower t _ hs
    omega
  · have h : Nat.Prime 59 := by decide +kernel
    exact ⟨⟨h,large⟩,⟨large,h⟩⟩
