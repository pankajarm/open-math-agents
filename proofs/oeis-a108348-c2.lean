import OMAStatements.S_oeis_a108348_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a108348_c2

private theorem lower (p k : Nat) : p^k ≤ value p k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm, value]
    exact Nat.le_trans (Nat.mul_le_mul_left p ih) (Nat.le_succ _)

private theorem linear (p q j : Nat) (hp : p.Prime) (hq : q.Prime)
    (h : value p 1 = value q j) : (p,1) = (q,j) := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  cases j with
  | zero => simp [value] at h; omega
  | succ j =>
    simp only [value, Nat.mul_one, Nat.add_right_cancel_iff] at h
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp ⟨value q j,h⟩
    subst q
    cases j with
    | zero => rfl
    | succ j =>
      have hl : 2 ≤ p^(j+1) :=
        Nat.le_trans hp' (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ j+1))
      have hm := Nat.mul_le_mul_left p (Nat.le_trans hl (lower p (j+1)))
      omega

private def decode : Nat → Nat × Nat
  | 7 => (2,2)
  | 15 => (2,3)
  | 63 => (2,5)
  | 127 => (2,6)
  | 255 => (2,7)
  | 511 => (2,8)
  | 1023 => (2,9)
  | 13 => (3,2)
  | 40 => (3,3)
  | 121 => (3,4)
  | 364 => (3,5)
  | 156 => (5,3)
  | 781 => (5,4)
  | 57 => (7,2)
  | 400 => (7,3)
  | 133 => (11,2)
  | 183 => (13,2)
  | 307 => (17,2)
  | 381 => (19,2)
  | 553 => (23,2)
  | 871 => (29,2)
  | 993 => (31,2)
  | _ => (0,0)

private theorem finite : ∀ p : Fin 32, p.val.Prime → ∀ k : Fin 10, 2 ≤ k.val →
    value p.val k.val < 1024 → value p.val k.val ≠ 31 →
      decode (value p.val k.val) = (p.val,k.val) := by
  decide +kernel

private theorem recover (p k n : Nat) (hp : p.Prime) (he : value p k = n)
    (hl : 1 < n) (hu : n < 1024) (hk : k ≠ 1) (hn : n ≠ 31) :
    decode n = (p,k) := by
  subst n
  have hk' : 2 ≤ k := by
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 1 hl)
    | succ k => omega
  have h₂ := hp.two_le
  have hb := lower p k
  have hp' : p < 32 := by
    by_cases h : 32 ≤ p
    · have hx := Nat.le_trans (Nat.pow_le_pow_left h 2) (Nat.pow_le_pow_right hp.pos hk')
      omega
    · omega
  have hk'' : k < 10 := by
    by_cases h : 10 ≤ k
    · have hx := Nat.le_trans (Nat.pow_le_pow_left h₂ 10) (Nat.pow_le_pow_right hp.pos h)
      omega
    · omega
  exact finite ⟨p,hp'⟩ hp ⟨k,hk''⟩ hk' hu hn

theorem OMA.solution : type_of% @OMA.S_oeis_a108348_c2.main := by
  refine ⟨?_,linear⟩
  intro n hl hu
  constructor
  · rintro ⟨p,q,k,j,hp,hq,he,hf,hne⟩
    by_cases hn : n = 31
    · exact hn
    exfalso
    apply hne
    by_cases hk : k = 1
    · subst k
      exact linear p q j hp hq (he.trans hf.symm)
    by_cases hj : j = 1
    · subst j
      exact (linear q p k hq hp (hf.trans he.symm)).symm
    exact (recover p k n hp he hl hu hk hn).symm.trans (recover q j n hq hf hl hu hj hn)
  · rintro rfl
    exact ⟨2,5,4,2,by decide,by decide,rfl,rfl,by decide⟩
