import OMAStatements.S_mo_43925_c2
import Mathlib

namespace MO43925C2

open OMA.S_mo_43925_c2

variable {l : ℕ} {F : Type} [Field F]

/-- Step 1 of Monsky's proof: `b 2 = 0` forces `b 1 = 0`. -/
lemma step1 (hl : Odd l) (b : ZMod l → F) (h0 : b 0 = 1) (hq : ∀ i j, Quintic b i j)
    (h2 : b 2 = 0) : b 1 = 0 := by
  by_contra h1
  have hex : ∃ r : ℕ, Odd r ∧ b (2 * (r : ZMod l)) ≠ 0 :=
    ⟨l, hl, by rw [ZMod.natCast_self, mul_zero, h0]; exact one_ne_zero⟩
  classical
  let r := Nat.find hex
  have hr : Odd r ∧ b (2 * (r : ZMod l)) ≠ 0 := Nat.find_spec hex
  have hmin : ∀ r' < r, ¬ (Odd r' ∧ b (2 * (r' : ZMod l)) ≠ 0) := fun r' h => Nat.find_min hex h
  obtain ⟨k, hk⟩ := hr.1
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      apply hr.2
      rw [hk, h]
      simpa using h2
    · exact h
  have hq' := hq (r : ZMod l) 1
  unfold Quintic at hq'
  rw [show (2 : ZMod l) * 1 = 2 by ring, h2] at hq'
  have hprod : b ((r : ZMod l) + 1) * b ((r : ZMod l) - 1) ≠ 0 := by
    intro hz
    rw [hz] at hq'
    have : b (2 * (r : ZMod l)) * b 1 ^ 4 = 0 := by linear_combination hq'
    rcases mul_eq_zero.1 this with h | h
    · exact hr.2 h
    · exact h1 (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h)
  have hp1 : b (2 * ((k + 1 : ℕ) : ZMod l)) ≠ 0 := by
    have e : (r : ZMod l) + 1 = 2 * ((k + 1 : ℕ) : ZMod l) := by rw [hk]; push_cast; ring
    rw [← e]; exact left_ne_zero_of_mul hprod
  have hp2 : b (2 * ((k : ℕ) : ZMod l)) ≠ 0 := by
    have e : (r : ZMod l) - 1 = 2 * ((k : ℕ) : ZMod l) := by rw [hk]; push_cast; ring
    rw [← e]; exact right_ne_zero_of_mul hprod
  rcases Nat.even_or_odd k with he | ho
  · exact hmin (k + 1) (by omega) ⟨he.add_one, hp1⟩
  · exact hmin k (by omega) ⟨ho, hp2⟩

/-- Step 2: `a (2 s) = 0` forces `a s = 0`. -/
lemma step2 (hl : Odd l) (a : ZMod l → F) (h0 : a 0 = 1) (hq : ∀ i j, Quintic a i j)
    (s : ZMod l) (h2 : a (2 * s) = 0) : a s = 0 := by
  have hb := step1 hl (fun i => a (s * i)) (by simpa using h0) (by
    intro i j
    have := hq (s * i) (s * j)
    unfold Quintic at this ⊢
    simp only
    rw [show s * (2 * i) = 2 * (s * i) by ring, show s * (2 * j) = 2 * (s * j) by ring,
      show s * (i + j) = s * i + s * j by ring, show s * (i - j) = s * i - s * j by ring]
    exact this) (by simpa [mul_comm] using h2)
  simpa using hb

/-- A half of `2` in `ZMod l` for odd `l`. -/
lemma half (hl : Odd l) : ∃ h : ZMod l, 2 * h = 1 := by
  obtain ⟨k, hk⟩ := hl
  refine ⟨((k + 1 : ℕ) : ZMod l), ?_⟩
  have : (2 * (k + 1) : ℕ) = l + 1 := by omega
  have e : (2 : ZMod l) * ((k + 1 : ℕ) : ZMod l) = ((2 * (k + 1) : ℕ) : ZMod l) := by push_cast; ring
  rw [e, this]; push_cast; simp

/-- Step 3: closure under addition. -/
lemma step3 (hl : Odd l) (a : ZMod l → F) (h0 : a 0 = 1) (hq : ∀ i j, Quintic a i j)
    (r s : ZMod l) (hr : a r ≠ 0) (hs : a s ≠ 0) : a (r + s) ≠ 0 := by
  intro hrs
  obtain ⟨h, hh⟩ := half hl
  set i := h * (r + s) with hi
  set j := h * (r - s) with hj
  have e2i : 2 * i = r + s := by rw [hi, ← mul_assoc, hh, one_mul]
  have e2j : 2 * j = r - s := by rw [hj, ← mul_assoc, hh, one_mul]
  have eij : i + j = r := by
    have : i + j = (2 * h) * r := by rw [hi, hj]; ring
    rw [this, hh, one_mul]
  have eimj : i - j = s := by
    have : i - j = (2 * h) * s := by rw [hi, hj]; ring
    rw [this, hh, one_mul]
  have hai : a i = 0 := step2 hl a h0 hq i (by rw [e2i]; exact hrs)
  have hq' := hq i j
  unfold Quintic at hq'
  rw [e2i, eij, eimj, hrs, hai] at hq'
  have : (a r * a s) ^ 2 = 0 := by linear_combination hq'
  exact mul_ne_zero hr hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

end MO43925C2

theorem OMA.solution : type_of% @OMA.S_mo_43925_c2.main := by
  intro l _ hl F _ a h0 hq
  refine ⟨fun r s hr hs => MO43925C2.step3 hl a h0 hq r s hr hs, ?_⟩
  intro hp ha1 n hn
  have : Fact l.Prime := ⟨hp⟩
  by_contra hne
  have hmul : ∀ k : ℕ, a (((k + 1 : ℕ) : ZMod l) * n) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hne
    | succ k ih =>
      have e : (((k + 1 + 1 : ℕ) : ZMod l) * n) = ((k + 1 : ℕ) : ZMod l) * n + n := by
        push_cast; ring
      rw [e]
      exact MO43925C2.step3 hl a h0 hq _ _ ih hne
  have hv : (n⁻¹).val ≠ 0 := by
    intro hv
    rw [ZMod.val_eq_zero, inv_eq_zero] at hv
    exact hn hv
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv
  have := hmul k
  rw [← Nat.succ_eq_add_one, ← hk, ZMod.natCast_zmod_val, inv_mul_cancel₀ hn] at this
  exact this ha1
