import OMAStatements.S_mo_402619
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_402619.Proof

open OMA.S_mo_402619

private lemma ratC_eq {x y : RatC} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

-- Helper: RatC ring-like simplification via components
private lemma ratC_add_re (x y : RatC) : (ratCAdd x y).re = x.re + y.re := rfl
private lemma ratC_add_im (x y : RatC) : (ratCAdd x y).im = x.im + y.im := rfl
private lemma ratC_sub_re (x y : RatC) : (ratCSub x y).re = x.re - y.re := rfl
private lemma ratC_sub_im (x y : RatC) : (ratCSub x y).im = x.im - y.im := rfl
private lemma ratC_mul_re (x y : RatC) : (ratCMul x y).re = x.re * y.re - x.im * y.im := rfl
private lemma ratC_mul_im (x y : RatC) : (ratCMul x y).im = x.re * y.im + x.im * y.re := rfl

-- =========================================================================
-- Part 1: sl2 and su(2) commutation relations
-- =========================================================================

private lemma bracket_H_E (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (sl2H m) (sl2E m) v = vecSmul (ratCOfInt 2) (sl2E m v) := by
  funext k
  unfold opBracket vecSub vecSmul sl2H sl2E sl2Weight ratCOfInt
  split_ifs with h
  · apply ratC_eq <;> simp [ratCSub, ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCSub, ratCMul]

private lemma bracket_H_F (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (sl2H m) (sl2F m) v = vecSmul (ratCOfInt (-2)) (sl2F m v) := by
  funext k
  unfold opBracket vecSub vecSmul sl2H sl2F sl2Weight ratCOfInt
  split_ifs with h
  · have h1 : ((k.val - 1 : Nat) : Rat) = (k.val : Rat) - 1 := by
      have : (k.val - 1 : Nat) + 1 = k.val := Nat.sub_add_cancel h
      have hq : ((k.val - 1 : Nat) : Rat) + 1 = (k.val : Rat) := by exact_mod_cast this
      linarith
    apply ratC_eq <;> simp [ratCSub, ratCMul, h1] <;> ring
  · apply ratC_eq <;> simp [ratCSub, ratCMul]

private lemma bracket_E_F (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (sl2E m) (sl2F m) v = sl2H m v := by
  funext k
  unfold opBracket vecSub sl2E sl2F sl2H sl2Weight ratCOfInt
  by_cases hlt : k.val < m
  · by_cases hpos : 0 < k.val
    · have h1 : ((m - (k.val + 1) : Nat) : Rat) = (m : Rat) - (k.val : Rat) - 1 := by
        have : m - (k.val + 1) + (k.val + 1) = m := by omega
        have hq : ((m - (k.val + 1) : Nat) : Rat) + ((k.val + 1 : Nat) : Rat) = (m : Rat) := by exact_mod_cast this
        push_cast at hq; linarith
      have h2 : ((m - k.val : Nat) : Rat) = (m : Rat) - (k.val : Rat) := by
        have : m - k.val + k.val = m := Nat.sub_add_cancel (Nat.le_of_lt hlt)
        have hq : ((m - k.val : Nat) : Rat) + (k.val : Rat) = (m : Rat) := by exact_mod_cast this
        linarith
      have h3 : ((k.val - 1 : Nat) : Rat) = (k.val : Rat) - 1 := by
        have : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hpos
        have hq : ((k.val - 1 : Nat) : Rat) + 1 = (k.val : Rat) := by exact_mod_cast this
        linarith
      have hk1 : (⟨k.val + 1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.succ_pos k.val) Nat.zero_lt_one) (Nat.succ_lt_succ hlt)⟩ : Fin (m + 1)) = k := by
        ext; simp
      have hk2 : (⟨k.val - 1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) (Nat.le_of_lt hlt))⟩ : Fin (m + 1)) = k := by
        ext; simp; omega
      have hkm : k.val - 1 < m := by omega
      simp only [hlt, ↓reduceDIte, hpos, Nat.succ_pos, hkm, hk1, hk2]
      apply ratC_eq <;> simp [ratCSub, ratCMul, h1, h2, h3] <;> ring
    · have hk0 : k.val = 0 := by omega
      have hm1 : ((m - 1 : Nat) : Rat) = (m : Rat) - 1 := by
        have : m - 1 + 1 = m := by omega
        have hq : ((m - 1 : Nat) : Rat) + 1 = (m : Rat) := by exact_mod_cast this
        linarith
      have hk1 : (⟨k.val + 1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.succ_pos k.val) Nat.zero_lt_one) (Nat.succ_lt_succ hlt)⟩ : Fin (m + 1)) = k := by
        ext; simp
      simp only [hlt, ↓reduceDIte, hpos, Nat.succ_pos, hk1]
      apply ratC_eq <;> simp [ratCSub, ratCMul, hk0, hm1]
  · by_cases hpos : 0 < k.val
    · have hkm_eq : k.val = m := by omega
      have hm1 : ((m - 1 : Nat) : Rat) = (m : Rat) - 1 := by
        have : m - 1 + 1 = m := by omega
        have hq : ((m - 1 : Nat) : Rat) + 1 = (m : Rat) := by exact_mod_cast this
        linarith
      have hkm : k.val - 1 < m := by omega
      have hk2 : (⟨k.val - 1 + 1, Nat.succ_lt_succ hkm⟩ : Fin (m + 1)) = k := by
        ext; simp; omega
      simp only [hlt, ↓reduceDIte, hpos, hkm, hk2]
      apply ratC_eq <;> simp [ratCSub, ratCMul, hkm_eq, hm1] <;> ring
    · have hk0 : k.val = 0 := by omega
      have hm0 : m = 0 := by omega
      simp only [hlt, ↓reduceDIte, hpos]
      apply ratC_eq <;> simp [ratCSub, ratCMul, hk0, hm0]

-- Linearity of sl2H, sl2E, sl2F
private lemma sl2H_add (m : Nat) (u v : Fin (m + 1) → RatC) :
    sl2H m (vecAdd u v) = vecAdd (sl2H m u) (sl2H m v) := by
  funext k; apply ratC_eq <;> simp [sl2H, vecAdd, ratCAdd, ratCMul] <;> ring

private lemma sl2H_sub (m : Nat) (u v : Fin (m + 1) → RatC) :
    sl2H m (vecSub u v) = vecSub (sl2H m u) (sl2H m v) := by
  funext k; apply ratC_eq <;> simp [sl2H, vecSub, ratCSub, ratCMul] <;> ring

private lemma sl2H_smul (m : Nat) (c : RatC) (v : Fin (m + 1) → RatC) :
    sl2H m (vecSmul c v) = vecSmul c (sl2H m v) := by
  funext k; apply ratC_eq <;> simp [sl2H, vecSmul, ratCMul] <;> ring

private lemma sl2E_add (m : Nat) (u v : Fin (m + 1) → RatC) :
    sl2E m (vecAdd u v) = vecAdd (sl2E m u) (sl2E m v) := by
  funext k; unfold sl2E vecAdd; by_cases h : k.val < m <;> simp only [h, ↓reduceDIte]
  · apply ratC_eq <;> simp [ratCAdd, ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCAdd, ratCOfInt]

private lemma sl2E_sub (m : Nat) (u v : Fin (m + 1) → RatC) :
    sl2E m (vecSub u v) = vecSub (sl2E m u) (sl2E m v) := by
  funext k; unfold sl2E vecSub; by_cases h : k.val < m <;> simp only [h, ↓reduceDIte]
  · apply ratC_eq <;> simp [ratCSub, ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCSub, ratCOfInt]

private lemma sl2E_smul (m : Nat) (c : RatC) (v : Fin (m + 1) → RatC) :
    sl2E m (vecSmul c v) = vecSmul c (sl2E m v) := by
  funext k; unfold sl2E vecSmul; by_cases h : k.val < m <;> simp only [h, ↓reduceDIte]
  · apply ratC_eq <;> simp [ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCMul, ratCOfInt]

private lemma sl2F_add (m : Nat) (u v : Fin (m + 1) → RatC) :
    sl2F m (vecAdd u v) = vecAdd (sl2F m u) (sl2F m v) := by
  funext k; unfold sl2F vecAdd; by_cases h : 0 < k.val <;> simp only [h, ↓reduceDIte]
  · apply ratC_eq <;> simp [ratCAdd, ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCAdd, ratCOfInt]

private lemma sl2F_sub (m : Nat) (u v : Fin (m + 1) → RatC) :
    sl2F m (vecSub u v) = vecSub (sl2F m u) (sl2F m v) := by
  funext k; unfold sl2F vecSub; by_cases h : 0 < k.val <;> simp only [h, ↓reduceDIte]
  · apply ratC_eq <;> simp [ratCSub, ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCSub, ratCOfInt]

private lemma sl2F_smul (m : Nat) (c : RatC) (v : Fin (m + 1) → RatC) :
    sl2F m (vecSmul c v) = vecSmul c (sl2F m v) := by
  funext k; unfold sl2F vecSmul; by_cases h : 0 < k.val <;> simp only [h, ↓reduceDIte]
  · apply ratC_eq <;> simp [ratCMul] <;> ring
  · apply ratC_eq <;> simp [ratCMul, ratCOfInt]

private lemma bracket_X1_X2 (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (su2X1 m) (su2X2 m) v = vecSmul (ratCOfInt 2) (su2X3 m v) := by
  have hEF := bracket_E_F m v
  funext k
  have hEFk := congrArg (fun f => f k) hEF
  unfold opBracket su2X1 su2X2 su2X3 at *
  rw [sl2E_sub, sl2F_sub, sl2F_smul, sl2E_smul, sl2F_add, sl2E_add]
  have hre := congrArg RatC.re hEFk
  have him := congrArg RatC.im hEFk
  simp only [vecSub, ratCSub] at hre him
  apply ratC_eq <;> simp [vecAdd, vecSub, vecSmul, ratCAdd, ratCSub, ratCMul, ratCI, ratCOfInt] <;> linarith

private lemma bracket_X2_X3 (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (su2X2 m) (su2X3 m) v = vecSmul (ratCOfInt 2) (su2X1 m v) := by
  have hHE := congrArg (fun f => f) (bracket_H_E m v)
  have hHF := congrArg (fun f => f) (bracket_H_F m v)
  funext k
  have hHEk := congrArg (fun f => f k) hHE
  have hHFk := congrArg (fun f => f k) hHF
  unfold opBracket su2X1 su2X2 su2X3 at *
  rw [sl2F_smul, sl2E_smul, sl2H_sub]
  have hreE := congrArg RatC.re hHEk; have himE := congrArg RatC.im hHEk
  have hreF := congrArg RatC.re hHFk; have himF := congrArg RatC.im hHFk
  simp only [vecSub, vecSmul, ratCSub, ratCMul, ratCOfInt, Int.cast_ofNat, Int.cast_neg] at hreE himE hreF himF
  apply ratC_eq <;> simp [vecAdd, vecSub, vecSmul, ratCAdd, ratCSub, ratCMul, ratCI, ratCOfInt] <;> linarith

private lemma bracket_X3_X1 (m : Nat) (v : Fin (m + 1) → RatC) :
    opBracket (su2X3 m) (su2X1 m) v = vecSmul (ratCOfInt 2) (su2X2 m v) := by
  have hHE := bracket_H_E m v
  have hHF := bracket_H_F m v
  funext k
  have hHEk := congrArg (fun f => f k) hHE
  have hHFk := congrArg (fun f => f k) hHF
  unfold opBracket su2X1 su2X2 su2X3 at *
  rw [sl2H_smul, sl2H_add, sl2E_smul, sl2F_smul]
  have hreE := congrArg RatC.re hHEk; have himE := congrArg RatC.im hHEk
  have hreF := congrArg RatC.re hHFk; have himF := congrArg RatC.im hHFk
  simp only [vecSub, vecSmul, ratCSub, ratCMul, ratCOfInt, Int.cast_ofNat, Int.cast_neg] at hreE himE hreF himF
  apply ratC_eq <;> simp [vecAdd, vecSub, vecSmul, ratCAdd, ratCSub, ratCMul, ratCI, ratCOfInt] <;> linarith

-- =========================================================================
-- Part 2: Real and Quaternionic structures
-- =========================================================================

private lemma splitConj_H (m : Nat) (v : Fin (m + 1) → RatC) :
    splitConj m (sl2H m v) = sl2H m (splitConj m v) := by
  funext k; apply ratC_eq <;> simp [splitConj, sl2H, ratCConj, ratCMul, ratCOfInt]

private lemma splitConj_E (m : Nat) (v : Fin (m + 1) → RatC) :
    splitConj m (sl2E m v) = sl2E m (splitConj m v) := by
  funext k; unfold splitConj sl2E; split_ifs
  · apply ratC_eq <;> simp [ratCConj, ratCMul, ratCOfInt]
  · apply ratC_eq <;> simp [ratCConj, ratCOfInt]

private lemma splitConj_F (m : Nat) (v : Fin (m + 1) → RatC) :
    splitConj m (sl2F m v) = sl2F m (splitConj m v) := by
  funext k; unfold splitConj sl2F; split_ifs
  · apply ratC_eq <;> simp [ratCConj, ratCMul, ratCOfInt]
  · apply ratC_eq <;> simp [ratCConj, ratCOfInt]

private lemma splitConj_invol (m : Nat) (v : Fin (m + 1) → RatC) :
    splitConj m (splitConj m v) = v := by
  funext k; apply ratC_eq <;> simp [splitConj, ratCConj]

private lemma su2Struct_E_F (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (sl2E m v) = vecSmul (ratCOfInt (-1)) (sl2F m (su2Struct m v)) := by
  funext k
  unfold su2Struct sl2E sl2F vecSmul
  by_cases hpos : 0 < k.val
  · have hlt : m - k.val < m := by omega
    have hidx : (⟨m - k.val + 1, Nat.succ_lt_succ hlt⟩ : Fin (m + 1)) =
        ⟨m - (k.val - 1), Nat.lt_succ_of_le (Nat.sub_le m (k.val - 1))⟩ := by
      ext; simp; omega
    have hpar : (k.val - 1) % 2 = 0 ↔ k.val % 2 ≠ 0 := by omega
    simp only [hlt, ↓reduceDIte, hpos, hidx]
    by_cases hp : k.val % 2 = 0
    · have hp1 : ¬((k.val - 1) % 2 = 0) := by omega
      simp only [hp, ↓reduceIte, hp1]
      apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt] <;> ring
    · have hp1 : (k.val - 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp1]
      apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt] <;> ring
  · have hlt : ¬(m - k.val < m) := by omega
    simp only [hlt, ↓reduceDIte, hpos]
    apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt]

private lemma su2Struct_F_E (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (sl2F m v) = vecSmul (ratCOfInt (-1)) (sl2E m (su2Struct m v)) := by
  funext k
  unfold su2Struct sl2E sl2F vecSmul
  by_cases hlt : k.val < m
  · have hpos : 0 < m - k.val := by omega
    have hidx : (⟨m - k.val - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.zero_lt_one) (Nat.lt_succ_of_le (Nat.sub_le m k.val))⟩ : Fin (m + 1)) =
        ⟨m - (k.val + 1), Nat.lt_succ_of_le (Nat.sub_le m (k.val + 1))⟩ := by
      ext; simp; omega
    have hcoeff : ((m - (m - k.val) + 1 : Nat) : Int) = ((k.val + 1 : Nat) : Int) := by omega
    simp only [hpos, ↓reduceDIte, hlt, hidx, hcoeff]
    by_cases hp : k.val % 2 = 0
    · have hp1 : ¬((k.val + 1) % 2 = 0) := by omega
      simp only [hp, ↓reduceIte, hp1]
      apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt] <;> ring
    · have hp1 : (k.val + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp1]
      apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt] <;> ring
  · have hpos : ¬(0 < m - k.val) := by omega
    simp only [hpos, ↓reduceDIte, hlt]
    apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt]

private lemma su2Struct_H (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (sl2H m v) = vecSmul (ratCOfInt (-1)) (sl2H m (su2Struct m v)) := by
  funext k
  unfold su2Struct sl2H sl2Weight vecSmul
  have hw : (m : Int) - 2 * ((m - k.val : Nat) : Int) = -((m : Int) - 2 * (k.val : Int)) := by omega
  simp only [hw]
  by_cases hp : k.val % 2 = 0 <;> (simp only [hp, ↓reduceIte]; apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt] <;> ring)

private lemma su2Struct_add (m : Nat) (u v : Fin (m + 1) → RatC) :
    su2Struct m (vecAdd u v) = vecAdd (su2Struct m u) (su2Struct m v) := by
  funext k; unfold su2Struct vecAdd
  by_cases hp : k.val % 2 = 0 <;> (simp only [hp, ↓reduceIte]; apply ratC_eq <;> simp [ratCAdd, ratCMul, ratCConj, ratCOfInt] <;> ring)

private lemma su2Struct_sub (m : Nat) (u v : Fin (m + 1) → RatC) :
    su2Struct m (vecSub u v) = vecSub (su2Struct m u) (su2Struct m v) := by
  funext k; unfold su2Struct vecSub
  by_cases hp : k.val % 2 = 0 <;> (simp only [hp, ↓reduceIte]; apply ratC_eq <;> simp [ratCSub, ratCMul, ratCConj, ratCOfInt] <;> ring)

private lemma su2Struct_smul_I (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (vecSmul ratCI v) = vecSmul (ratCOfInt (-1)) (vecSmul ratCI (su2Struct m v)) := by
  funext k; unfold su2Struct vecSmul
  by_cases hp : k.val % 2 = 0 <;> (simp only [hp, ↓reduceIte]; apply ratC_eq <;> simp [ratCMul, ratCConj, ratCI, ratCOfInt] <;> ring)

private lemma su2Struct_X1 (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (su2X1 m v) = su2X1 m (su2Struct m v) := by
  unfold su2X1
  rw [su2Struct_smul_I, su2Struct_add, su2Struct_E_F, su2Struct_F_E]
  funext k
  apply ratC_eq <;> simp [vecAdd, vecSmul, ratCAdd, ratCMul, ratCI, ratCOfInt] <;> ring

private lemma su2Struct_X2 (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (su2X2 m v) = su2X2 m (su2Struct m v) := by
  unfold su2X2
  rw [su2Struct_sub, su2Struct_F_E, su2Struct_E_F]
  funext k
  apply ratC_eq <;> simp [vecSub, vecSmul, ratCSub, ratCMul, ratCOfInt] <;> ring

private lemma su2Struct_X3 (m : Nat) (v : Fin (m + 1) → RatC) :
    su2Struct m (su2X3 m v) = su2X3 m (su2Struct m v) := by
  unfold su2X3
  rw [su2Struct_smul_I, su2Struct_H]
  funext k
  apply ratC_eq <;> simp [vecSmul, ratCMul, ratCI, ratCOfInt] <;> ring

private lemma su2Struct_even (r : Nat) (v : Fin (2 * r + 1) → RatC) :
    su2Struct (2 * r) (su2Struct (2 * r) v) = v := by
  funext k
  unfold su2Struct
  have hidx : (⟨2 * r - (2 * r - k.val), Nat.lt_succ_of_le (Nat.sub_le (2 * r) (2 * r - k.val))⟩ : Fin (2 * r + 1)) = k := by
    ext; simp; omega
  simp only [hidx]
  by_cases hp : k.val % 2 = 0
  · have hp2 : (2 * r - k.val) % 2 = 0 := by omega
    simp only [hp, hp2, ↓reduceIte]
    apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt]
  · have hp2 : ¬((2 * r - k.val) % 2 = 0) := by omega
    simp only [hp, hp2, ↓reduceIte]
    apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt]

private lemma su2Struct_odd (r : Nat) (v : Fin (2 * r + 1 + 1) → RatC) :
    su2Struct (2 * r + 1) (su2Struct (2 * r + 1) v) = vecSmul (ratCOfInt (-1)) v := by
  funext k
  unfold su2Struct vecSmul
  have hidx : (⟨2 * r + 1 - (2 * r + 1 - k.val), Nat.lt_succ_of_le (Nat.sub_le (2 * r + 1) (2 * r + 1 - k.val))⟩ : Fin (2 * r + 1 + 1)) = k := by
    ext; simp; omega
  simp only [hidx]
  by_cases hp : k.val % 2 = 0
  · have hp2 : ¬((2 * r + 1 - k.val) % 2 = 0) := by omega
    simp only [hp, hp2, ↓reduceIte]
    apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt]
  · have hp2 : (2 * r + 1 - k.val) % 2 = 0 := by omega
    simp only [hp, hp2, ↓reduceIte]
    apply ratC_eq <;> simp [ratCMul, ratCConj, ratCOfInt]

private lemma su2Struct_odd_no_fixed (r : Nat) (v : Fin (2 * r + 1 + 1) → RatC)
    (h : su2Struct (2 * r + 1) v = v) :
    ∀ k : Fin (2 * r + 1 + 1), v k = ratCOfInt 0 := by
  have hsq := su2Struct_odd r v
  rw [h, h] at hsq
  intro k
  have hk := congrArg (fun f => f k) hsq
  have hre := congrArg RatC.re hk
  have him := congrArg RatC.im hk
  simp only [vecSmul, ratCMul, ratCOfInt, Int.cast_neg, Int.cast_one] at hre him
  apply ratC_eq <;> simp [ratCOfInt] <;> linarith

-- =========================================================================
-- Part 3: Real Weyl Character Formulas
-- =========================================================================

private lemma finCount_zero_of_all_false : ∀ {n : Nat} (p : Fin n → Bool),
    (∀ i, p i = false) → finCount p = 0
  | 0, _, _ => rfl
  | n + 1, p, h => by
    simp only [finCount, finCount_zero_of_all_false _ (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]
    rfl

private lemma finCount_eq_one_of_unique : ∀ {n : Nat} (p : Fin n → Bool) (i0 : Fin n),
    p i0 = true → (∀ i, i ≠ i0 → p i = false) → finCount p = 1
  | 0, _, i0, _, _ => Fin.elim0 i0
  | n + 1, p, i0, h0, hne => by
    unfold finCount
    by_cases hi : i0.val = n
    · have hi0 : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      subst hi0
      rw [finCount_zero_of_all_false _ (fun i => hne i.castSucc (by intro h; have := congrArg Fin.val h; simp at this; omega))]
      simp [h0]
    · have hlt : i0.val < n := by omega
      let i0' : Fin n := ⟨i0.val, hlt⟩
      have hcast : i0'.castSucc = i0 := Fin.ext rfl
      have hlast : p ⟨n, Nat.lt_succ_self n⟩ = false := hne _ (by intro h; have := congrArg Fin.val h; simp at this; omega)
      rw [finCount_eq_one_of_unique (fun i : Fin n => p i.castSucc) i0' (by rw [hcast]; exact h0)
        (fun i hne' => hne i.castSucc (fun h => hne' (Fin.ext (by have := congrArg Fin.val h; simpa [i0'] using this))))]
      simp [hlast]

private lemma weightMult_eq (m : Nat) (k : Int) :
    weightMult m k = if -(m : Int) ≤ k ∧ k ≤ (m : Int) ∧ (m - k) % 2 = 0 then 1 else 0 := by
  unfold weightMult
  split_ifs with h
  · rcases h with ⟨h1, h2, h3⟩
    have hj_nat : ((m : Int) - k) / 2 ≥ 0 := by omega
    let jval : Nat := (((m : Int) - k) / 2).toNat
    have hj_lt : jval < m + 1 := by omega
    let j0 : Fin (m + 1) := ⟨jval, hj_lt⟩
    have hval : finCount (fun j : Fin (m + 1) => decide (sl2Weight m j = k)) = 1 :=
      finCount_eq_one_of_unique _ j0
        (by simp [sl2Weight, j0, jval]; omega)
        (fun j hne => by
          rw [decide_eq_false_iff_not]
          simp only [sl2Weight]
          intro heq
          apply hne; ext; simp [j0, jval]; omega)
    rw [hval]; rfl
  · have hval : finCount (fun j : Fin (m + 1) => decide (sl2Weight m j = k)) = 0 :=
      finCount_zero_of_all_false _ (fun j => by
        rw [decide_eq_false_iff_not]
        simp only [sl2Weight]
        intro heq; apply h; omega)
    rw [hval]; rfl

private lemma weightMult_symm (m : Nat) (k : Int) : weightMult m (-k) = weightMult m k := by
  rw [weightMult_eq, weightMult_eq]
  split_ifs with h1 h2
  · rfl
  · exfalso; apply h2; omega
  · exfalso; apply h1; omega
  · rfl

private lemma finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSumInt, finSumInt_add]
    ring

private lemma finSumInt_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSumInt (fun i => c * f i) = c * finSumInt f
  | 0, _, _ => by simp [finSumInt]
  | n + 1, c, f => by
    simp only [finSumInt, finSumInt_mul_left]
    ring

private lemma finSumInt_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSumInt (fun i => f i * c) = finSumInt f * c
  | 0, _, _ => by simp [finSumInt]
  | n + 1, f, c => by
    simp only [finSumInt, finSumInt_mul_right]
    ring

private lemma finSumInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [finSumInt, finSumInt_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private lemma finSumInt_succ_left : ∀ {n : Nat} (f : Fin (n + 1) → Int),
    finSumInt f = f 0 + finSumInt (fun i : Fin n => f i.succ)
  | 0, f => by simp [finSumInt]
  | n + 1, f => by
    unfold finSumInt
    rw [finSumInt_succ_left (fun i : Fin (n + 1) => f i.castSucc)]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [h0]
    have hcast : (fun i : Fin n => f i.succ.castSucc) = (fun i : Fin n => f i.castSucc.succ) := rfl
    have hlast : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ := rfl
    rw [hcast, hlast]
    unfold finSumInt
    ring

private lemma evalOne_succ (B : Nat) (f : Int → Int) :
    evalOne (B + 1) f = f (-((B : Int) + 1)) + evalOne B f + f ((B : Int) + 1) := by
  unfold evalOne
  have h1 : 2 * (B + 1) + 1 = (2 * B + 1) + 1 + 1 := by omega
  -- Directly expand the last and first terms of Fin (2 * B + 3)
  show finSumInt (fun j : Fin ((2 * B + 1) + 1 + 1) => f ((j.val : Int) - ((B + 1 : Nat) : Int))) = _
  rw [finSumInt]
  rw [finSumInt_succ_left]
  have hfirst : f (((0 : Fin ((2 * B + 1) + 1)).castSucc.val : Int) - ((B + 1 : Nat) : Int)) = f (-((B : Int) + 1)) := by
    simp
  have hlast : f (((⟨(2 * B + 1) + 1, Nat.lt_succ_self _⟩ : Fin ((2 * B + 1) + 1 + 1)).val : Int) - ((B + 1 : Nat) : Int)) = f ((B : Int) + 1) := by
    congr 1; simp; omega
  rw [hfirst, hlast]
  have hmid : finSumInt (fun i : Fin (2 * B + 1) => f ((i.succ.castSucc.val : Int) - ((B + 1 : Nat) : Int))) =
      finSumInt (fun j : Fin (2 * B + 1) => f ((j.val : Int) - (B : Int))) := by
    refine finSumInt_congr fun i => ?_
    congr 1; simp
  rw [hmid]

private lemma finSumInt_one (f : Fin 1 → Int) : finSumInt f = f 0 := by
  simp [finSumInt]

private lemma finSumInt_three (f : Fin 3 → Int) : finSumInt f = f 0 + f 1 + f 2 := by
  simp [finSumInt]

private lemma evalOne_weightMult_self : ∀ m : Nat, evalOne m (weightMult m) = (m : Int) + 1
  | 0 => by
    unfold evalOne
    rw [finSumInt_one]
    simp [weightMult_eq]
  | 1 => by
    unfold evalOne
    rw [finSumInt_three]
    simp [weightMult_eq]
  | m + 2 => by
    rw [evalOne_succ, evalOne_succ]
    have h1 : weightMult (m + 2) (-(((m + 1 : Nat) : Int) + 1)) = 1 := by rw [weightMult_eq]; split_ifs <;> omega
    have h2 : weightMult (m + 2) (((m + 1 : Nat) : Int) + 1) = 1 := by rw [weightMult_eq]; split_ifs <;> omega
    have h3 : weightMult (m + 2) (-((m : Int) + 1)) = 0 := by rw [weightMult_eq]; split_ifs <;> omega
    have h4 : weightMult (m + 2) ((m : Int) + 1) = 0 := by rw [weightMult_eq]; split_ifs <;> omega
    have hmid : evalOne m (weightMult (m + 2)) = evalOne m (weightMult m) := by
      unfold evalOne
      refine finSumInt_congr fun j => ?_
      rw [weightMult_eq, weightMult_eq]
      split_ifs <;> omega
    rw [h1, h2, h3, h4, hmid, evalOne_weightMult_self m]
    omega

private lemma evalOne_weightMult_ge' (m : Nat) : ∀ B : Nat, m ≤ B → evalOne B (weightMult m) = (m : Int) + 1 := by
  intro B hB
  induction B with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact evalOne_weightMult_self 0
  | succ B ih =>
    by_cases hle : m ≤ B
    · rw [evalOne_succ, ih hle]
      have h1 : weightMult m (-((B : Int) + 1)) = 0 := by rw [weightMult_eq]; split_ifs <;> omega
      have h2 : weightMult m ((B : Int) + 1) = 0 := by rw [weightMult_eq]; split_ifs <;> omega
      rw [h1, h2]; ring
    · have hm : m = B + 1 := by omega
      subst hm; exact evalOne_weightMult_self (B + 1)

private lemma laurentMul_one_weylDenom (f : Int → Int) (k : Int) :
    laurentMul 1 weylDenom f k = f (k - 1) - f (k + 1) := by
  unfold laurentMul
  rw [finSumInt_three]
  simp [weylDenom]
  ring

private lemma weyl_char_formula (m : Nat) (k : Int) :
    laurentMul 1 weylDenom (weightMult m) k = weylNum m k := by
  rw [laurentMul_one_weylDenom, weightMult_eq, weightMult_eq, weylNum]
  split_ifs <;> omega

private lemma evalOne_selfConj_real (m : Nat) :
    evalOne m (selfConjRealChar .realType m) = (m : Int) + 1 :=
  evalOne_weightMult_self m

private lemma laurentMul_selfConj_real (m : Nat) (k : Int) :
    laurentMul 1 weylDenom (selfConjRealChar .realType m) k = weylNum m k :=
  weyl_char_formula m k

private lemma evalOne_selfConj_quat (m : Nat) :
    evalOne m (selfConjRealChar .quaternionicType m) = 2 * ((m : Int) + 1) := by
  unfold evalOne selfConjRealChar
  rw [finSumInt_mul_left]
  exact congrArg (2 * ·) (evalOne_weightMult_self m)

private lemma laurentMul_selfConj_quat (m : Nat) (k : Int) :
    laurentMul 1 weylDenom (selfConjRealChar .quaternionicType m) k = 2 * weylNum m k := by
  rw [laurentMul_one_weylDenom]
  unfold selfConjRealChar
  have h := weyl_char_formula m k
  rw [laurentMul_one_weylDenom] at h
  linarith

private lemma complexPairChar_symm (a b : Nat) (k1 k2 : Int) :
    complexPairChar a b k1 k2 = complexPairChar a b k2 k1 := by
  unfold complexPairChar; ring

private lemma complexPairChar_distinct (a b : Nat) (hab : a ≠ b) :
    ∃ k1 k2 : Int, weightMult a k1 * weightMult b k2 ≠ weightMult b k1 * weightMult a k2 := by
  by_cases hlt : b < a
  · refine ⟨(a : Int), (b : Int), ?_⟩
    have ha : weightMult a (a : Int) = 1 := by rw [weightMult_eq]; split_ifs <;> omega
    have hb : weightMult b (b : Int) = 1 := by rw [weightMult_eq]; split_ifs <;> omega
    have hba : weightMult b (a : Int) = 0 := by rw [weightMult_eq]; split_ifs <;> omega
    rw [ha, hb, hba]; simp
  · have hlt' : a < b := by omega
    refine ⟨(b : Int), (a : Int), ?_⟩
    have ha : weightMult a (a : Int) = 1 := by rw [weightMult_eq]; split_ifs <;> omega
    have hb : weightMult b (b : Int) = 1 := by rw [weightMult_eq]; split_ifs <;> omega
    have hab0 : weightMult a (b : Int) = 0 := by rw [weightMult_eq]; split_ifs <;> omega
    rw [ha, hb, hab0]; simp

private lemma evalOne2D_prod (B : Nat) (f g : Int → Int) :
    evalOne2D B (fun k1 k2 => f k1 * g k2) = evalOne B f * evalOne B g := by
  unfold evalOne2D evalOne
  have h1 : ∀ j1 : Fin (2 * B + 1),
      finSumInt (fun j2 : Fin (2 * B + 1) => f ((j1.val : Int) - (B : Int)) * g ((j2.val : Int) - (B : Int))) =
      f ((j1.val : Int) - (B : Int)) * finSumInt (fun j2 : Fin (2 * B + 1) => g ((j2.val : Int) - (B : Int))) :=
    fun j1 => finSumInt_mul_left _ _
  rw [finSumInt_congr h1, finSumInt_mul_right]

private lemma evalOne2D_complexPairChar (a b : Nat) :
    evalOne2D (Nat.max a b) (complexPairChar a b) = 2 * (((a : Int) + 1) * ((b : Int) + 1)) := by
  unfold evalOne2D complexPairChar
  have h1 : ∀ j1 : Fin (2 * Nat.max a b + 1),
      finSumInt (fun j2 : Fin (2 * Nat.max a b + 1) =>
        weightMult a ((j1.val : Int) - (Nat.max a b : Int)) * weightMult b ((j2.val : Int) - (Nat.max a b : Int)) +
        weightMult b ((j1.val : Int) - (Nat.max a b : Int)) * weightMult a ((j2.val : Int) - (Nat.max a b : Int))) =
      finSumInt (fun j2 : Fin (2 * Nat.max a b + 1) =>
        weightMult a ((j1.val : Int) - (Nat.max a b : Int)) * weightMult b ((j2.val : Int) - (Nat.max a b : Int))) +
      finSumInt (fun j2 : Fin (2 * Nat.max a b + 1) =>
        weightMult b ((j1.val : Int) - (Nat.max a b : Int)) * weightMult a ((j2.val : Int) - (Nat.max a b : Int))) :=
    fun j1 => finSumInt_add _ _
  rw [finSumInt_congr h1, finSumInt_add]
  change evalOne2D (Nat.max a b) (fun k1 k2 => weightMult a k1 * weightMult b k2) +
      evalOne2D (Nat.max a b) (fun k1 k2 => weightMult b k1 * weightMult a k2) = _
  rw [evalOne2D_prod, evalOne2D_prod,
      evalOne_weightMult_ge' a (Nat.max a b) (Nat.le_max_left a b),
      evalOne_weightMult_ge' b (Nat.max a b) (Nat.le_max_right a b)]
  ring

private lemma laurentMul2D_complexPairChar (a b : Nat) (k1 k2 : Int) :
    laurentMul2D 1 weylDenom weylDenom (complexPairChar a b) k1 k2 =
    weylNum a k1 * weylNum b k2 + weylNum b k1 * weylNum a k2 := by
  have ha1 := weyl_char_formula a k1
  have hb2 := weyl_char_formula b k2
  have hb1 := weyl_char_formula b k1
  have ha2 := weyl_char_formula a k2
  rw [laurentMul_one_weylDenom] at ha1 hb2 hb1 ha2
  unfold laurentMul2D
  rw [finSumInt_three]
  simp only [finSumInt_three, weylDenom, complexPairChar]
  simp
  rw [← ha1, ← hb2, ← hb1, ← ha2]
  ring

end OMA.S_mo_402619.Proof

theorem OMA.solution : type_of% @OMA.S_mo_402619.main :=
  ⟨fun m v =>
    ⟨OMA.S_mo_402619.Proof.bracket_H_E m v,
     OMA.S_mo_402619.Proof.bracket_H_F m v,
     OMA.S_mo_402619.Proof.bracket_E_F m v,
     OMA.S_mo_402619.Proof.bracket_X1_X2 m v,
     OMA.S_mo_402619.Proof.bracket_X2_X3 m v,
     OMA.S_mo_402619.Proof.bracket_X3_X1 m v⟩,
   ⟨fun m v =>
      ⟨OMA.S_mo_402619.Proof.splitConj_H m v,
       OMA.S_mo_402619.Proof.splitConj_E m v,
       OMA.S_mo_402619.Proof.splitConj_F m v,
       OMA.S_mo_402619.Proof.splitConj_invol m v⟩,
    fun m v =>
      ⟨OMA.S_mo_402619.Proof.su2Struct_X1 m v,
       OMA.S_mo_402619.Proof.su2Struct_X2 m v,
       OMA.S_mo_402619.Proof.su2Struct_X3 m v⟩,
    OMA.S_mo_402619.Proof.su2Struct_even,
    fun r v =>
      ⟨OMA.S_mo_402619.Proof.su2Struct_odd r v,
       OMA.S_mo_402619.Proof.su2Struct_odd_no_fixed r v⟩⟩,
   ⟨fun m =>
      ⟨OMA.S_mo_402619.Proof.weightMult_symm m,
       OMA.S_mo_402619.Proof.evalOne_weightMult_self m,
       OMA.S_mo_402619.Proof.weyl_char_formula m⟩,
    fun m =>
      ⟨OMA.S_mo_402619.Proof.evalOne_selfConj_real m,
       OMA.S_mo_402619.Proof.laurentMul_selfConj_real m,
       OMA.S_mo_402619.Proof.evalOne_selfConj_quat m,
       OMA.S_mo_402619.Proof.laurentMul_selfConj_quat m⟩,
    fun a b =>
      ⟨OMA.S_mo_402619.Proof.complexPairChar_symm a b,
       OMA.S_mo_402619.Proof.complexPairChar_distinct a b,
       OMA.S_mo_402619.Proof.evalOne2D_complexPairChar a b,
       OMA.S_mo_402619.Proof.laurentMul2D_complexPairChar a b⟩⟩⟩
