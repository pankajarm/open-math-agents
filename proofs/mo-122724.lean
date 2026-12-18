import OMAStatements.S_mo_122724
import Mathlib.Tactic.Ring

namespace OMA.S_mo_122724_Proof

open OMA.S_mo_122724

private lemma signPow_sq (n : Nat) : signPow n * signPow n = 1 := by
  unfold signPow
  split <;> decide

private lemma signPow_sub_even (d m : Nat) (hm : m ≤ 2 * d) :
    signPow (2 * d - m) = signPow m := by
  unfold signPow
  have h : (2 * d - m) % 2 = m % 2 := by omega
  rw [h]

private lemma sumUpTo_congr (F G : Nat → Int) (n : Nat)
    (h : ∀ j, j ≤ n → F j = G j) : sumUpTo F n = sumUpTo G n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun j hj => h j (by omega)), h (n + 1) (Nat.le_refl _)]

private lemma sumUpTo_mul_left (c : Int) (F : Nat → Int) (n : Nat) :
    sumUpTo (fun j => c * F j) n = c * sumUpTo F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo, ih]
    ring

private lemma sumUpTo_rev (F : Nat → Int) (n : Nat) :
    sumUpTo (fun j => F (n - j)) n = sumUpTo F n := by
  have hgen : ∀ m, m ≤ n →
      sumUpTo (fun j => F (n - j)) m + sumUpTo F (n - (m + 1)) =
        if m = n then sumUpTo F n + F 0 else sumUpTo F n := by
    intro m
    induction m with
    | zero =>
      intro _
      cases n with
      | zero => simp [sumUpTo]
      | succ k =>
        simp only [sumUpTo, Nat.sub_zero, Nat.add_sub_cancel, show (0 : Nat) ≠ k + 1 by omega,
          ↓reduceIte]
        ring
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      rw [if_neg (by omega)] at h1
      by_cases heq : m + 1 = n
      · subst heq
        have h0 : m + 1 - (m + 1) = 0 := by omega
        have h0' : m + 1 - (m + 1 + 1) = 0 := by omega
        rw [h0] at h1
        rw [h0']
        simp only [sumUpTo, Nat.sub_self, ↓reduceIte] at h1 ⊢
        omega
      · rw [if_neg heq]
        have hstep : n - (m + 1) = (n - (m + 1 + 1)) + 1 := by omega
        rw [hstep, sumUpTo] at h1
        simp only [sumUpTo]
        have hidx : n - (m + 1 + 1) + 1 = n - (m + 1) := by omega
        rw [hidx] at h1
        omega
  have h := hgen n (Nat.le_refl n)
  simp only [↓reduceIte, show n - (n + 1) = 0 by omega, sumUpTo] at h
  omega

private lemma actS_add (w : Nat) (p q : Nat → Int) (m : Nat) :
    actS w (fun j => p j + q j) m = actS w p m + actS w q m := by
  simp only [actS]
  split <;> ring

private lemma actS_sub (w : Nat) (p q : Nat → Int) (m : Nat) :
    actS w (fun j => p j - q j) m = actS w p m - actS w q m := by
  simp only [actS]
  split <;> ring

end OMA.S_mo_122724_Proof

theorem OMA.solution : type_of% @OMA.S_mo_122724.main := by
  open OMA.S_mo_122724 OMA.S_mo_122724_Proof in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro d p m
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      simp only [actS, hm, ↓reduceIte, show 2 * d - m ≤ 2 * d by omega,
        show 2 * d - (2 * d - m) = m by omega, signPow_sub_even d m hm]
      rw [← mul_assoc, signPow_sq, one_mul]
    · simp only [actConj, ← mul_assoc, signPow_sq, one_mul]
    · by_cases hm : m ≤ 2 * d
      · simp only [actS, actConj, hm, ↓reduceIte, signPow_sub_even d m hm]
      · simp only [actS, actConj, hm, ↓reduceIte, mul_zero]
  · intro d p m
    have hconj_even : actConj (evenPart p) m = evenPart p m := by
      simp only [actConj, evenPart, mul_add, ← mul_assoc, signPow_sq, one_mul]
      ring
    have hconj_odd : actConj (oddPart p) m = -(oddPart p m) := by
      simp only [actConj, oddPart, mul_sub, ← mul_assoc, signPow_sq, one_mul]
      ring
    refine ⟨?_, hconj_even, hconj_odd, ?_, ?_, ?_⟩
    · simp only [evenPart, oddPart]; ring
    · intro hm
      simp only [evenPart, actConj, signPow, show m % 2 ≠ 0 by omega, ↓reduceIte]
      ring
    · intro hm
      simp only [oddPart, actConj, signPow, hm, ↓reduceIte]
      ring
    · intro hES
      have hcomm : actS (2 * d) (actConj p) m = actConj (actS (2 * d) p) m := by
        by_cases hm : m ≤ 2 * d
        · simp only [actS, actConj, hm, ↓reduceIte, signPow_sub_even d m hm]
        · simp only [actS, actConj, hm, ↓reduceIte, mul_zero]
      have h1 : evenPart p m + actS (2 * d) (evenPart p) m =
          (p m + actS (2 * d) p m) + signPow m * (p m + actS (2 * d) p m) := by
        have hadd : actS (2 * d) (evenPart p) m = actS (2 * d) p m + actS (2 * d) (actConj p) m :=
          actS_add (2 * d) p (actConj p) m
        rw [hadd, hcomm]
        simp only [evenPart, actConj]
        ring
      have h2 : oddPart p m + actS (2 * d) (oddPart p) m =
          (p m + actS (2 * d) p m) - signPow m * (p m + actS (2 * d) p m) := by
        have hsub : actS (2 * d) (oddPart p) m = actS (2 * d) p m - actS (2 * d) (actConj p) m :=
          actS_sub (2 * d) p (actConj p) m
        rw [hsub, hcomm]
        simp only [oddPart, actConj]
        ring
      rw [h1, h2, hES m]
      exact ⟨by ring, by ring⟩
  · intro d p q
    have hsym : periodPairing (2 * d) p q = periodPairing (2 * d) q p := by
      rw [periodPairing, periodPairing, ← sumUpTo_rev (fun j => signPow j * q j * p (2 * d - j)) (2 * d)]
      apply sumUpTo_congr
      intro j hj
      rw [signPow_sub_even d j hj, show 2 * d - (2 * d - j) = j by omega]
      ring
    have hSinv : periodPairing (2 * d) (actS (2 * d) p) (actS (2 * d) q) =
        periodPairing (2 * d) p q := by
      rw [periodPairing, periodPairing, ← sumUpTo_rev (fun j => signPow j * p j * q (2 * d - j)) (2 * d)]
      apply sumUpTo_congr
      intro j hj
      simp only [actS, hj, ↓reduceIte, show 2 * d - j ≤ 2 * d by omega,
        show 2 * d - (2 * d - j) = j by omega, signPow_sub_even d j hj]
      have hsq := signPow_sq j
      calc
        signPow j * (signPow j * p (2 * d - j)) * (signPow j * q j)
            = (signPow j * signPow j) * (signPow j * p (2 * d - j) * q j) := by ring
        _ = 1 * (signPow j * p (2 * d - j) * q j) := by rw [hsq]
        _ = signPow j * p (2 * d - j) * q j := one_mul _
    have hCinv : periodPairing (2 * d) (actConj p) (actConj q) =
        periodPairing (2 * d) p q := by
      rw [periodPairing, periodPairing]
      apply sumUpTo_congr
      intro j hj
      simp only [actConj, signPow_sub_even d j hj]
      have hsq := signPow_sq j
      calc
        signPow j * (signPow j * p j) * (signPow j * q (2 * d - j))
            = (signPow j * signPow j) * (signPow j * p j * q (2 * d - j)) := by ring
        _ = 1 * (signPow j * p j * q (2 * d - j)) := by rw [hsq]
        _ = signPow j * p j * q (2 * d - j) := one_mul _
    refine ⟨hsym, hSinv, hCinv, ?_⟩
    intro hp hq
    have hneg : periodPairing (2 * d) (actConj p) (actConj q) = -(periodPairing (2 * d) p q) := by
      have h1 : periodPairing (2 * d) (actConj p) (actConj q) =
          sumUpTo (fun j => (-1 : Int) * (signPow j * p j * q (2 * d - j))) (2 * d) := by
        rw [periodPairing]
        apply sumUpTo_congr
        intro j _
        rw [hp j, hq (2 * d - j)]
        ring
      rw [h1, sumUpTo_mul_left, ← periodPairing]
      ring
    rw [hCinv] at hneg
    omega
  · intro w c1 c2 p q
    rw [periodPairing, periodPairing, ← sumUpTo_mul_left]
    apply sumUpTo_congr
    intro j _
    ring
  · intro d p
    constructor
    · intro hd hES
      simp only [actS, show d ≤ 2 * d by omega, ↓reduceIte, show 2 * d - d = d by omega,
        signPow, hd] at hES
      omega
    · intro hd
      simp only [actS, show d ≤ 2 * d by omega, ↓reduceIte, show 2 * d - d = d by omega,
        signPow, show d % 2 ≠ 0 by omega]
      ring
