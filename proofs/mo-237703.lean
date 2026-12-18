import OMAStatements.S_mo_237703
import Mathlib.Tactic

open OMA.S_mo_237703

namespace OMA_mo_237703

private lemma natSumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ k < n, f k = g k) :
    natSumInt n f = natSumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumInt]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma natSumInt_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ k < n, f k = 0) :
    natSumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumInt, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k),
      add_zero]

private lemma natSumInt_succ_left (n : Nat) (f : Nat → Int) :
    natSumInt (n + 1) f = f 0 + natSumInt n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [natSumInt]
  | succ k ih =>
    simp only [natSumInt] at ih ⊢
    rw [ih, add_assoc]

private lemma part1 (p φ₁ φ₂ : Nat → Int) (hp0 : p 0 = 1)
    (h1 : IsFpsInverse p φ₁) (h2 : IsFpsInverse p φ₂) : ∀ n : Nat, φ₁ n = φ₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq : fpsMul p φ₁ n = fpsMul p φ₂ n := by rw [h1 n, h2 n]
    unfold fpsMul at heq
    rw [natSumInt_succ_left, natSumInt_succ_left] at heq
    have hrest : natSumInt n (fun k => p (k + 1) * φ₁ (n - (k + 1))) =
        natSumInt n (fun k => p (k + 1) * φ₂ (n - (k + 1))) := by
      apply natSumInt_congr
      intro k hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [hrest, hp0, one_mul, one_mul, Nat.sub_zero] at heq
    linarith

private lemma part2 (y : Int) :
    (∀ i j : Nat, fglChiY y i j = fglChiY y j i) ∧
    (∀ i : Nat, fglChiY y i 0 = if i = 1 then 1 else 0) ∧
    (∀ x z w : Int,
      chiYAssocNumL y x z w = chiYAssocNumR y x z w ∧
      chiYAssocDenL y x z w = chiYAssocDenR y x z w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold fglChiY
    split_ifs <;> try omega
    all_goals try rfl
    congr 2; omega
  · intro i
    unfold fglChiY
    split_ifs <;> try omega
    all_goals simp_all [intPow]
  · intro x z w
    unfold chiYAssocNumL chiYAssocNumR chiYAssocDenL chiYAssocDenR chiYNum chiYDen
    exact ⟨by ring, by ring⟩

private lemma part3 : IsFpsInverse (fglPartial2 fglAdd) fpsOne := by
  intro n
  unfold fpsMul fpsOne
  rw [natSumInt_succ_left]
  have h0 : fglPartial2 fglAdd 0 = 1 := rfl
  have hrest : natSumInt n (fun k => fglPartial2 fglAdd (k + 1) * (if n - (k + 1) = 0 then 1 else 0)) = 0 := by
    apply natSumInt_eq_zero
    intro k _
    have : fglPartial2 fglAdd (k + 1) = 0 := by
      unfold fglPartial2 fglAdd; simp
    rw [this, zero_mul]
  rw [h0, hrest, one_mul, add_zero, Nat.sub_zero]

private lemma part4 (β : Int) : IsFpsInverse (fglPartial2 (fglMul β)) (intPow β) := by
  intro n
  unfold fpsMul fpsOne
  cases n with
  | zero => simp [natSumInt, fglPartial2, fglMul, intPow]
  | succ m =>
    rw [natSumInt_succ_left, natSumInt_succ_left]
    have h0 : fglPartial2 (fglMul β) 0 = 1 := rfl
    have h1 : fglPartial2 (fglMul β) 1 = -β := rfl
    have hrest : natSumInt m (fun k => fglPartial2 (fglMul β) (k + 1 + 1) * intPow β (m + 1 - (k + 1 + 1))) = 0 := by
      apply natSumInt_eq_zero
      intro k _
      have : fglPartial2 (fglMul β) (k + 1 + 1) = 0 := by
        unfold fglPartial2 fglMul; simp
      rw [this, zero_mul]
    rw [h0, h1, hrest, add_zero]
    simp only [Nat.sub_zero, Nat.add_sub_cancel, intPow, show m + 1 ≠ 0 by omega, ↓reduceIte]
    ring

private lemma part5 (y : Int) : IsFpsInverse (fglPartial2 (fglChiY y)) (chiYProj y) := by
  intro n
  unfold fpsMul fpsOne
  match n with
  | 0 => simp [natSumInt, fglPartial2, fglChiY, chiYProj, intPow]
  | 1 =>
    simp [natSumInt, fglPartial2, fglChiY, chiYProj, intPow]
    ring
  | m + 2 =>
    rw [natSumInt_succ_left, natSumInt_succ_left, natSumInt_succ_left]
    have h0 : fglPartial2 (fglChiY y) 0 = 1 := rfl
    have h1 : fglPartial2 (fglChiY y) 1 = y - 1 := by
      unfold fglPartial2 fglChiY; simp [intPow]
    have h2 : fglPartial2 (fglChiY y) 2 = -y := by
      unfold fglPartial2 fglChiY; simp [intPow]
    have hrest : natSumInt m (fun k => fglPartial2 (fglChiY y) (k + 1 + 1 + 1) * chiYProj y (m + 2 - (k + 1 + 1 + 1))) = 0 := by
      apply natSumInt_eq_zero
      intro k _
      have : fglPartial2 (fglChiY y) (k + 1 + 1 + 1) = 0 := by
        unfold fglPartial2 fglChiY; split_ifs <;> omega
      rw [this, zero_mul]
    rw [h0, h1, h2, hrest, add_zero]
    have hsub0 : m + 2 - 0 = m + 2 := rfl
    have hsub1 : m + 2 - 1 = m + 1 := rfl
    have hsub2 : m + 2 - 2 = m := rfl
    rw [hsub0, hsub1, hsub2]
    have hc1 : chiYProj y (m + 2) = chiYProj y (m + 1) + intPow (-y) (m + 2) := rfl
    have hc2 : chiYProj y (m + 1) = chiYProj y m + intPow (-y) (m + 1) := rfl
    have hp : intPow (-y) (m + 2) = -y * intPow (-y) (m + 1) := rfl
    rw [hc1, hc2, hp]
    simp only [show m + 2 ≠ 0 by omega, ↓reduceIte]
    ring

private lemma intPow_zero (n : Nat) : intPow 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [intPow]

private lemma part6 :
    (∀ i j : Nat, fglChiY 0 i j = fglMul 1 i j) ∧ (∀ n : Nat, chiYProj 0 n = 1) := by
  constructor
  · intro i j
    unfold fglChiY fglMul
    simp only [neg_zero, intPow_zero]
    split_ifs <;> omega
  · intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hstep : chiYProj 0 (k + 1) = chiYProj 0 k + intPow (-0) (k + 1) := rfl
      rw [hstep, ih, neg_zero, intPow_zero]
      simp

private lemma intPow_neg_one (n : Nat) :
    intPow (-1) n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intPow, ih]
    split_ifs <;> omega

private lemma part7 (n : Nat) : chiYProj 1 n = if n % 2 = 0 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : chiYProj 1 (k + 1) = chiYProj 1 k + intPow (-1) (k + 1) := rfl
    rw [hstep, ih, intPow_neg_one]
    split_ifs <;> omega

private lemma intPow_one (n : Nat) : intPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [intPow, ih]

private lemma part8 (n : Nat) : chiYProj (-1) n = (n + 1 : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : chiYProj (-1) (k + 1) = chiYProj (-1) k + intPow (-(-1)) (k + 1) := rfl
    rw [hstep, ih, neg_neg, intPow_one]
    omega

end OMA_mo_237703

theorem OMA.solution : type_of% @OMA.S_mo_237703.main :=
  ⟨OMA_mo_237703.part1, OMA_mo_237703.part2, OMA_mo_237703.part3, OMA_mo_237703.part4,
   OMA_mo_237703.part5, OMA_mo_237703.part6, OMA_mo_237703.part7, OMA_mo_237703.part8⟩
