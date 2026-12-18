import OMAStatements.S_mo_173556
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA_mo_173556

open OMA.S_mo_173556

private lemma conj_zero {E : Type*} [Field E] (σ : FieldInvolution E) :
    σ.conj 0 = 0 := by
  have h := σ.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma conj_neg {E : Type*} [Field E] (σ : FieldInvolution E) (x : E) :
    σ.conj (-x) = -σ.conj x := by
  have h := σ.map_add x (-x)
  rw [add_neg_cancel, conj_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma conj_neg_one {E : Type*} [Field E] (σ : FieldInvolution E) :
    σ.conj (-1) = -1 := by
  rw [conj_neg, σ.map_one]

private lemma char_neg {E F : Type*} [Field E] [Field F] (χ : MultChar E F)
    (u : { z : E // z ≠ 0 }) :
    χ.toFun ⟨-u.1, neg_ne_zero.mpr u.2⟩ =
      χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * χ.toFun u := by
  have h := χ.map_mul ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ u
  convert h using 2
  apply Subtype.ext
  simp

private lemma part1 (E F : Type) [Field E] [Field F] (σ : FieldInvolution E) (χ : MultChar E F) :
    (∀ g h k : WeilR E, weilMul σ (weilMul σ g h) k = weilMul σ g (weilMul σ h k)) ∧
    indWeilParam σ χ (false, ⟨1, one_ne_zero⟩) = ⟨1, 0, 0, 1⟩ ∧
    (∀ g h : WeilR E,
      indWeilParam σ χ (weilMul σ g h) =
        mat2Mul (indWeilParam σ χ g) (indWeilParam σ χ h)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨bg, zg⟩ ⟨bh, zh⟩ ⟨bk, zk⟩
    cases bg <;> cases bh <;> cases bk <;>
      simp [weilMul, σ.map_mul, σ.invol, conj_neg, mul_assoc]
  · simp only [indWeilParam, conjUnit, σ.map_one, χ.map_one]
  · rintro ⟨bg, zg⟩ ⟨bh, zh⟩
    cases bg <;> cases bh
    · simp only [weilMul, indWeilParam, mat2Mul, conjUnit, σ.map_mul]
      have h1 := χ.map_mul zg zh
      have h2 := χ.map_mul (conjUnit σ zg) (conjUnit σ zh)
      simp only [conjUnit] at h2
      rw [h1, h2]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
    · simp only [weilMul, indWeilParam, mat2Mul, conjUnit, σ.map_mul, σ.invol]
      have h1 := χ.map_mul (conjUnit σ zg) zh
      have h2 := χ.map_mul zg (conjUnit σ zh)
      simp only [conjUnit] at h1 h2
      rw [h1, h2]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      congr 1; ring
    · simp only [weilMul, indWeilParam, mat2Mul, conjUnit, σ.map_mul]
      have h1 := χ.map_mul zg zh
      have h2 := χ.map_mul (conjUnit σ zg) (conjUnit σ zh)
      simp only [conjUnit] at h2
      rw [h1, h2]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      congr 1; ring
    · simp only [weilMul, indWeilParam, mat2Mul, conjUnit, conj_neg, σ.map_mul, σ.invol]
      have h1 : χ.toFun ⟨-(σ.conj zg.1 * zh.1),
            neg_ne_zero.mpr (mul_ne_zero (conjUnit σ zg).2 zh.2)⟩ =
          χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * χ.toFun (conjUnit σ zg) * χ.toFun zh := by
        rw [char_neg χ ⟨σ.conj zg.1 * zh.1, mul_ne_zero (conjUnit σ zg).2 zh.2⟩, mul_assoc]
        exact congrArg _ (χ.map_mul (conjUnit σ zg) zh)
      have h2 : χ.toFun ⟨-(zg.1 * σ.conj zh.1),
            neg_ne_zero.mpr (mul_ne_zero zg.2 (conjUnit σ zh).2)⟩ =
          χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * χ.toFun zg * χ.toFun (conjUnit σ zh) := by
        rw [char_neg χ ⟨zg.1 * σ.conj zh.1, mul_ne_zero zg.2 (conjUnit σ zh).2⟩, mul_assoc]
        exact congrArg _ (χ.map_mul zg (conjUnit σ zh))
      simp only [conjUnit] at h1 h2
      rw [h1, h2]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      congr 1; ring

private lemma part2 (E F : Type) [Field E] [Field F] (σ : FieldInvolution E) (χ : MultChar E F) :
    ((∃ z : { z : E // z ≠ 0 }, χ.toFun z ≠ χ.toFun (conjUnit σ z)) →
      IsIrredWeilParam (indWeilParam σ χ)) ∧
    ((∀ z : { z : E // z ≠ 0 }, χ.toFun z = χ.toFun (conjUnit σ z)) →
      (∃ s : F, s * s = χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩) →
      ¬ IsIrredWeilParam (indWeilParam σ χ)) := by
  constructor
  · rintro ⟨z, hz⟩ ⟨v1, v2⟩ hv hinv
    have h1 := hinv (false, z)
    simp only [indWeilParam, mat2Apply, mul_zero, zero_mul, add_zero, zero_add] at h1
    have h1' : v1 * v2 * (χ.toFun (conjUnit σ z) - χ.toFun z) = 0 := by
      linear_combination h1
    have hne : χ.toFun (conjUnit σ z) - χ.toFun z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hv12 : v1 * v2 = 0 := (mul_eq_zero.mp h1').resolve_right hne
    have h2 := hinv (true, ⟨1, one_ne_zero⟩)
    simp only [indWeilParam, mat2Apply, conjUnit, σ.map_one, χ.map_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h2
    rcases mul_eq_zero.mp hv12 with rfl | rfl
    · simp only [zero_mul] at h2
      have hχne : χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ ≠ 0 := χ.ne_zero _
      have hv2 : v2 = 0 := by
        rcases mul_eq_zero.mp h2.symm with h | h
        · exact h
        · exact (mul_eq_zero.mp h).resolve_left hχne
      exact hv (Prod.ext rfl hv2)
    · simp only [zero_mul] at h2
      have hv1 : v1 = 0 := mul_self_eq_zero.mp h2
      exact hv (Prod.ext hv1 rfl)
  · intro hconj ⟨s, hs⟩ hirred
    apply hirred (s, 1) (by simp)
    rintro ⟨b, z⟩
    cases b
    · simp only [indWeilParam, mat2Apply, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      rw [hconj z]; ring
    · simp only [indWeilParam, mat2Apply, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      rw [← hconj z, ← hs]; ring

private lemma part3 (E F : Type) [Field E] [Field F] (σ : FieldInvolution E) (χ : MultChar E F) :
    (∀ z : { z : E // z ≠ 0 },
      mat2Apply (indWeilParam σ χ (false, z)) (1, 0) = (χ.toFun z, 0) ∧
      mat2Apply (indWeilParam σ χ (false, z)) (0, 1) = (0, χ.toFun (conjUnit σ z))) ∧
    (∀ z : { z : E // z ≠ 0 },
      mat2Mul (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩)) (indWeilParam σ χ (false, z)) =
      mat2Mul (indWeilParam σ χ (false, conjUnit σ z)) (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩))) ∧
    (∀ g : WeilR E,
      mat2Mul (mat2Mul ⟨1, 0, 0, -1⟩ (indWeilParam σ χ g)) ⟨1, 0, 0, -1⟩ =
      mat2Scale (weilSgn g) (indWeilParam σ χ g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp [indWeilParam, mat2Apply]
  · intro z
    simp only [indWeilParam, mat2Mul, conjUnit, σ.map_one, χ.map_one, σ.invol,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    congr 1; ring
  · rintro ⟨b, z⟩
    cases b <;> simp [indWeilParam, mat2Mul, mat2Scale, weilSgn]

private lemma gaussMul_comm (u v : ℤ × ℤ) : gaussMul u v = gaussMul v u := by
  ext <;> simp [gaussMul] <;> ring

private lemma gaussMul_assoc (u v w : ℤ × ℤ) :
    gaussMul (gaussMul u v) w = gaussMul u (gaussMul v w) := by
  ext <;> simp [gaussMul] <;> ring

private lemma gaussMul_one (u : ℤ × ℤ) : gaussMul u (1, 0) = u := by
  ext <;> simp [gaussMul]

private lemma gaussPow_add (u : ℤ × ℤ) (a b : ℕ) :
    gaussPow u (a + b) = gaussMul (gaussPow u a) (gaussPow u b) := by
  induction a with
  | zero => simp [gaussPow, gaussMul]
  | succ a ih =>
    rw [Nat.succ_add, gaussPow, ih, gaussPow, gaussMul_assoc]

private lemma gaussConj_mul (u v : ℤ × ℤ) :
    gaussConj (gaussMul u v) = gaussMul (gaussConj u) (gaussConj v) := by
  ext <;> simp [gaussConj, gaussMul] <;> ring

private lemma gaussConj_pow (u : ℤ × ℤ) (n : ℕ) :
    gaussConj (gaussPow u n) = gaussPow (gaussConj u) n := by
  induction n with
  | zero => simp [gaussPow, gaussConj]
  | succ n ih => simp [gaussPow, gaussConj_mul, ih]

private lemma gaussMul_cancel_left {u v w : ℤ × ℤ} (hu : u ≠ (0, 0))
    (h : gaussMul u v = gaussMul u w) : v = w := by
  have h1 : u.1 * (v.1 - w.1) - u.2 * (v.2 - w.2) = 0 := by
    have := congrArg Prod.fst h; simp only [gaussMul] at this; linarith
  have h2 : u.1 * (v.2 - w.2) + u.2 * (v.1 - w.1) = 0 := by
    have := congrArg Prod.snd h; simp only [gaussMul] at this; linarith
  have hsq : u.1 * u.1 + u.2 * u.2 > 0 := by
    by_contra hle
    have h1n : 0 ≤ u.1 * u.1 := mul_self_nonneg u.1
    have h2n : 0 ≤ u.2 * u.2 := mul_self_nonneg u.2
    have hu1 : u.1 = 0 := mul_self_eq_zero.mp (by linarith)
    have hu2 : u.2 = 0 := mul_self_eq_zero.mp (by linarith)
    exact hu (Prod.ext hu1 hu2)
  have hv1 : (u.1 * u.1 + u.2 * u.2) * (v.1 - w.1) = 0 := by
    linear_combination u.1 * h1 + u.2 * h2
  have hv2 : (u.1 * u.1 + u.2 * u.2) * (v.2 - w.2) = 0 := by
    linear_combination -u.2 * h1 + u.1 * h2
  have hne : u.1 * u.1 + u.2 * u.2 ≠ 0 := ne_of_gt hsq
  have hd1 : v.1 - w.1 = 0 := (mul_eq_zero.mp hv1).resolve_left hne
  have hd2 : v.2 - w.2 = 0 := (mul_eq_zero.mp hv2).resolve_left hne
  exact Prod.ext (sub_eq_zero.mp hd1) (sub_eq_zero.mp hd2)

private lemma gaussPow_ne_zero {u : ℤ × ℤ} (hu : u ≠ (0, 0)) (n : ℕ) :
    gaussPow u n ≠ (0, 0) := by
  induction n with
  | zero => simp [gaussPow]
  | succ n ih =>
    intro h
    have h0 : gaussMul u (0, 0) = (0, 0) := by simp [gaussMul]
    exact ih (gaussMul_cancel_left hu (h.trans h0.symm))

private lemma gaussPow_two_one_mod5 (k : ℕ) :
    (k % 2 = 0 → (gaussPow (2, 1) (k + 1)).1 % 5 = 2 ∧ (gaussPow (2, 1) (k + 1)).2 % 5 = 1) ∧
    (k % 2 = 1 → (gaussPow (2, 1) (k + 1)).1 % 5 = 3 ∧ (gaussPow (2, 1) (k + 1)).2 % 5 = 4) := by
  induction k with
  | zero =>
    constructor
    · intro _; decide
    · intro h; omega
  | succ k ih =>
    constructor
    · intro hev
      have hodd : k % 2 = 1 := by omega
      obtain ⟨h1, h2⟩ := ih.2 hodd
      rw [gaussPow]
      simp only [gaussMul]
      constructor <;> omega
    · intro hodd
      have hev : k % 2 = 0 := by omega
      obtain ⟨h1, h2⟩ := ih.1 hev
      rw [gaussPow]
      simp only [gaussMul]
      constructor <;> omega

private lemma part4 (p q : ℕ) :
    (∀ z : ℤ × ℤ, z ≠ (0, 0) →
      gaussMul (gaussPow z p) (gaussPow (gaussConj z) q) =
      gaussMul (gaussPow z q) (gaussPow (gaussConj z) p)) ↔ p = q := by
  constructor
  · intro h
    by_contra hne
    have h21 : ((2 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
    have h21c : gaussConj ((2 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
    have hz := h (2, 1) h21
    have hsym : ∀ a b : ℕ, b < a →
        gaussMul (gaussPow (2, 1) a) (gaussPow (gaussConj (2, 1)) b) =
        gaussMul (gaussPow (2, 1) b) (gaussPow (gaussConj (2, 1)) a) → False := by
      intro a b hba heq
      obtain ⟨k, rfl⟩ : ∃ k, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
      rw [gaussPow_add (2, 1) b (k + 1), gaussPow_add (gaussConj (2, 1)) b (k + 1)] at heq
      have hL : gaussMul (gaussMul (gaussPow (2, 1) b) (gaussPow (2, 1) (k + 1)))
          (gaussPow (gaussConj (2, 1)) b) =
          gaussMul (gaussMul (gaussPow (2, 1) b) (gaussPow (gaussConj (2, 1)) b))
            (gaussPow (2, 1) (k + 1)) := by
        rw [gaussMul_assoc, gaussMul_comm (gaussPow (2, 1) (k + 1)), ← gaussMul_assoc]
      have hR : gaussMul (gaussPow (2, 1) b)
          (gaussMul (gaussPow (gaussConj (2, 1)) b) (gaussPow (gaussConj (2, 1)) (k + 1))) =
          gaussMul (gaussMul (gaussPow (2, 1) b) (gaussPow (gaussConj (2, 1)) b))
            (gaussPow (gaussConj (2, 1)) (k + 1)) := by
        rw [← gaussMul_assoc]
      rw [hL, hR] at heq
      have hne_prod : gaussMul (gaussPow (2, 1) b) (gaussPow (gaussConj (2, 1)) b) ≠ (0, 0) := by
        intro h0
        have h0' : gaussMul (gaussPow (2, 1) b) (0, 0) = (0, 0) := by simp [gaussMul]
        exact gaussPow_ne_zero h21c b (gaussMul_cancel_left (gaussPow_ne_zero h21 b) (h0.trans h0'.symm))
      have hpow_eq : gaussPow (2, 1) (k + 1) = gaussPow (gaussConj (2, 1)) (k + 1) :=
        gaussMul_cancel_left hne_prod heq
      rw [← gaussConj_pow] at hpow_eq
      have him : (gaussPow (2, 1) (k + 1)).2 = 0 := by
        have := congrArg Prod.snd hpow_eq
        simp only [gaussConj] at this
        omega
      have hmod := gaussPow_two_one_mod5 k
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have := (hmod.1 hk).2; omega
      · have := (hmod.2 hk).2; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsym q p hlt hz.symm
    · exact hsym p q hgt hz
  · rintro rfl z _
    rfl

end OMA_mo_173556

theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  exact ⟨OMA_mo_173556.part1, OMA_mo_173556.part2, OMA_mo_173556.part3, OMA_mo_173556.part4⟩
