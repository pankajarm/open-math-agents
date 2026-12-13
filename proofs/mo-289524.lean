import OMAStatements.S_mo_289524
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2A
open OMA.S_mo_289524

theorem part1 {R : Type} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    (h3 : ∀ a b : R, (3 : R) * a = (3 : R) * b → a = b)
    (lam lamInv r s t g2 g3 g2' g3' : R)
    (hl : lam * lamInv = 1)
    (hT : IsWeierstrassTransform lam r s t g2 g3 g2' g3') :
    r = 0 ∧ s = 0 ∧ t = 0 ∧
        g2' = lam ^ 4 * g2 ∧
        g3' = lam ^ 6 * g3 ∧
        (∀ x y : R,
          weierstrassPoly g2' g3' (lam ^ 2 * x + r) (lam ^ 3 * y + s * x + t) =
            lam ^ 6 * weierstrassPoly g2 g3 x y) ∧
        weierstrassDisc g2' g3' = lam ^ 12 * weierstrassDisc g2 g3 ∧
        lam ^ 2 * lamInv ^ 3 = lamInv ∧
        (∀ f f' : R, f' * lamInv = f ↔ f' = lam * f) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hT
  have cancel : ∀ (n : ℕ) (a : R), lam ^ n * a = 0 → a = 0 := by
    intro n a h
    have : (lam * lamInv) ^ n * a = 0 := by
      rw [mul_pow, mul_comm (lam ^ n), mul_assoc, h, mul_zero]
    simpa [hl] using this
  have hs : s = 0 := by
    apply cancel 3; apply h2; linear_combination e1
  have ht : t = 0 := by
    apply cancel 3; apply h2; linear_combination e2
  have hr : r = 0 := by
    apply cancel 4; apply h3; linear_combination -e3 + s * (by rw [hs] : s = 0)
  subst hs ht hr
  have hg2 : g2' = lam ^ 4 * g2 := by
    have := cancel 2 (g2' - lam ^ 4 * g2) (by linear_combination e4)
    linear_combination this
  have hg3 : g3' = lam ^ 6 * g3 := by linear_combination e5
  subst hg2 hg3
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x y; unfold weierstrassPoly; ring
  · unfold weierstrassDisc; ring
  · linear_combination (lamInv ^ 2 * lam + lamInv) * hl
  · intro f f'
    constructor
    · rintro rfl; linear_combination (-f') * hl
    · rintro rfl; linear_combination f * hl

theorem part2 {R : Type} [CommRing R] {I : Type} (u uInv : I → I → R)
    (hc : IsCocycle u uInv) :
      (∀ k : Nat, IsCocycle (cocyclePow u k) (cocyclePow uInv k)) ∧
      IsCocycle uInv u ∧
      (∀ s : I → R, IsSection (cocyclePow u 0) s ↔ ∀ i j, s i = s j) ∧
      (∀ s t : I → R,
        IsSection u s → IsSection uInv t →
        IsSection (cocyclePow u 0) (fun i => s i * t i)) ∧
      (∀ (a b : Nat) (s t : I → R),
        IsSection (cocyclePow u a) s → IsSection (cocyclePow u b) t →
        IsSection (cocyclePow u (a + b)) (fun i => s i * t i)) ∧
      (∀ (k : Nat) (c : R) (s t : I → R),
        IsSection (cocyclePow u k) s → IsSection (cocyclePow u k) t →
        IsSection (cocyclePow u k) (fun i => c * s i + t i)) ∧
      ((∀ a b : R, (2 : R) * a = (2 : R) * b → a = b) →
       (∀ a b : R, (3 : R) * a = (3 : R) * b → a = b) →
       ∀ (r s t : I → I → R) (g2 g3 : I → R),
         (∀ i j, IsWeierstrassTransform (u i j) (r i j) (s i j) (t i j)
           (g2 j) (g3 j) (g2 i) (g3 i)) →
         IsSection (cocyclePow u 4) g2 ∧
         IsSection (cocyclePow u 6) g3 ∧
         IsSection (cocyclePow u 12) (fun i => weierstrassDisc (g2 i) (g3 i))) := by
  obtain ⟨hinv, hid, hcomp⟩ := hc
  have hinvid : ∀ i, uInv i i = 1 := by
    intro i; have := hinv i i; rw [hid i, one_mul] at this; exact this
  have hinvcomp : ∀ i j k, uInv i j * uInv j k = uInv i k := by
    intro i j k
    have h1 := hinv i j; have h2 := hinv j k; have h3 := hinv i k
    rw [← hcomp i j k] at h3
    linear_combination (-(uInv i j * uInv j k)) * h3 + uInv i k * u j k * uInv j k * h1 + uInv i k * h2
  refine ⟨?_, ⟨fun i j => by rw [mul_comm]; exact hinv i j, hinvid, hinvcomp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun i j => ?_, fun i => ?_, fun i j l => ?_⟩
    · simp only [cocyclePow]; rw [← mul_pow, hinv, one_pow]
    · simp only [cocyclePow]; rw [hid, one_pow]
    · simp only [cocyclePow]; rw [← mul_pow, hcomp]
  · intro s; simp [IsSection, cocyclePow]
  · intro s t hs ht i j
    simp only [IsSection, cocyclePow, pow_zero, one_mul] at *
    rw [hs i j, ht i j]
    linear_combination (s j * t j) * hinv i j
  · intro a b s t hs ht i j
    simp only [IsSection, cocyclePow] at *
    rw [hs i j, ht i j]; ring
  · intro k c s t hs ht i j
    simp only [IsSection, cocyclePow] at *
    rw [hs i j, ht i j]; ring
  · intro h2 h3 r s t g2 g3 hT
    have key := fun i j => part1 h2 h3 (u i j) (uInv i j) (r i j) (s i j) (t i j)
      (g2 j) (g3 j) (g2 i) (g3 i) (hinv i j) (hT i j)
    refine ⟨fun i j => (key i j).2.2.2.1, fun i j => (key i j).2.2.2.2.1, fun i j => ?_⟩
    simp only [cocyclePow]
    rw [(key i j).2.2.2.1, (key i j).2.2.2.2.1]
    unfold weierstrassDisc; ring

theorem part3 {R : Type} [CommRing R] :
      (∀ (M N : Fin 2 → Fin 2 → R) (tau q : R),
        autFactor N tau * q = 1 →
        autFactor (mat2Mul M N) tau =
          autFactor M (mobiusAct N tau q) * autFactor N tau) ∧
      (∀ (k : Nat) (lam lamInv w v : R),
        lam * lamInv = 1 →
        (lamInv * w) ^ (2 * k) * (lam ^ (2 * k) * v) = w ^ (2 * k) * v) ∧
      (∀ (M : Fin 2 → Fin 2 → R) (tau q : R) (G4 G6 : R → R),
        ((∀ a b : R, (60 : R) * a = (60 : R) * b → a = b) →
          (IsWeightSection 4 (fun z => 60 * G4 z) M tau q ↔
           IsWeightSection 4 G4 M tau q)) ∧
        ((∀ a b : R, (140 : R) * a = (140 : R) * b → a = b) →
          (IsWeightSection 6 (fun z => 140 * G6 z) M tau q ↔
           IsWeightSection 6 G6 M tau q))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N tau q hq
    simp only [autFactor, mat2Mul, mobiusAct] at *
    linear_combination (-(M 1 0) * (N 0 0 * tau + N 0 1)) * hq
  · intro k lam lamInv w v hl
    have : (lamInv * w) ^ (2 * k) * (lam ^ (2 * k) * v) =
        (lam * lamInv) ^ (2 * k) * (w ^ (2 * k) * v) := by ring
    rw [this, hl, one_pow, one_mul]
  · intro M tau q G4 G6
    refine ⟨fun h60 => ?_, fun h140 => ?_⟩
    · simp only [IsWeightSection]
      constructor
      · intro h; apply h60; linear_combination h
      · intro h; linear_combination 60 * h
    · simp only [IsWeightSection]
      constructor
      · intro h; apply h140; linear_combination h
      · intro h; linear_combination 140 * h

end OMA.X210w2A

theorem OMA.solution : type_of% @OMA.S_mo_289524.main :=
  ⟨fun h2 h3 => OMA.X210w2A.part1 h2 h3, fun u uInv hc => OMA.X210w2A.part2 u uInv hc,
    OMA.X210w2A.part3⟩
