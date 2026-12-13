import OMAStatements.S_mo_486709
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.X224w3A
open OMA.S_mo_486709


theorem cross_bil (K : Type) [Field K] : isBilinearOp (cross3 (K := K)) := by
  refine ⟨fun X => ⟨fun A B => ?_, fun c A => ?_⟩, fun Y => ⟨fun A B => ?_, fun c A => ?_⟩⟩ <;>
  · funext r; fin_cases r <;> simp [cross3] <;> ring

theorem cross_lie (K : Type) [Field K] : isLieAlgebra (cross3 (K := K)) := by
  refine ⟨cross_bil K, fun X => ?_, fun X Y Z => ?_⟩
  · funext r; fin_cases r <;> simp [cross3] <;> ring
  · funext r; fin_cases r <;> simp [cross3] <;> ring

theorem cross_ne (K : Type) [Field K] (u v : Fin 3 → K)
    (h : ∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) : cross3 u v ≠ 0 := by
  intro hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [cross3] at h0 h1 h2
  have e0 : v 0 = 0 := (h (v 0) (-u 0) (by
    funext i; fin_cases i <;> simp
    · ring
    · linear_combination -h2
    · linear_combination h1)).1
  have e1 : v 1 = 0 := (h (v 1) (-u 1) (by
    funext i; fin_cases i <;> simp
    · linear_combination h2
    · ring
    · linear_combination -h0)).1
  have e2 : v 2 = 0 := (h (v 2) (-u 2) (by
    funext i; fin_cases i <;> simp
    · linear_combination -h1
    · linear_combination h0
    · ring)).1
  have hv : v = 0 := by funext i; fin_cases i <;> simp [e0, e1, e2]
  have := h 0 1 (by simp [hv])
  exact one_ne_zero this.2

theorem part1 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
      isLieAlgebra (cross3 (K := K)) ∧
      ∀ (u v : Fin 3 → K),
        (∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) →
        (cross3 u v ≠ 0 ∧
         ∀ c1 c2 c3 : K, c1 • u + c2 • v + c3 • cross3 u v = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0) := by
  refine ⟨cross_lie K, fun u v h => ⟨cross_ne K u v h, fun c1 c2 c3 hc => ?_⟩⟩
  have hw := cross_ne K u v h
  have g0 := congrFun hc 0
  have g1 := congrFun hc 1
  have g2 := congrFun hc 2
  simp [cross3] at g0 g1 g2
  have key : c3 * ((u 1 * v 2 - u 2 * v 1) * (u 1 * v 2 - u 2 * v 1) +
      (u 2 * v 0 - u 0 * v 2) * (u 2 * v 0 - u 0 * v 2) +
      (u 0 * v 1 - u 1 * v 0) * (u 0 * v 1 - u 1 * v 0)) = 0 := by
    linear_combination (u 1 * v 2 - u 2 * v 1) * g0 + (u 2 * v 0 - u 0 * v 2) * g1 +
      (u 0 * v 1 - u 1 * v 0) * g2
  have pos : ((u 1 * v 2 - u 2 * v 1) * (u 1 * v 2 - u 2 * v 1) +
      (u 2 * v 0 - u 0 * v 2) * (u 2 * v 0 - u 0 * v 2) +
      (u 0 * v 1 - u 1 * v 0) * (u 0 * v 1 - u 1 * v 0)) ≠ 0 := by
    intro h0
    apply hw
    have a0 : u 1 * v 2 - u 2 * v 1 = 0 := by
      nlinarith [mul_self_nonneg (u 1 * v 2 - u 2 * v 1), mul_self_nonneg (u 2 * v 0 - u 0 * v 2), mul_self_nonneg (u 0 * v 1 - u 1 * v 0)]
    have a1 : u 2 * v 0 - u 0 * v 2 = 0 := by
      nlinarith [mul_self_nonneg (u 1 * v 2 - u 2 * v 1), mul_self_nonneg (u 2 * v 0 - u 0 * v 2), mul_self_nonneg (u 0 * v 1 - u 1 * v 0)]
    have a2 : u 0 * v 1 - u 1 * v 0 = 0 := by
      nlinarith [mul_self_nonneg (u 1 * v 2 - u 2 * v 1), mul_self_nonneg (u 2 * v 0 - u 0 * v 2), mul_self_nonneg (u 0 * v 1 - u 1 * v 0)]
    funext i; fin_cases i <;> simp [cross3, a0, a1, a2]
  have c3z : c3 = 0 := by
    rcases mul_eq_zero.1 key with h' | h'
    · exact h'
    · exact absurd h' pos
  subst c3z
  have := h c1 c2 (by simpa using hc)
  exact ⟨this.1, this.2, rfl⟩

theorem iso_bil (K : Type) [Field K] (a b c tau : K) : isBilinearOp (iso4Bracket a b c tau) := by
  refine ⟨fun X => ⟨fun A B => ?_, fun c A => ?_⟩, fun Y => ⟨fun A B => ?_, fun c A => ?_⟩⟩ <;>
  · funext r; fin_cases r <;> simp [iso4Bracket] <;> ring

theorem part2 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c tau : K) :
      iso4Bracket a b c tau (stdBasis 0) (stdBasis 1) = stdBasis 2 ∧
      iso4Bracket a b c tau (stdBasis 0) (stdBasis 2) = -stdBasis 1 ∧
      iso4Bracket a b c tau (stdBasis 0) (stdBasis 3) = 0 ∧
      (isLieAlgebra (iso4Bracket a b c tau) ↔ a * c = 0 ∧ a * tau = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext r; fin_cases r <;> simp [iso4Bracket, stdBasis]
  · funext r; fin_cases r <;> simp [iso4Bracket, stdBasis]
  · funext r; fin_cases r <;> simp [iso4Bracket, stdBasis]
  constructor
  · rintro ⟨_, _, hJ⟩
    have j0 := congrFun (hJ (stdBasis 1) (stdBasis 2) (stdBasis 3)) 0
    have j3 := congrFun (hJ (stdBasis 1) (stdBasis 2) (stdBasis 3)) 3
    simp [iso4Bracket, stdBasis] at j0 j3
    exact ⟨mul_eq_zero.2 (j0.symm), mul_eq_zero.2 (j3.symm)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨iso_bil K a b c tau, fun X => ?_, fun X Y Z => ?_⟩
    · funext r; fin_cases r <;> simp [iso4Bracket]
    · by_cases ha : a = 0
      · subst ha
        funext r; fin_cases r <;> simp [iso4Bracket] <;> ring
      · have hc : c = 0 := by simpa [ha] using h1
        have ht : tau = 0 := by simpa [ha] using h2
        subst hc; subst ht
        funext r; fin_cases r <;> simp [iso4Bracket] <;> ring



theorem suff (K : Type) [Field K] (a b c tau : K) (l : Fin 3 → K)
    (e1 : c + l 0 * l 0 + l 1 * l 1 - l 2 * tau = 0)
    (e2 : a * l 0 + b * l 1 + l 1 * l 2 = 0)
    (e3 : a * l 1 - b * l 0 - l 0 * l 2 = 0) :
    isComplementarySubalgebra (iso4Bracket a b c tau) l := by
  intro X Y hX hY
  unfold inGraphSubspace at *
  simp only [iso4Bracket]
  simp
  rw [hX, hY]
  linear_combination (X 1 * Y 2 - Y 1 * X 2) * e1 - (X 3 * Y 1 - Y 3 * X 1) * e2 -
    (X 3 * Y 2 - Y 3 * X 2) * e3

theorem nec (K : Type) [Field K] (a b c tau : K) (l : Fin 3 → K)
    (h : isComplementarySubalgebra (iso4Bracket a b c tau) l) :
    c + l 0 * l 0 + l 1 * l 1 - l 2 * tau = 0 := by
  have := h ![l 0, 1, 0, 0] ![l 1, 0, 1, 0] (by simp [inGraphSubspace]) (by simp [inGraphSubspace])
  simp [inGraphSubspace, iso4Bracket] at this
  linear_combination this

theorem part3 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c tau : K) :
      a * c = 0 →
      (0 < c → tau = 0 → ∀ lam : Fin 3 → K, ¬ isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
      (∀ r : K, r ≠ 0 → c = r * r → tau = 0 →
        (∀ X, so3AddToIso4 r b (iso4ToSO3Add r b X) = X) ∧
        (∀ p, iso4ToSO3Add r b (so3AddToIso4 r b p) = p) ∧
        (∀ X Y, iso4ToSO3Add r b (iso4Bracket a b c tau X Y) =
          (cross3 (iso4ToSO3Add r b X).1 (iso4ToSO3Add r b Y).1, 0))) ∧
      ((c = 0 → ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
       (tau ≠ 0 → ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
       (∀ r : K, c = -(r * r) → tau = 0 →
         ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam)) := by
  intro hac
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc ht l hl
    have := nec K a b c tau l hl
    subst ht
    nlinarith [mul_self_nonneg (l 0), mul_self_nonneg (l 1)]
  · intro r hr hc ht
    have ha : a = 0 := by
      have : c ≠ 0 := by rw [hc]; exact mul_ne_zero hr hr
      simpa [this] using hac
    subst ha; subst ht
    refine ⟨fun X => ?_, fun p => ?_, fun X Y => ?_⟩
    · funext i; fin_cases i <;> simp [so3AddToIso4, iso4ToSO3Add, hr]
    · ext i
      · fin_cases i <;> simp [so3AddToIso4, iso4ToSO3Add, hr]
      · simp [so3AddToIso4, iso4ToSO3Add]
    · ext i
      · fin_cases i <;> simp [iso4Bracket, iso4ToSO3Add, cross3, hc] <;> ring
      · simp [iso4Bracket, iso4ToSO3Add]
  · intro hc
    exact ⟨0, suff K a b c tau 0 (by simp [hc]) (by simp) (by simp)⟩
  · intro ht
    refine ⟨![0, 0, c / tau], suff K a b c tau _ ?_ (by simp) (by simp)⟩
    simp
    field_simp
    ring
  · intro r hc ht
    by_cases hr : r = 0
    · subst hr
      have hc0 : c = 0 := by simpa using hc
      exact ⟨0, suff K a b c tau 0 (by simp [hc0]) (by simp) (by simp)⟩
    · have ha : a = 0 := by
        have : c ≠ 0 := by rw [hc]; exact neg_ne_zero.2 (mul_ne_zero hr hr)
        simpa [this] using hac
      subst ha; subst ht
      refine ⟨![r, 0, -b], suff K 0 b c 0 _ ?_ ?_ ?_⟩
      · simp [hc]
      · simp
      · simp; ring

theorem bv_lie (K : Type) [Field K] (α : K) : isLieAlgebra (bianchiVBracket α) := by
  refine ⟨⟨fun X => ⟨fun A B => ?_, fun c A => ?_⟩, fun Y => ⟨fun A B => ?_, fun c A => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩ <;>
  · funext r; fin_cases r <;> simp [bianchiVBracket] <;> ring

theorem bv_curv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv3 (bianchiVBracket α) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  simp [riemannCurv3, leviCivita3, dot, Fin.sum_univ_three, bianchiVBracket, stdBasis]
  field_simp
  ring

theorem part4 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α : K) :
      isLieAlgebra (bianchiVBracket α) ∧
      ∀ X Y : Fin 3 → K,
        dot (riemannCurv3 (bianchiVBracket α) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv3 (bianchiVBracket α) X Y Y) X ≤ 0 := by
  refine ⟨bv_lie K α, fun X Y => ⟨bv_curv K α X Y, ?_⟩⟩
  rw [bv_curv K α X Y]
  have lag : dot X X * dot Y Y - dot X Y * dot X Y =
      (X 1 * Y 2 - X 2 * Y 1) ^ 2 + (X 2 * Y 0 - X 0 * Y 2) ^ 2 + (X 0 * Y 1 - X 1 * Y 0) ^ 2 := by
    simp [dot, Fin.sum_univ_three]; ring
  rw [lag]
  have : 0 ≤ α * α := mul_self_nonneg α
  have : 0 ≤ (X 1 * Y 2 - X 2 * Y 1) ^ 2 + (X 2 * Y 0 - X 0 * Y 2) ^ 2 + (X 0 * Y 1 - X 1 * Y 0) ^ 2 := by
    positivity
  nlinarith


theorem solAll : type_of% @OMA.S_mo_486709.main :=
  ⟨fun K _ _ _ => part1 K, fun K _ _ _ a b c tau => part2 K a b c tau,
   fun K _ _ _ a b c tau => part3 K a b c tau, fun K _ _ _ α => part4 K α⟩

end OMA.X224w3A

theorem OMA.solution : type_of% @OMA.S_mo_486709.main := OMA.X224w3A.solAll
