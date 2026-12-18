import OMAStatements.S_mo_496324
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w2_496

open OMA.S_mo_496324

theorem solve : ∀ {T A B U V : Type} (Y : Chart T A B) (X : Chart T U V)
    (p : A → U) (q : B → V),
    (∀ x y, q x = q y → x = y) →
    q Y.zero = X.zero →
    (∀ x y, p (Y.add x y) = X.add (p x) (p y)) →
    (∀ x y, q (Y.sub x y) = X.sub (q x) (q y)) →
    (∀ x, q (Y.L x) = X.L (q x)) →
    (∀ x, p (Y.D x) = X.D (q x)) →
    (∀ x y, q (Y.bracket x y) = X.bracket (p x) (p y)) →
    (∀ t, p (Y.param t) = X.param t) →
    (∀ x, Y.small x → X.small (p x)) →
    (∀ s t, quad X s t = q (quad Y s t)) ∧
    (∀ t, kur X t = q (kur Y t)) ∧
    (∀ t, kur X t = X.zero ↔ kur Y t = Y.zero) ∧
    (∀ t, quad X t t = X.zero ↔ quad Y t t = Y.zero) := by
  intro T A B U V Y X p q hq h0 hadd hsub hL hD hbr hpar hsm
  have hH : ∀ x, X.H (q x) = q (Y.H x) := by
    intro x
    apply X.project
    · rw [← hL, Y.harm, h0]
    · exact ⟨q (Y.G x), by rw [← hL, Y.split, hsub]⟩
  have hG : ∀ w, q (Y.G w) = X.G (q w) := by
    intro w
    apply X.uniqueG
    · rw [← hL, Y.split, hsub, X.split, hH]
    · rw [hH, Y.normG, h0]
    · exact X.normG _
  have hsol : ∀ t, X.sol t = p (Y.sol t) := by
    intro t
    apply X.unique t
    · exact hsm _ (Y.inBall t)
    · conv_lhs => rw [Y.fix t]
      rw [hadd, hpar, hD, hG, hbr]
  have hquad : ∀ s t, quad X s t = q (quad Y s t) := by
    intro s t
    unfold quad
    rw [← hpar, ← hpar, ← hbr, hH]
  have hkur : ∀ t, kur X t = q (kur Y t) := by
    intro t
    unfold kur
    rw [hsol, ← hbr, hH]
  refine ⟨hquad, hkur, ?_, ?_⟩
  · intro t
    rw [hkur, ← h0]
    exact ⟨hq _ _, fun h => by rw [h]⟩
  · intro t
    rw [hquad, ← h0]
    exact ⟨hq _ _, fun h => by rw [h]⟩

end OMA.X244w2_496

theorem OMA.solution : type_of% @OMA.S_mo_496324.main := OMA.X244w2_496.solve
