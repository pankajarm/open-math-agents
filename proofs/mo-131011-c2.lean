import OMAStatements.S_mo_131011_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_131011_c2

namespace SignedSpans

variable {X Y Z : Type}

private lemma plus (P Q : Span X Y) : counts (union P Q) = counts P + counts Q := by
  apply Matrix.ext
  intro x y
  change (Fintype.card (P.fiber x y ⊕ Q.fiber x y) : ℤ) = _
  rw [Fintype.card_sum, Nat.cast_add]
  rfl

private lemma times [Fintype Y] (P : Span X Y) (R : Span Y Z) :
    counts (compose P R) = counts P * counts R := by
  apply Matrix.ext
  intro x z
  change (Fintype.card (Σ y : Y, P.fiber x y × R.fiber y z) : ℤ) = _
  rw [Fintype.card_sigma, Nat.cast_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.card_prod, Nat.cast_mul]
  rfl

end SignedSpans

open SignedSpans

theorem OMA.solution : type_of% @OMA.S_mo_131011_c2.main := by
  intro X Y Z _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro M
    let P : Span X Y := ⟨fun x y => Fin (M x y).toNat, fun _ _ => inferInstance⟩
    let Q : Span X Y := ⟨fun x y => Fin (-M x y).toNat, fun _ _ => inferInstance⟩
    refine ⟨P, Q, ?_⟩
    apply Matrix.ext
    intro x y
    change (Fintype.card (Fin (M x y).toNat) : ℤ) -
      Fintype.card (Fin (-M x y).toNat) = M x y
    rw [Fintype.card_fin, Fintype.card_fin]
    omega
  · intro P Q R S
    constructor
    · intro h x y
      have e := congrArg (fun M : Matrix X Y ℤ => M x y) h
      change (Fintype.card (P.fiber x y) : ℤ) - Fintype.card (Q.fiber x y) =
        (Fintype.card (R.fiber x y) : ℤ) - Fintype.card (S.fiber x y) at e
      apply Fintype.card_eq.mp
      change Fintype.card (P.fiber x y ⊕ S.fiber x y) =
        Fintype.card (R.fiber x y ⊕ Q.fiber x y)
      rw [Fintype.card_sum, Fintype.card_sum]
      omega
    · intro h
      apply Matrix.ext
      intro x y
      have e := Fintype.card_eq.mpr (h x y)
      change Fintype.card (P.fiber x y ⊕ S.fiber x y) =
        Fintype.card (R.fiber x y ⊕ Q.fiber x y) at e
      rw [Fintype.card_sum, Fintype.card_sum] at e
      change (Fintype.card (P.fiber x y) : ℤ) - Fintype.card (Q.fiber x y) =
        (Fintype.card (R.fiber x y) : ℤ) - Fintype.card (S.fiber x y)
      omega
  · intro P Q R S
    unfold value
    rw [plus, plus, times, times, times, times, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
