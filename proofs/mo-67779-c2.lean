import OMAStatements.S_mo_67779_c2
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

open OMA.S_mo_67779_c2

variable {R K : Type} [CommRing R] [Fintype R] [Field K]

private theorem eval_conv (A B : R → K) (χ : AddChar R K) :
    evaluate (conv A B) χ = evaluate A χ * evaluate B χ := by
  unfold evaluate conv
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_bijective (x + ·) (AddGroup.addLeft_bijective x) _ _ ?_
  intro y
  rw [add_sub_cancel_left, χ.map_add_eq_mul]
  ac_rfl

private theorem recover (A : R → K) (ψ : AddChar R K) (h : ψ.IsPrimitive) (z : R) :
    ∑ a, evaluate A (ψ.mulShift a) * ψ (a * -z) = A z * Fintype.card R := by
  classical
  unfold evaluate
  simp only [AddChar.mulShift_apply, Finset.sum_mul, mul_assoc,
    ← ψ.map_add_eq_mul, ← mul_add, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun b => AddChar.sum_mulShift b h, sub_eq_zero]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_67779_c2.main := by
  intro p hp n F K _ _ _ ι P A B ψ hψ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h z
    have hc : (Fintype.card (Layer p n) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply mul_right_cancel₀ hc
    change (ι ∘ P) z * _ = _
    rw [← recover _ ψ hψ, ← recover _ ψ hψ]
    simp_rw [eval_conv, h]
  · intro h χ
    have hf : ι ∘ P = conv A B := funext h
    rw [hf, eval_conv]
  · intro σ u v huv ha hb z
    unfold conv
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ha, hb, mul_mul_mul_comm, huv, one_mul]
