import OMAStatements.S_mo_386732_c2
import Mathlib

namespace W4cMo386732

open WeierstrassCurve.Affine

/-- Points over a finite field form a finite set. -/
theorem point_finite {K : Type} [Field K] [Finite K] (V : WeierstrassCurve.Affine K) :
    Finite V.Point := by
  let e : V.Point → Option (K × K) := fun P => match P with
    | .zero => none
    | .some x y _ => Option.some (x, y)
  apply Finite.of_injective e
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [e] at h
  · simp [e] at h
  · simp only [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

end W4cMo386732

open WeierstrassCurve.Affine W4cMo386732 in
theorem OMA.solution : type_of% @OMA.S_mo_386732_c2.main := by
  intro F _ _ W _ P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · exact IsOfFinAddOrder.zero
  · let K : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {x, y}
    have hfd : FiniteDimensional F K :=
      IntermediateField.finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral x)
        (Algebra.IsIntegral.isIntegral y)
    have hfin : Finite K := Module.finite_of_finite F
    let x' : K := ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩
    let y' : K := ⟨y, IntermediateField.subset_adjoin F _ (by simp)⟩
    let f : K →ₐ[F] AlgebraicClosure F := K.val
    have h' : (W⁄K).Nonsingular x' y' :=
      (W.baseChange_nonsingular (f := f) f.injective x' y').mp h
    have := point_finite (W⁄K)
    have hQ : IsOfFinAddOrder (Point.some x' y' h') := isOfFinAddOrder_of_finite _
    have hmap := (Point.map (W' := W) f).isOfFinAddOrder hQ
    rw [Point.map_some] at hmap
    exact hmap
