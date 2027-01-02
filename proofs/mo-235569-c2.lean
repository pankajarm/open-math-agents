import OMAStatements.S_mo_235569_c2
import Mathlib

namespace W235569

open Polynomial OMA.S_mo_235569_c2

lemma twiso_iff (A : Type) [CommRing A] (γ δ : A ≃+* A) : TwIso A γ δ ↔ γ = δ := by
  constructor
  · rintro ⟨f, hl, hr⟩
    set u := f 1 with hu
    have hf : ∀ x, f x = x * u := by
      intro x
      have := hl x 1
      rw [mul_one] at this
      exact this
    obtain ⟨a, ha⟩ := f.surjective 1
    have hau : a * u = 1 := by rw [← hf, ha]
    ext b
    have h1 := hr 1 b
    rw [one_mul, hf, hf, one_mul, mul_comm u] at h1
    have : (γ b - δ b) * u = 0 := by rw [sub_mul, h1, sub_self]
    have h2 : (γ b - δ b) = (γ b - δ b) * u * a := by
      rw [mul_assoc, mul_comm u a, hau, mul_one]
    rw [this, zero_mul, sub_eq_zero] at h2
    exact h2
  · rintro rfl
    exact ⟨AddEquiv.refl A, fun a x => rfl, fun x b => rfl⟩

end W235569

open Polynomial OMA.S_mo_235569_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_235569_c2.main := by
  refine ⟨W235569.twiso_iff, fun k _ h2 => ?_⟩
  let α : k[X] ≃+* k[X] := (algEquivAevalXAddC (1 : k)).toRingEquiv
  let β : k[X] ≃+* k[X] := (algEquivAevalNegX (R := k)).toRingEquiv
  have hne : α.trans β ≠ β.trans α := by
    intro h
    have hX := congrArg (fun e : k[X] ≃+* k[X] => (e X).coeff 0) h
    simp [α, β, algEquivAevalXAddC_apply, algEquivAevalNegX_apply] at hX
    apply h2
    linear_combination hX
  refine ⟨α, β, hne, fun h => hne ((W235569.twiso_iff _ _ _).1 h)⟩
