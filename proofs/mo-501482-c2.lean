import OMAStatements.S_mo_501482_c2
import Mathlib

namespace W2P501482
open OMA.S_mo_501482_c2

theorem general (D : ConeMap) (h1 : LeftAdjointable D.f D.g₁ D.a₁ D.a₁')
    (h2 : LeftAdjointable D.f D.g₂ D.a₂ D.a₂') :
    (LeftAdjointable D.f (limMap D) (coneMap D) (coneMap' D) ↔
      ∃ L : Lim' D → Lim D, GaloisConnection L (limMap D)) := by
  constructor
  · rintro ⟨_, F, L, _, hL, _⟩
    exact ⟨L, hL⟩
  · rintro ⟨L, hL⟩
    obtain ⟨_, F, F1, hF, hF1, m1⟩ := h1
    obtain ⟨_, F0, F2, hF0, hF2, m2⟩ := h2
    have hFF : ∀ x, F0 x = F x := fun x => hF0.l_unique hF (fun _ => rfl)
    have mono' : Monotone (coneMap' D) := by
      intro x y h
      show (D.a₁' x, D.a₂' x) ≤ (D.a₁' y, D.a₂' y)
      exact ⟨D.a₁'.monotone h, D.a₂'.monotone h⟩
    have comm : ∀ x, limMap D (coneMap D x) = coneMap' D (D.f x) := fun x =>
      Subtype.ext (Prod.ext (D.nat₁ x).symm (D.nat₂ x).symm)
    refine ⟨funext fun x => comm x, F, L, hF, hL, funext fun x' => ?_⟩
    show L (coneMap' D x') = coneMap D (F x')
    apply le_antisymm
    · rw [hL, comm]
      exact mono' (hF.le_u_l x')
    · have key := hL.le_u_l (coneMap' D x')
      have k1 : D.a₁' x' ≤ D.g₁ (L (coneMap' D x')).1.1 := key.1
      have k2 : D.a₂' x' ≤ D.g₂ (L (coneMap' D x')).1.2 := key.2
      have e1 : F1 (D.a₁' x') = D.a₁ (F x') := congrFun m1 x'
      have e2 : F2 (D.a₂' x') = D.a₂ (F0 x') := congrFun m2 x'
      rw [hFF] at e2
      show (D.a₁ (F x'), D.a₂ (F x')) ≤ (L (coneMap' D x')).1
      refine ⟨?_, ?_⟩
      · rw [← e1]
        exact (hF1 _ _).mpr k1
      · rw [← e2]
        exact (hF2 _ _).mpr k2

/-- The lower adjoint of the middle component. -/
def low (i : Fin 3) : Bool := decide (1 ≤ i)

def ex : ConeMap where
  A := Unit
  B₁ := Unit
  B₂ := Bool
  B₃ := Bool
  A' := Unit
  B₁' := Unit
  B₂' := Fin 3
  B₃' := Bool
  a₁ := OrderHom.id
  a₂ := OrderHom.const _ false
  s₁ := OrderHom.const _ false
  s₂ := OrderHom.id
  a₁' := OrderHom.id
  a₂' := OrderHom.const _ 0
  s₁' := OrderHom.const _ false
  s₂' := ⟨fun i => decide (2 ≤ i), by intro a b h; revert a b; decide⟩
  f := OrderHom.id
  g₁ := OrderHom.id
  g₂ := ⟨fun b => if b then 2 else 0, by intro a b h; revert a b; decide⟩
  g₃ := OrderHom.id
  cone := fun _ => rfl
  cone' := fun _ => rfl
  nat₁ := fun _ => rfl
  nat₂ := fun _ => rfl
  nat₃ := fun _ => rfl
  nat₄ := by intro x; cases x <;> rfl

theorem gcUnit : GaloisConnection (fun x : Unit => x) (fun x : Unit => x) := fun _ _ => Iff.rfl

theorem gcLow : GaloisConnection low (fun b : Bool => if b then (2 : Fin 3) else 0) := by
  intro i b
  revert i b
  decide

theorem counter : LeftAdjointable ex.f ex.g₁ ex.a₁ ex.a₁' ∧ LeftAdjointable ex.f ex.g₂ ex.a₂ ex.a₂' ∧
        LeftAdjointable ex.f ex.g₃ (ex.s₁ ∘ ex.a₁) (ex.s₁' ∘ ex.a₁') ∧
          ¬ LeftAdjointable ex.f (limMap ex) (coneMap ex) (coneMap' ex) := by
  refine ⟨⟨rfl, fun x => x, fun x => x, gcUnit, gcUnit, rfl⟩,
    ⟨rfl, fun x => x, low, gcUnit, gcLow, rfl⟩,
    ⟨rfl, fun x => x, fun x : Bool => x, gcUnit, fun _ _ => Iff.rfl, rfl⟩, ?_⟩
  rintro ⟨_, F, F', _, gc, _⟩
  let y : Lim' ex := ⟨(((), (1 : Fin 3)) : Unit × Fin 3), rfl⟩
  have key : (1 : Fin 3) ≤ ex.g₂ (F' y).1.2 := (gc.le_u_l y).2
  have hb : (F' y).1.2 = false := (F' y).2.symm
  rw [hb] at key
  exact absurd key (by show ¬ ((1 : Fin 3) ≤ 0); decide)

end W2P501482

theorem OMA.solution : type_of% @OMA.S_mo_501482_c2.main :=
  ⟨W2P501482.general, W2P501482.ex, W2P501482.counter⟩
