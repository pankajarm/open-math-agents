import OMAStatements.S_mo_342809_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CottonComponents

open OMA.S_mo_342809_c2 Axis

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem projected (C : Three F) : Hook C ↔ hookProjection C = C := by
  constructor
  · rintro ⟨s, h⟩
    funext i j k
    unfold hookProjection
    linarith only [s i j k, h i j k, h j i k]
  · intro e
    rw [← e]
    constructor <;> intro i j k <;> unfold hookProjection <;> ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem schoutenSymm {D : Three F} (h : RicciData D) (i j k : Axis) :
    schoutenDeriv D i j k = schoutenDeriv D i k j := by
  unfold schoutenDeriv
  simp only [h.1 i j k, eq_comm (a := j) (b := k)]

private theorem imageForward {D : Three F} (h : RicciData D) :
    Hook (cotton D) ∧ ∀ j, contraction (cotton D) j = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j k
    unfold cotton
    ring
  · intro i j k
    unfold cotton
    linarith only [schoutenSymm h i j k, schoutenSymm h j k i, schoutenSymm h k i j]
  · intro j
    have hb := h.2 j
    unfold contraction at hb
    cases j <;> simp [contraction, cotton, schoutenDeriv, scalarDeriv] at hb ⊢ <;>
      linarith only [hb]

/-- Splitting of antisymmetrization on the contraction-free hook. -/
private def liftRicci (C : Three F) : Three F := fun i j k => (C i j k + C i k j) / 3

private theorem imageIff (C : Three F) :
    IsCotton C ↔ Hook C ∧ ∀ j, contraction C j = 0 := by
  constructor
  · rintro ⟨D, hd, rfl⟩
    exact imageForward hd
  · rintro ⟨⟨s, h⟩, tr⟩
    have ht (i : Axis) : scalarDeriv (liftRicci C) i = 0 := by
      have a := tr i
      unfold contraction at a
      unfold scalarDeriv liftRicci
      linarith only [a, s i x x, s i y y, s i z z]
    refine ⟨liftRicci C, ⟨?_, ?_⟩, ?_⟩
    · intro i j k
      unfold liftRicci
      rw [add_comm]
    · intro j
      rw [ht]
      have a := tr j
      unfold contraction at a
      unfold contraction liftRicci
      linarith only [a, s x x j, s y y j, s z z j]
    · funext i j k
      simp only [cotton, schoutenDeriv, ht, zero_div, ite_self, sub_zero]
      unfold liftRicci
      linarith only [s i j k, s i k j, h i j k]

private theorem recover {C : Three F} (h : Hook C) : unstar (york C) = C := by
  funext i j k
  have a := h.1 i j k
  cases i <;> cases j <;> simp [unstar, york] <;> linarith only [a]

private theorem duality (Y : Two F) : IsCotton (unstar Y) ↔ SymTraceFree Y := by
  rw [imageIff]
  constructor
  · rintro ⟨⟨_, cyc⟩, tr⟩
    refine ⟨?_, ?_⟩
    · have a := tr x
      have b := tr y
      have c := tr z
      simp [contraction, unstar] at a b c
      intro i j
      cases i <;> cases j <;> first | rfl | linarith only [a,b,c]
    · simpa [unstar] using cyc y z x
  · rintro ⟨sy, tr⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j k
      cases i <;> cases j <;> simp [unstar]
    · intro i j k
      cases i <;> cases j <;> cases k <;> simp [unstar] <;> linarith only [tr]
    · intro j
      cases j <;> simp [contraction, unstar] <;>
        linarith only [sy x y, sy y z, sy z x]

private theorem result : type_of% @OMA.S_mo_342809_c2.main := by
  intro K _ _ _
  refine ⟨projected, imageIff, ?_, ?_⟩
  · intro C hc
    have e := recover ((imageIff C).mp hc).1
    exact ⟨(duality _).mp (e.symm ▸ hc), e⟩
  · intro Y hy
    refine ⟨(duality _).mpr hy, ?_⟩
    funext i k
    cases i <;> rfl

end CottonComponents

theorem OMA.solution : type_of% @OMA.S_mo_342809_c2.main := CottonComponents.result
