import OMAStatements.S_mo_478117
import Mathlib
-- Credit: @pankajarm

namespace OMA.X478117

theorem six {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (g : B →+ C) (h : C →+ D)
    (tB : B →+ B) (tC : C →+ C) (lB : B →+ C) (lC : C →+ D)
    (htC : Function.Injective tC)
    (hfg : ∀ a, g (f a) = 0)
    (hgB : ∀ b, g (tB b) = tC (g b + lB b))
    (x : B) (y : C) (hc : OMA.S_mo_478117.coneCycle g (h + lC) tC x y) :
    (OMA.S_mo_478117.coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range) := by
  constructor
  · rintro ⟨a, b, hx, -⟩
    exact ⟨a, b, by rw [hx]; abel⟩
  · rintro ⟨a, b, hb⟩
    refine ⟨a, b, ?_, ?_⟩
    · rw [hb]; abel
    · have hx : x = f a + tB b := by rw [hb]; abel
      have h1 := hc.1
      rw [hx, map_add, hfg, zero_add, hgB] at h1
      apply htC
      show tC y = tC (-(g b + lB b))
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h1)

end OMA.X478117

theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC htC htD hfg hgh hfA hgB hhC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have h1 := hfg (tA a)
    rw [hfA, hgB] at h1
    have h2 : g (f a + lA a) + lB (f a + lA a) = 0 := htC (by rw [h1, map_zero])
    simpa using h2
  · intro b
    have h1 := hgh (tB b)
    rw [hgB, hhC] at h1
    have h2 : h (g b + lB b) + lC (g b + lB b) = 0 := htD (by rw [h1, map_zero])
    simpa using h2
  · intro a; exact ⟨f a + lA a, (hfA a).symm⟩
  · intro b; exact ⟨g b + lB b, (hgB b).symm⟩
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      have hz : h c + lC c = 0 := by
        apply htD
        rw [← hhC, hc, hgh, map_zero]
      refine ⟨-c, ⟨by rw [map_neg, hc]; abel, by simp only [AddMonoidHom.add_apply, map_neg]; rw [hz, neg_zero]⟩, ?_⟩
      rintro y ⟨hy, -⟩
      apply htC
      rw [map_neg, hc]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hy)
    · rintro ⟨y, ⟨hy, -⟩, -⟩
      exact ⟨-y, by rw [map_neg]; exact neg_eq_of_add_eq_zero_left hy⟩
  · intro x y hc
    exact OMA.X478117.six f g h tB tC lB lC htC hfg hgB x y hc
  · intro x y x' y' hc hc'
    have hc2 : OMA.S_mo_478117.coneCycle g (h + lC) tC (x - x') (y - y') := by
      refine ⟨?_, ?_⟩
      · rw [map_sub, map_sub]
        have := hc.1; have := hc'.1
        calc g x - g x' + (tC y - tC y') = (g x + tC y) - (g x' + tC y') := by abel
          _ = 0 := by rw [hc.1, hc'.1, sub_zero]
      · rw [map_sub, hc.2, hc'.2, sub_zero]
    exact OMA.X478117.six f g h tB tC lB lC htC hfg hgB (x - x') (y - y') hc2
