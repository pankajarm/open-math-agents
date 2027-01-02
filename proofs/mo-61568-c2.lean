import OMAStatements.S_mo_61568_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

open OMA.S_mo_61568_c2

private theorem firstSwap {G : Type} (r : G → Plane ≃ₗ[ℂ] Plane)
    (hir : irreducible r) (t : Plane → Plane → Plane → ℂ) (ht : trilinear t)
    (inv : ∀ g x y z, t (r g x) (r g y) (r g z) = t x y z) :
    ∀ x y z, t x y z = t y x z := by
  obtain ⟨l,m,n⟩ := ht
  let u : Plane := (1,0)
  let v : Plane := (0,1)
  let f := fun z => t u v z - t v u z
  have lin (a b : ℂ) (x y : Plane) :
      f (a • x + b • y) = a * f x + b * f y := by
    dsimp only [f]
    rw [n,n]
    ring
  have dec (x : Plane) : x.1 • u + x.2 • v = x := by
    simp [u,v]
  have expand (x y z : Plane) : t x y z =
      x.1 * (y.1*t u u z + y.2*t u v z) + x.2 * (y.1*t v u z + y.2*t v v z) := by
    calc
      _ = t (x.1 • u + x.2 • v) (y.1 • u + y.2 • v) z := by rw [dec,dec]
      _ = _ := by rw [l,m,m]
  have factor (x y z : Plane) :
      t x y z - t y x z = (x.1*y.2 - x.2*y.1) * f z := by
    rw [expand,expand y x]
    dsimp only [f]
    ring
  have hz : f 0 = 0 := by simpa using lin 0 0 u v
  have stable (g : G) (z : Plane) (h : f z = 0) : f (r g z) = 0 := by
    obtain ⟨x,hx⟩ := (r g).surjective u
    obtain ⟨y,hy⟩ := (r g).surjective v
    change t u v (r g z) - t v u (r g z) = 0
    rw [← hx, ← hy, inv, inv, factor, h, mul_zero]
  have allzero : ∀ z, f z = 0 := by
    rcases hir (fun z => f z = 0) hz
      (fun a b x y hx hy => by rw [lin,hx,hy]; ring) stable with h | h
    · have e := h (f v • u + (-f u) • v) (by rw [lin]; ring)
      have hv : f v = 0 := by simpa [u,v] using congrArg Prod.fst e
      have hu : f u = 0 := by simpa [u,v] using congrArg Prod.snd e
      intro z
      calc
        _ = f (z.1 • u + z.2 • v) := by rw [dec]
        _ = _ := by rw [lin,hu,hv]; ring
    · exact h
  intro x y z
  exact sub_eq_zero.mp (by rw [factor, allzero, mul_zero])

theorem OMA.solution : type_of% @OMA.S_mo_61568_c2.main := by
  intro G r hir t ht inv x y z
  refine ⟨firstSwap r hir t ht inv x y z, ?_⟩
  have hr : trilinear (fun p q w => t w p q) :=
    ⟨fun a b e f i j => ht.2.1 a b e f j i,
     fun a b e f i j => ht.2.2 a b e f j i,
     fun a b e f i j => ht.1 a b e f i j⟩
  exact firstSwap r hir _ hr (fun g i j k => inv g k i j) y z x
