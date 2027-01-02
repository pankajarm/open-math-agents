import OMAStatements.S_mo_181272_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_181272_c2

variable {K : Type} [CommRing K]

private def rotate (x : Plane K) : Plane K := (-x.2,x.1)
private def sizeSq (x : Plane K) : K := x.1 ^ 2 + x.2 ^ 2

private lemma rot_area (x : Plane K) : area x (rotate x) = sizeSq x := by
  unfold area rotate sizeSq
  dsimp
  ring

private lemma rot_delta (t a s u : Plane K) :
    delta t a (rotate s) (rotate u) = rotate (delta t a s u) := by
  simp only [delta, cmul, rotate, Prod.mk.injEq]
  constructor <;> ring

variable [LinearOrder K] [IsStrictOrderedRing K]

private lemma size_nonneg (x : Plane K) : 0 ≤ sizeSq x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma of_size_zero (x : Plane K) (h : sizeSq x = 0) : x = (0,0) := by
  unfold sizeSq at h
  have e : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have f : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact Prod.ext (sq_eq_zero_iff.mp e) (sq_eq_zero_iff.mp f)

private lemma prod_zero (x y : Plane K) (h : sizeSq (cmul x y) = 0)
    (hy : y ≠ (0,0)) : x = (0,0) := by
  have e : sizeSq (cmul x y) = sizeSq x * sizeSq y := by
    simp only [sizeSq, cmul]
    ring
  rw [e] at h
  exact of_size_zero x ((mul_eq_zero.mp h).resolve_right (fun H => hy (of_size_zero y H)))

theorem OMA.solution : type_of% @OMA.S_mo_181272_c2.main := by
  intro K _ _ _ t a b v
  constructor
  · intro h
    have hp := h (rotate v.1, rotate v.2.1, rotate v.2.2)
    simp only [pull, rot_delta, rot_area] at hp
    have ha := size_nonneg v.2.1
    have hb := size_nonneg v.2.2
    have hc := size_nonneg (delta t a v.1 v.2.1)
    have hd := size_nonneg (delta t b v.1 v.2.2)
    have e := of_size_zero v.2.1 (by linarith)
    have f := of_size_zero v.2.2 (by linarith)
    refine ⟨e, f, ?_⟩
    by_cases s : v.1 = (0,0)
    · exact Or.inl s
    have h₁ : sizeSq (delta t a v.1 v.2.1) = 0 := by linarith
    have h₂ : sizeSq (delta t b v.1 v.2.2) = 0 := by linarith
    rw [e] at h₁
    rw [f] at h₂
    right
    constructor
    · apply prod_zero a v.1 _ s
      simpa [delta, cmul] using h₁
    · apply prod_zero b v.1 _ s
      simpa [delta, cmul] using h₂
  · rintro ⟨e, f, (s | ⟨rfl, rfl⟩)⟩ w
    · simp [pull, area, delta, cmul, e, f, s]
    · simp [pull, area, delta, cmul, e, f]
