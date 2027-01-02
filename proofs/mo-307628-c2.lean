import OMAStatements.S_mo_307628_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_307628_c2

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private def sumN (N : V →ₗ[K] V) (f : Nat → V) : Nat → Nat → V
  | 0, _ => 0
  | n+1, i => f i + N (sumN N f n (i+1))

private theorem lastTerm (N : V →ₗ[K] V) (f : Nat → V) (n i : Nat) :
    sumN N f (n+1) i = sumN N f n i + power N n (f (i+n)) := by
  induction n generalizing i with
  | zero => simp [sumN, power]
  | succ n ih =>
    rw [sumN, ih, map_add, ← add_assoc, power]
    rw [show i + 1 + n = i + (n + 1) by omega]
    rfl

private theorem uniqueTail (N : V →ₗ[K] V) (f u : Nat → V)
    (h : ∀ i, f i = u i - N (u (i+1))) (n i : Nat) :
    u i = sumN N f n i + power N n (u (i+n)) := by
  induction n generalizing i with
  | zero => simp [sumN, power]
  | succ n ih =>
    rw [sumN, power, add_assoc, ← map_add, show i + (n + 1) = i + 1 + n by omega,
      ← ih (i+1), h, sub_add_cancel]

private def unpack (p : V × (Nat → V)) : Nat → V
  | 0 => p.1
  | i+1 => p.2 i

private theorem resolve (N : V →ₗ[K] V) (n : Nat) (nil : ∀ x, power N n x = 0) :
    resolution N := by
  have ex (f : Nat → V) : ∃! p, normal N f p := by
    let u := sumN N f n
    have recu (i) : f i = u i - N (u (i+1)) := by
      have e := lastTerm N f n i
      rw [nil, add_zero, sumN] at e
      exact (eq_sub_iff_add_eq).2 e
    refine ⟨(u 0, fun i => u (i+1)), ⟨recu 0, fun i => recu (i+1)⟩, ?_⟩
    intro p hp
    have t : ∀ i, f i = unpack p i - N (unpack p (i+1)) := by
      intro i
      cases i with
      | zero => exact hp.1
      | succ i => exact hp.2 i
    have eq (i) : unpack p i = u i := by
      simpa [nil, u] using uniqueTail N f (unpack p) t n i
    exact Prod.ext (eq 0) (funext (fun i => eq (i+1)))
  refine ⟨ex, ?_⟩
  intro f p q hp hq
  have h : normal N (shift f) (N p.1, unpack p) := by
    constructor
    · simp [shift, unpack]
    · intro i
      cases i with
      | zero => exact hp.1
      | succ i => exact hp.2 i
  exact congrArg Prod.fst ((ex (shift f)).unique hq h)

private theorem dualPower (N : V →ₗ[K] V) (n : Nat) (φ : V →ₗ[K] K) (v : V) :
    power (transpose N) n φ v = φ (power N n v) := by
  have comm (m) (x) : power N m (N x) = N (power N m x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [power, ih, power]
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change power (transpose N) n φ (N v) = _
    rw [ih, comm, power]

theorem OMA.solution : type_of% @OMA.S_mo_307628_c2.main := by
  intro K V _ _ _ N n h
  refine ⟨resolve N n h, resolve (transpose N) n ?_⟩
  intro φ
  apply LinearMap.ext
  intro v
  rw [dualPower, h, map_zero]
  rfl
