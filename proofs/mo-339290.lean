import OMAStatements.S_mo_339290
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open OMA.S_mo_339290

namespace OMA_mo_339290

private lemma assoc_add_zero (R : AssocAlg) (x : R.A) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma assoc_neg_add (R : AssocAlg) (x : R.A) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma assoc_zero_mul (R : AssocAlg) (x : R.A) : R.mul R.zero x = R.zero := by
  have h : R.add (R.mul R.zero x) (R.mul R.zero x) = R.mul R.zero x := by
    rw [← R.right_distrib, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul R.zero x))) h
  rw [R.add_assoc, R.add_neg, assoc_add_zero] at h2
  exact h2

private lemma assoc_mul_zero (R : AssocAlg) (x : R.A) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul x R.zero))) h
  rw [R.add_assoc, R.add_neg, assoc_add_zero] at h2
  exact h2

private abbrev toRing (R : AssocAlg) : Ring R.A :=
  letI : Zero R.A := ⟨R.zero⟩
  letI : Add R.A := ⟨R.add⟩
  letI : Neg R.A := ⟨R.neg⟩
  { add := R.add
    add_assoc := R.add_assoc
    zero := R.zero
    zero_add := R.zero_add
    add_zero := assoc_add_zero R
    nsmul := nsmulRec
    neg := R.neg
    sub := R.sub
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := zsmulRec
    neg_add_cancel := assoc_neg_add R
    add_comm := R.add_comm
    mul := R.mul
    left_distrib := R.left_distrib
    right_distrib := R.right_distrib
    zero_mul := assoc_zero_mul R
    mul_zero := assoc_mul_zero R
    mul_assoc := R.mul_assoc
    one := R.one
    one_mul := R.one_mul
    mul_one := R.mul_one }

private lemma isCocycle0_iff {R : AssocAlg} (a : R.A) :
    IsCocycle0 R a ↔ ∀ x : R.A, R.mul a x = R.mul x a := by
  let _ : Ring R.A := toRing R
  constructor
  · intro h x; exact sub_eq_zero.mp (h x)
  · intro h x; exact sub_eq_zero.mpr (h x)

private lemma isCocycle1_iff {R : AssocAlg} (f : Cochain1 R) :
    IsCocycle1 R f ↔ ∀ x y : R.A, f.toFun (R.mul x y) = R.add (R.mul x (f.toFun y)) (R.mul (f.toFun x) y) := by
  let _ : Ring R.A := toRing R
  constructor
  · intro h x y
    have hxy : x * f.toFun y - f.toFun (x * y) + f.toFun x * y = 0 := h x y
    have h1 := congrArg (fun t => t + f.toFun (x * y)) hxy
    rw [zero_add] at h1
    have h2 : x * f.toFun y - f.toFun (x * y) + f.toFun x * y + f.toFun (x * y) =
        x * f.toFun y + f.toFun x * y := by abel
    rw [h2] at h1
    exact h1.symm
  · intro h x y
    have hxy : f.toFun (x * y) = x * f.toFun y + f.toFun x * y := h x y
    show x * f.toFun y - f.toFun (x * y) + f.toFun x * y = 0
    rw [hxy]
    abel

-- ============================================================================
-- Part 1: Hochschild cochain complex & multiplication-bracket identity
-- ============================================================================

private lemma part1 (R : AssocAlg) :
    (∀ a : R.A, ∀ x y : R.A,
      R.add (R.sub (R.mul x (delta0Fn R a y)) (delta0Fn R a (R.mul x y)))
            (R.mul (delta0Fn R a x) y) = R.zero) ∧
    (∀ f : Cochain1 R, ∀ x y z : R.A,
      R.sub
        (R.add (R.sub (R.mul x (delta1Fn R f y z)) (delta1Fn R f (R.mul x y) z))
               (delta1Fn R f x (R.mul y z)))
        (R.mul (delta1Fn R f x y) z) = R.zero) ∧
    (∀ f : Cochain1 R, ∀ x y : R.A,
      delta1Fn R f x y = R.neg (gBracket12Fn R f (multCochain R) x y)) := by
  let _ : Ring R.A := toRing R
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    show x * (a * y - y * a) - (a * (x * y) - x * y * a) + (a * x - x * a) * y = 0
    noncomm_ring
  · intro f x y z
    show x * (y * f.toFun z - f.toFun (y * z) + f.toFun y * z) -
        (x * y * f.toFun z - f.toFun (x * y * z) + f.toFun (x * y) * z) +
        (x * f.toFun (y * z) - f.toFun (x * (y * z)) + f.toFun x * (y * z)) -
        (x * f.toFun y - f.toFun (x * y) + f.toFun x * y) * z = 0
    rw [mul_assoc x y z]
    noncomm_ring
  · intro f x y
    show x * f.toFun y - f.toFun (x * y) + f.toFun x * y =
      -(f.toFun (x * y) - f.toFun x * y - x * f.toFun y)
    abel

-- ============================================================================
-- Part 2: Derived-Hom degree-0 identification Hom_{A^e}(A, A) ≃ HH^0(A, A)
-- ============================================================================

private lemma part2 (R : AssocAlg) :
    (∃ e : BimodEnd R ≃ { z : R.A // IsCocycle0 R z },
      (∀ φ : BimodEnd R, (e φ).val = φ.toFun R.one) ∧
      (∀ z : { z : R.A // IsCocycle0 R z }, ∀ x : R.A,
        (e.symm z).toFun x = R.mul z.val x)) ∧
    (∀ φ ψ : BimodEnd R, compBimodEnd φ ψ = compBimodEnd ψ φ) := by
  let _ : Ring R.A := toRing R
  have hphi_eq : ∀ (φ : BimodEnd R) (x : R.A), φ.toFun x = R.mul (φ.toFun R.one) x := by
    intro φ x
    have h := φ.map_right R.one x
    rw [R.one_mul] at h
    exact h
  have hphi_comm : ∀ (φ : BimodEnd R) (x : R.A), R.mul (φ.toFun R.one) x = R.mul x (φ.toFun R.one) := by
    intro φ x
    have h1 := φ.map_right R.one x
    have h2 := φ.map_left x R.one
    rw [R.one_mul] at h1
    rw [R.mul_one] at h2
    exact h1.symm.trans h2
  let e : BimodEnd R ≃ { z : R.A // IsCocycle0 R z } := {
    toFun := fun φ => ⟨φ.toFun R.one, (isCocycle0_iff _).mpr (hphi_comm φ)⟩
    invFun := fun z => {
      toFun := fun x => R.mul z.val x
      map_left := fun a x => by
        have hz : R.mul z.val a = R.mul a z.val := (isCocycle0_iff z.val).mp z.2 a
        rw [← R.mul_assoc, hz, R.mul_assoc]
      map_right := fun x b => (R.mul_assoc z.val x b).symm
    }
    left_inv := fun φ => by
      cases φ with | mk f hl hr =>
      dsimp only
      congr; funext x
      exact (hphi_eq ⟨f, hl, hr⟩ x).symm
    right_inv := fun z => by
      apply Subtype.ext
      exact R.mul_one z.val
  }
  refine ⟨⟨e, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro φ ψ
  have hf_eq : ∀ x, φ.toFun x = R.mul (φ.toFun R.one) x := hphi_eq φ
  have hg_eq : ∀ x, ψ.toFun x = R.mul (ψ.toFun R.one) x := hphi_eq ψ
  have hfc : R.mul (φ.toFun R.one) (ψ.toFun R.one) = R.mul (ψ.toFun R.one) (φ.toFun R.one) :=
    hphi_comm φ (ψ.toFun R.one)
  cases φ; cases ψ
  dsimp only [compBimodEnd]
  congr; funext x
  dsimp only at hf_eq hg_eq hfc
  rw [hg_eq x, hf_eq (R.mul _ x), hf_eq x, hg_eq (R.mul _ x), ← R.mul_assoc, ← R.mul_assoc, hfc]

-- ============================================================================
-- Part 3: Gerstenhaber Lie structure & cohomology descent
-- ============================================================================

private lemma part3 (R : AssocAlg) :
    (∀ f : Cochain1 R, IsCocycle1 R f → ∀ z : R.A, IsCocycle0 R z →
      IsCocycle0 R (f.toFun z)) ∧
    (∀ a z : R.A, IsCocycle0 R z → delta0Fn R a z = R.zero) ∧
    (∀ f g : Cochain1 R, IsCocycle1 R f → IsCocycle1 R g →
      ∀ x y : R.A,
        R.add (R.sub (R.mul x (gBracket11Fn R f g y)) (gBracket11Fn R f g (R.mul x y)))
              (R.mul (gBracket11Fn R f g x) y) = R.zero) ∧
    (∀ f : Cochain1 R, IsCocycle1 R f → ∀ a x : R.A,
      R.sub (f.toFun (delta0Fn R a x)) (delta0Fn R a (f.toFun x)) =
        delta0Fn R (f.toFun a) x) ∧
    (∀ f g : Cochain1 R, ∀ x : R.A,
      R.add (gBracket11Fn R f g x) (gBracket11Fn R g f x) = R.zero) ∧
    (∀ f g h : Cochain1 R, ∀ x : R.A,
      R.add
        (R.add
          (R.sub (f.toFun (gBracket11Fn R g h x)) (gBracket11Fn R g h (f.toFun x)))
          (R.sub (g.toFun (gBracket11Fn R h f x)) (gBracket11Fn R h f (g.toFun x))))
        (R.sub (h.toFun (gBracket11Fn R f g x)) (gBracket11Fn R f g (h.toFun x))) = R.zero) ∧
    (∀ f : Cochain1 R, IsCocycle1 R f → ∀ μ : Cochain2 R, IsCocycle2 R μ →
      ∀ x y z : R.A,
        R.sub
          (R.add (R.sub (R.mul x (gBracket12Fn R f μ y z))
                        (gBracket12Fn R f μ (R.mul x y) z))
                 (gBracket12Fn R f μ x (R.mul y z)))
          (R.mul (gBracket12Fn R f μ x y) z) = R.zero) ∧
    (∀ f g : Cochain1 R, IsCocycle1 R f → ∀ x y : R.A,
      R.sub (R.sub (f.toFun (delta1Fn R g x y)) (delta1Fn R g (f.toFun x) y))
            (delta1Fn R g x (f.toFun y)) =
        R.add (R.sub (R.mul x (gBracket11Fn R f g y)) (gBracket11Fn R f g (R.mul x y)))
              (R.mul (gBracket11Fn R f g x) y)) := by
  let _ : Ring R.A := toRing R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (3.1) f(z) ∈ Z(A)
    intro f hf z hz
    have hf' := (isCocycle1_iff f).mp hf
    have hz' := (isCocycle0_iff z).mp hz
    apply (isCocycle0_iff _).mpr
    intro x
    have h1 := congrArg f.toFun (hz' x)
    rw [hf' z x, hf' x z] at h1
    have h2 : z * f.toFun x = f.toFun x * z := hz' (f.toFun x)
    show f.toFun z * x = x * f.toFun z
    have h3 : z * f.toFun x + f.toFun z * x = x * f.toFun z + f.toFun x * z := h1
    rw [h2] at h3
    have h4 : f.toFun x * z + f.toFun z * x - f.toFun x * z =
        x * f.toFun z + f.toFun x * z - f.toFun x * z := congrArg (fun t => t - f.toFun x * z) h3
    have hL : f.toFun x * z + f.toFun z * x - f.toFun x * z = f.toFun z * x := by abel
    have hR : x * f.toFun z + f.toFun x * z - f.toFun x * z = x * f.toFun z := by abel
    rw [hL, hR] at h4
    exact h4
  · -- (3.2) δ^0(a)(z) = 0 for z ∈ Z(A)
    intro a z hz
    have hz' : z * a = a * z := (isCocycle0_iff z).mp hz a
    show a * z - z * a = 0
    rw [hz', sub_self]
  · -- (3.3) [f, g]_G ∈ ker δ^1
    intro f g hf hg x y
    have hf' : ∀ u v : R.A, f.toFun (u * v) = u * f.toFun v + f.toFun u * v := (isCocycle1_iff f).mp hf
    have hg' : ∀ u v : R.A, g.toFun (u * v) = u * g.toFun v + g.toFun u * v := (isCocycle1_iff g).mp hg
    have hf_add : ∀ u v : R.A, f.toFun (u + v) = f.toFun u + f.toFun v := f.map_add
    have hg_add : ∀ u v : R.A, g.toFun (u + v) = g.toFun u + g.toFun v := g.map_add
    show x * (f.toFun (g.toFun y) - g.toFun (f.toFun y)) -
        (f.toFun (g.toFun (x * y)) - g.toFun (f.toFun (x * y))) +
        (f.toFun (g.toFun x) - g.toFun (f.toFun x)) * y = 0
    rw [hg' x y, hf' x y, hf_add, hg_add, hf' x (g.toFun y), hf' (g.toFun x) y,
        hg' x (f.toFun y), hg' (f.toFun x) y]
    noncomm_ring
  · -- (3.4) [f, δ^0 a]_G = δ^0 (f a)
    intro f hf a x
    have hf' : ∀ u v : R.A, f.toFun (u * v) = u * f.toFun v + f.toFun u * v := (isCocycle1_iff f).mp hf
    show f.toFun (a * x - x * a) - (a * f.toFun x - f.toFun x * a) = f.toFun a * x - x * f.toFun a
    have hsub : f.toFun (a * x - x * a) = f.toFun (a * x) - f.toFun (x * a) := by
      show f.toFun (R.add (R.mul a x) (R.neg (R.mul x a))) = R.add (f.toFun (R.mul a x)) (R.neg (f.toFun (R.mul x a)))
      rw [f.map_add, f.map_neg]
    rw [hsub, hf' a x, hf' x a]
    abel
  · -- (3.5) antisymmetry
    intro f g x
    show (f.toFun (g.toFun x) - g.toFun (f.toFun x)) + (g.toFun (f.toFun x) - f.toFun (g.toFun x)) = 0
    abel
  · -- (3.6) Jacobi identity
    intro f g h x
    have hsub : ∀ (k : Cochain1 R) (u v : R.A), k.toFun (R.sub u v) = R.sub (k.toFun u) (k.toFun v) := fun k u v => by
      show k.toFun (R.add u (R.neg v)) = R.add (k.toFun u) (R.neg (k.toFun v))
      rw [k.map_add, k.map_neg]
    dsimp only [gBracket11Fn]
    rw [hsub f, hsub g, hsub h]
    show (f.toFun (g.toFun (h.toFun x)) - f.toFun (h.toFun (g.toFun x)) - (g.toFun (h.toFun (f.toFun x)) - h.toFun (g.toFun (f.toFun x)))) +
         (g.toFun (h.toFun (f.toFun x)) - g.toFun (f.toFun (h.toFun x)) - (h.toFun (f.toFun (g.toFun x)) - f.toFun (h.toFun (g.toFun x)))) +
         (h.toFun (f.toFun (g.toFun x)) - h.toFun (g.toFun (f.toFun x)) - (f.toFun (g.toFun (h.toFun x)) - g.toFun (f.toFun (h.toFun x)))) = 0
    abel
  · -- (3.7) [f, μ]_G ∈ ker δ^2
    intro f hf μ hμ x y z
    have hf' := (isCocycle1_iff f).mp hf
    have hμ0 : x * μ.toFun y z - μ.toFun (x * y) z + μ.toFun x (y * z) - μ.toFun x y * z = 0 := hμ x y z
    have hfμ0 : f.toFun (x * μ.toFun y z - μ.toFun (x * y) z + μ.toFun x (y * z) - μ.toFun x y * z) = 0 := by
      rw [hμ0]; exact f.map_zero
    have hsub : ∀ u v : R.A, f.toFun (u - v) = f.toFun u - f.toFun v := fun u v => by
      show f.toFun (R.add u (R.neg v)) = R.add (f.toFun u) (R.neg (f.toFun v))
      rw [f.map_add, f.map_neg]
    have hadd : ∀ u v : R.A, f.toFun (u + v) = f.toFun u + f.toFun v := fun u v => f.map_add u v
    have hmul : ∀ u v : R.A, f.toFun (u * v) = u * f.toFun v + f.toFun u * v := fun u v => hf' u v
    have hf_expand : f.toFun (x * μ.toFun y z - μ.toFun (x * y) z + μ.toFun x (y * z) - μ.toFun x y * z) =
        x * f.toFun (μ.toFun y z) + f.toFun x * μ.toFun y z - f.toFun (μ.toFun (x * y) z) +
        f.toFun (μ.toFun x (y * z)) - (μ.toFun x y * f.toFun z + f.toFun (μ.toFun x y) * z) := by
      rw [hsub, hadd, hsub, hmul x (μ.toFun y z), hmul (μ.toFun x y) z]
    rw [hf_expand] at hfμ0
    have hμ_fx : f.toFun x * μ.toFun y z - μ.toFun (f.toFun x * y) z + μ.toFun (f.toFun x) (y * z) - μ.toFun (f.toFun x) y * z = 0 :=
      hμ (f.toFun x) y z
    have hμ_fy : x * μ.toFun (f.toFun y) z - μ.toFun (x * f.toFun y) z + μ.toFun x (f.toFun y * z) - μ.toFun x (f.toFun y) * z = 0 :=
      hμ x (f.toFun y) z
    have hμ_fz : x * μ.toFun y (f.toFun z) - μ.toFun (x * y) (f.toFun z) + μ.toFun x (y * f.toFun z) - μ.toFun x y * f.toFun z = 0 :=
      hμ x y (f.toFun z)
    dsimp only [gBracket12Fn]
    rw [hf' x y, hf' y z, μ.map_add_left, μ.map_add_right]
    -- Goal is identically hfμ0 - hμ_fx - hμ_fy - hμ_fz!
    have hid :
        x * (f.toFun (μ.toFun y z) - μ.toFun (f.toFun y) z - μ.toFun y (f.toFun z)) -
        (f.toFun (μ.toFun (x * y) z) - (μ.toFun (x * f.toFun y) z + μ.toFun (f.toFun x * y) z) - μ.toFun (x * y) (f.toFun z)) +
        (f.toFun (μ.toFun x (y * z)) - μ.toFun (f.toFun x) (y * z) - (μ.toFun x (y * f.toFun z) + μ.toFun x (f.toFun y * z))) -
        (f.toFun (μ.toFun x y) - μ.toFun (f.toFun x) y - μ.toFun x (f.toFun y)) * z =
        (x * f.toFun (μ.toFun y z) + f.toFun x * μ.toFun y z - f.toFun (μ.toFun (x * y) z) +
          f.toFun (μ.toFun x (y * z)) - (μ.toFun x y * f.toFun z + f.toFun (μ.toFun x y) * z)) -
        (f.toFun x * μ.toFun y z - μ.toFun (f.toFun x * y) z + μ.toFun (f.toFun x) (y * z) - μ.toFun (f.toFun x) y * z) -
        (x * μ.toFun (f.toFun y) z - μ.toFun (x * f.toFun y) z + μ.toFun x (f.toFun y * z) - μ.toFun x (f.toFun y) * z) -
        (x * μ.toFun y (f.toFun z) - μ.toFun (x * y) (f.toFun z) + μ.toFun x (y * f.toFun z) - μ.toFun x y * f.toFun z) := by
      noncomm_ring
    show x * (f.toFun (μ.toFun y z) - μ.toFun (f.toFun y) z - μ.toFun y (f.toFun z)) -
        (f.toFun (μ.toFun (x * y) z) - (μ.toFun (x * f.toFun y) z + μ.toFun (f.toFun x * y) z) - μ.toFun (x * y) (f.toFun z)) +
        (f.toFun (μ.toFun x (y * z)) - μ.toFun (f.toFun x) (y * z) - (μ.toFun x (y * f.toFun z) + μ.toFun x (f.toFun y * z))) -
        (f.toFun (μ.toFun x y) - μ.toFun (f.toFun x) y - μ.toFun x (f.toFun y)) * z = 0
    rw [hid, hfμ0, hμ_fx, hμ_fy, hμ_fz]
    abel
  · -- (3.8) [f, δ^1 g]_G = δ^1 ([f, g]_G)
    intro f g hf x y
    have hf' := (isCocycle1_iff f).mp hf
    have hsub : ∀ u v : R.A, f.toFun (R.sub u v) = R.sub (f.toFun u) (f.toFun v) := fun u v => by
      show f.toFun (R.add u (R.neg v)) = R.add (f.toFun u) (R.neg (f.toFun v))
      rw [f.map_add, f.map_neg]
    dsimp only [delta1Fn, gBracket11Fn]
    rw [f.map_add, hsub, hf' x (g.toFun y), hf' (g.toFun x) y, hf' x y, g.map_add]
    show (x * f.toFun (g.toFun y) + f.toFun x * g.toFun y - f.toFun (g.toFun (x * y)) + (g.toFun x * f.toFun y + f.toFun (g.toFun x) * y)) -
        (f.toFun x * g.toFun y - g.toFun (f.toFun x * y) + g.toFun (f.toFun x) * y) -
        (x * g.toFun (f.toFun y) - g.toFun (x * f.toFun y) + g.toFun x * f.toFun y) =
        x * (f.toFun (g.toFun y) - g.toFun (f.toFun y)) -
        (f.toFun (g.toFun (x * y)) - (g.toFun (x * f.toFun y) + g.toFun (f.toFun x * y))) +
        (f.toFun (g.toFun x) - g.toFun (f.toFun x)) * y
    noncomm_ring

-- ============================================================================
-- Part 4: Concrete non-degenerate witness ℤ[x, y]/(x^2, xy, y^2)
-- ============================================================================

private def dualPlaneAlg : AssocAlg where
  A := Int × Int × Int
  zero := (0, 0, 0)
  one := (1, 0, 0)
  add u v := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg u := (-u.1, -u.2.1, -u.2.2)
  mul u v := (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2 + u.2.2 * v.1)
  add_assoc u v w := by
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩; rcases w with ⟨a3, b3, c3⟩
    exact Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  add_comm u v := by
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩
    exact Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  zero_add u := by
    rcases u with ⟨a, b, c⟩
    exact Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_neg u := by
    rcases u with ⟨a, b, c⟩
    exact Prod.ext (Int.add_right_neg _) (Prod.ext (Int.add_right_neg _) (Int.add_right_neg _))
  mul_assoc u v w := by
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩; rcases w with ⟨a3, b3, c3⟩
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  one_mul u := by
    rcases u with ⟨a, b, c⟩
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  mul_one u := by
    rcases u with ⟨a, b, c⟩
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  left_distrib u v w := by
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩; rcases w with ⟨a3, b3, c3⟩
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
  right_distrib u v w := by
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩; rcases w with ⟨a3, b3, c3⟩
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

private def deriv1 : Cochain1 dualPlaneAlg where
  toFun u := (0, u.2.2, 0)
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def deriv2 : Cochain1 dualPlaneAlg where
  toFun u := (0, 0, u.2.1)
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private lemma part4 :
    ∃ (R : AssocAlg) (D₁ D₂ : Cochain1 R) (z : R.A),
      IsCocycle1 R D₁ ∧ IsCocycle1 R D₂ ∧
      (∃ x : R.A, gBracket11Fn R D₁ D₂ x ≠ R.zero) ∧
      (¬ ∃ a : R.A, ∀ x : R.A, gBracket11Fn R D₁ D₂ x = delta0Fn R a x) ∧
      IsCocycle0 R z ∧ D₁.toFun z ≠ R.zero := by
  refine ⟨dualPlaneAlg, deriv1, deriv2, (0, 0, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩
    dsimp only [delta1Fn, dualPlaneAlg, AssocAlg.sub, deriv1]
    apply Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro u v
    rcases u with ⟨a1, b1, c1⟩; rcases v with ⟨a2, b2, c2⟩
    dsimp only [delta1Fn, dualPlaneAlg, AssocAlg.sub, deriv2]
    apply Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · refine ⟨(0, 1, 0), ?_⟩
    intro h
    have h2 : (1 : Int) = 0 := congrArg (fun t => t.2.1) h
    omega
  · rintro ⟨a, ha⟩
    have h1 := ha (0, 1, 0)
    rcases a with ⟨a1, b1, c1⟩
    have h2 : (1 : Int) = a1 * 1 + b1 * 0 + -(0 * b1 + 1 * a1) := congrArg (fun t => t.2.1) h1
    omega
  · intro u
    rcases u with ⟨a, b, c⟩
    show (0 * a + -(a * 0), 0 * b + 0 * a + -(a * 0 + b * 0), 0 * c + 1 * a + -(a * 1 + c * 0)) = (0, 0, 0)
    apply Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · intro h
    have h2 : (1 : Int) = 0 := congrArg (fun t => t.2.1) h
    omega

end OMA_mo_339290

theorem OMA.solution : type_of% @OMA.S_mo_339290.main := by
  exact ⟨OMA_mo_339290.part1,
         OMA_mo_339290.part2,
         OMA_mo_339290.part3,
         OMA_mo_339290.part4⟩
