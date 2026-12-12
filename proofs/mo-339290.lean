import OMAStatements.S_mo_339290
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_339290

abbrev ringOf (R : AssocAlg) : Ring R.A :=
  letI : Add R.A := ⟨R.add⟩
  letI : Mul R.A := ⟨R.mul⟩
  letI : Zero R.A := ⟨R.zero⟩
  letI : One R.A := ⟨R.one⟩
  letI : Neg R.A := ⟨R.neg⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => by
      change R.add (R.neg a) a = R.zero
      rw [R.add_comm]; exact R.add_neg a)
    R.mul_assoc R.one_mul R.mul_one R.left_distrib R.right_distrib

theorem part1x (R : AssocAlg) :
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
  let _ := ringOf R
  have cA : ∀ a b : R.A, R.add a b = a + b := fun _ _ => rfl
  have cM : ∀ a b : R.A, R.mul a b = a * b := fun _ _ => rfl
  have cN : ∀ a : R.A, R.neg a = -a := fun _ => rfl
  have cZ : R.zero = 0 := rfl
  have cS : ∀ a b : R.A, R.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    simp only [delta0Fn, cA, cM, cN, cZ, cS]
    noncomm_ring
  · intro f x y z
    simp only [delta1Fn, cA, cM, cN, cZ, cS, mul_assoc]
    noncomm_ring
  · intro f x y
    simp only [delta1Fn, gBracket12Fn, multCochain, cA, cM, cN, cZ, cS]
    abel

theorem bimodExt {R : AssocAlg} (φ ψ : BimodEnd R) (h : ∀ x, φ.toFun x = ψ.toFun x) :
    φ = ψ := by
  cases φ; cases ψ
  simp only [BimodEnd.mk.injEq]
  funext x; exact h x

theorem part2x (R : AssocAlg) :
      (∃ e : BimodEnd R ≃ { z : R.A // IsCocycle0 R z },
        (∀ φ : BimodEnd R, (e φ).val = φ.toFun R.one) ∧
        (∀ z : { z : R.A // IsCocycle0 R z }, ∀ x : R.A,
          (e.symm z).toFun x = R.mul z.val x)) ∧
      (∀ φ ψ : BimodEnd R, compBimodEnd φ ψ = compBimodEnd ψ φ) := by
  let _ := ringOf R
  have cA : ∀ a b : R.A, R.add a b = a + b := fun _ _ => rfl
  have cM : ∀ a b : R.A, R.mul a b = a * b := fun _ _ => rfl
  have cN : ∀ a : R.A, R.neg a = -a := fun _ => rfl
  have cZ : R.zero = 0 := rfl
  have cO : R.one = 1 := rfl
  have cS : ∀ a b : R.A, R.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have hL : ∀ φ : BimodEnd R, ∀ x, φ.toFun x = φ.toFun 1 * x := by
    intro φ x
    have := φ.map_right 1 x
    simp only [cM] at this
    rw [one_mul] at this; exact this
  have hR : ∀ φ : BimodEnd R, ∀ x, φ.toFun x = x * φ.toFun 1 := by
    intro φ x
    have := φ.map_left x 1
    simp only [cM] at this
    rw [mul_one] at this; exact this
  have hcen : ∀ z : R.A, IsCocycle0 R z → ∀ x, z * x = x * z := by
    intro z hz x
    have := hz x
    simp only [delta0Fn, cS, cM, cZ] at this
    exact sub_eq_zero.mp this
  refine ⟨⟨
    { toFun := fun φ => ⟨φ.toFun R.one, fun x => by
          simp only [delta0Fn, cS, cM, cZ, cO]
          rw [← hL, ← hR, sub_self]⟩
      invFun := fun z =>
        { toFun := fun x => R.mul z.val x
          map_left := fun a x => by
            simp only [cM]
            rw [← mul_assoc, hcen z.val z.property a, mul_assoc]
          map_right := fun x b => by
            simp only [cM]
            rw [mul_assoc] }
      left_inv := fun φ => bimodExt _ _ (fun x => by
        simp only [cM, cO]
        exact (hL φ x).symm)
      right_inv := fun z => Subtype.ext (by
        simp only [cM, cO]
        exact mul_one _) }, fun φ => rfl, fun z x => rfl⟩, ?_⟩
  intro φ ψ
  apply bimodExt
  intro x
  simp only [compBimodEnd]
  have e1 : φ.toFun (ψ.toFun x) = φ.toFun 1 * (ψ.toFun 1 * x) := by
    rw [hL φ, hL ψ]
  have e2 : ψ.toFun (φ.toFun x) = ψ.toFun 1 * (φ.toFun 1 * x) := by
    rw [hL ψ, hL φ]
  have e3 : φ.toFun 1 * ψ.toFun 1 = ψ.toFun 1 * φ.toFun 1 := by
    rw [← hL φ, ← hR φ]
  rw [e1, e2, ← mul_assoc, ← mul_assoc, e3]

theorem part3x (R : AssocAlg) :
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
  let _ := ringOf R
  have cA : ∀ a b : R.A, R.add a b = a + b := fun _ _ => rfl
  have cM : ∀ a b : R.A, R.mul a b = a * b := fun _ _ => rfl
  have cN : ∀ a : R.A, R.neg a = -a := fun _ => rfl
  have cZ : R.zero = 0 := rfl
  have cS : ∀ a b : R.A, R.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have fA : ∀ f : Cochain1 R, ∀ a b, f.toFun (a + b) = f.toFun a + f.toFun b :=
    fun f a b => f.map_add a b
  have fN : ∀ f : Cochain1 R, ∀ a, f.toFun (-a) = -f.toFun a := fun f a => f.map_neg a
  have fS : ∀ f : Cochain1 R, ∀ a b, f.toFun (a - b) = f.toFun a - f.toFun b := by
    intro f a b; rw [sub_eq_add_neg, fA, fN, ← sub_eq_add_neg]
  have fZ : ∀ f : Cochain1 R, f.toFun 0 = 0 := fun f => f.map_zero
  have fD : ∀ f : Cochain1 R, IsCocycle1 R f → ∀ a b, f.toFun (a * b) = a * f.toFun b + f.toFun a * b := by
    intro f hf a b
    have := hf a b
    simp only [delta1Fn, cA, cM, cN, cZ, cS] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
  have mL : ∀ μ : Cochain2 R, ∀ a b c, μ.toFun (a + b) c = μ.toFun a c + μ.toFun b c :=
    fun μ a b c => μ.map_add_left a b c
  have mR : ∀ μ : Cochain2 R, ∀ a b c, μ.toFun a (b + c) = μ.toFun a b + μ.toFun a c :=
    fun μ a b c => μ.map_add_right a b c
  have mL0 : ∀ μ : Cochain2 R, ∀ c, μ.toFun 0 c = 0 := by
    intro μ c
    have := mL μ 0 0 c
    rw [add_zero] at this
    linear_combination (norm := abel) -this
  have mR0 : ∀ μ : Cochain2 R, ∀ c, μ.toFun c 0 = 0 := by
    intro μ c
    have := mR μ c 0 0
    rw [add_zero] at this
    linear_combination (norm := abel) -this
  have mLN : ∀ μ : Cochain2 R, ∀ a c, μ.toFun (-a) c = -μ.toFun a c := by
    intro μ a c
    have := mL μ (-a) a c
    rw [neg_add_cancel, mL0] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have mRN : ∀ μ : Cochain2 R, ∀ a c, μ.toFun c (-a) = -μ.toFun c a := by
    intro μ a c
    have := mR μ c (-a) a
    rw [neg_add_cancel, mR0] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have mLS : ∀ μ : Cochain2 R, ∀ a b c, μ.toFun (a - b) c = μ.toFun a c - μ.toFun b c := by
    intro μ a b c; rw [sub_eq_add_neg, mL, mLN, ← sub_eq_add_neg]
  have mRS : ∀ μ : Cochain2 R, ∀ a b c, μ.toFun c (a - b) = μ.toFun c a - μ.toFun c b := by
    intro μ a b c; rw [sub_eq_add_neg, mR, mRN, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf z hz x
    have hc : ∀ x, z * x = x * z := by
      intro x
      have := hz x
      simp only [delta0Fn, cS, cM, cZ] at this
      exact sub_eq_zero.mp this
    simp only [delta0Fn, cS, cM, cZ]
    have e1 := fD f hf z x
    have e2 := fD f hf x z
    rw [hc x] at e1
    rw [e1, hc (f.toFun x)] at e2
    have : f.toFun z * x - x * f.toFun z =
        (f.toFun x * z + f.toFun z * x) - (x * f.toFun z + f.toFun x * z) := by abel
    rw [this, e2, sub_self]
  · intro a z hz
    have := hz a
    simp only [delta0Fn, cS, cM, cZ] at this ⊢
    rw [sub_eq_zero.mp this, sub_self]
  · intro f g hf hg x y
    simp only [gBracket11Fn, cA, cM, cN, cZ, cS, fD f hf, fD g hg, fA, fS, fN, mul_add, add_mul,
      mul_sub, sub_mul, mul_assoc]
    abel
  · intro f hf a x
    simp only [delta0Fn, cA, cM, cN, cZ, cS, fD f hf, fA, fS, fN]
    abel
  · intro f g x
    simp only [gBracket11Fn, cA, cM, cN, cZ, cS]
    abel
  · intro f g h x
    simp only [gBracket11Fn, cA, cM, cN, cZ, cS, fA, fS, fN]
    abel
  · intro f hf μ hμ x y z
    have h0 := congrArg f.toFun (hμ x y z)
    have h1 := hμ (f.toFun x) y z
    have h2 := hμ x (f.toFun y) z
    have h3 := hμ x y (f.toFun z)
    simp only [delta2Fn, gBracket12Fn, cA, cM, cN, cZ, cS, fD f hf, fA, fS, fN, fZ, mL, mR, mLS,
      mRS, mLN, mRN, mul_add, add_mul, mul_sub, sub_mul, mul_assoc] at h0 h1 h2 h3 ⊢
    linear_combination (norm := abel) h0 - h1 - h2 - h3
  · intro f g hf x y
    simp only [delta1Fn, gBracket11Fn, cA, cM, cN, cZ, cS, fD f hf, fA, fS, fN, mul_add, add_mul,
      mul_sub, sub_mul, mul_assoc]
    abel

end OMA.S_mo_339290

namespace OMA.S_mo_339290

def dnAlg : AssocAlg where
  A := ℤ × ℤ × ℤ
  zero := (0, 0, 0)
  one := (1, 0, 0)
  add := fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg := fun u => (-u.1, -u.2.1, -u.2.2)
  mul := fun u v => (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2 + u.2.2 * v.1)
  add_assoc := fun x y z => by simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  add_comm := fun x y => by simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  zero_add := fun x => by simp only [zero_add]
  add_neg := fun x => by simp only [add_neg_cancel]
  mul_assoc := fun x y z => by simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  one_mul := fun x => by simp only [one_mul, mul_zero, zero_mul, add_zero]
  mul_one := fun x => by simp only [mul_one, mul_zero, zero_mul, zero_add]
  left_distrib := fun x y z => by simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  right_distrib := fun x y z => by simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

def dnD1 : Cochain1 dnAlg where
  toFun := fun u => ((0 : ℤ), u.2.1, (0 : ℤ))
  map_zero := rfl
  map_add := fun x y => by
    change ((0 : ℤ), x.2.1 + y.2.1, (0 : ℤ)) = (0 + 0, x.2.1 + y.2.1, 0 + 0)
    simp
  map_neg := fun x => by
    change ((0 : ℤ), -x.2.1, (0 : ℤ)) = (-0, -x.2.1, -0)
    simp

def dnD2 : Cochain1 dnAlg where
  toFun := fun u => ((0 : ℤ), (0 : ℤ), u.2.1)
  map_zero := rfl
  map_add := fun x y => by
    change ((0 : ℤ), (0 : ℤ), x.2.1 + y.2.1) = (0 + 0, 0 + 0, x.2.1 + y.2.1)
    simp
  map_neg := fun x => by
    change ((0 : ℤ), (0 : ℤ), -x.2.1) = (-0, -0, -x.2.1)
    simp

theorem part4x : ∃ (R : AssocAlg) (D₁ D₂ : Cochain1 R) (z : R.A),
      IsCocycle1 R D₁ ∧ IsCocycle1 R D₂ ∧
      (∃ x : R.A, gBracket11Fn R D₁ D₂ x ≠ R.zero) ∧
      (¬ ∃ a : R.A, ∀ x : R.A, gBracket11Fn R D₁ D₂ x = delta0Fn R a x) ∧
      IsCocycle0 R z ∧ D₁.toFun z ≠ R.zero := by
  refine ⟨dnAlg, dnD1, dnD2, ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    simp only [delta1Fn, delta0Fn, gBracket11Fn, AssocAlg.sub, dnAlg, dnD1, dnD2, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro x y
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    simp only [delta1Fn, delta0Fn, gBracket11Fn, AssocAlg.sub, dnAlg, dnD1, dnD2, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · refine ⟨((0 : ℤ), (1 : ℤ), (0 : ℤ)), ?_⟩
    intro h
    simp only [delta1Fn, delta0Fn, gBracket11Fn, AssocAlg.sub, dnAlg, dnD1, dnD2, Prod.mk.injEq] at h
    norm_num at h
  · rintro ⟨a, h⟩
    have h1 := h ((0 : ℤ), (1 : ℤ), (0 : ℤ))
    obtain ⟨p, q, r⟩ := a
    simp only [delta1Fn, delta0Fn, gBracket11Fn, AssocAlg.sub, dnAlg, dnD1, dnD2, Prod.mk.injEq] at h1
    obtain ⟨_, _, h3⟩ := h1
    ring_nf at h3
    norm_num at h3
  · intro x
    obtain ⟨a, b, c⟩ := x
    simp only [delta1Fn, delta0Fn, gBracket11Fn, AssocAlg.sub, dnAlg, dnD1, dnD2, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro h
    simp only [delta1Fn, delta0Fn, gBracket11Fn, AssocAlg.sub, dnAlg, dnD1, dnD2, Prod.mk.injEq] at h
    norm_num at h

end OMA.S_mo_339290

theorem OMA.solution : type_of% @OMA.S_mo_339290.main :=
  ⟨fun R => OMA.S_mo_339290.part1x R, fun R => OMA.S_mo_339290.part2x R,
    fun R => OMA.S_mo_339290.part3x R, OMA.S_mo_339290.part4x⟩
