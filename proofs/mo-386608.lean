import OMAStatements.S_mo_386608
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_386608

structure X197Good {R : Type} [NonUnitalCommRing R] (σ : R → R) (π : R) : Prop where
  add : ∀ a b, σ (a + b) = σ a + σ b
  mul : ∀ a b, σ (a * b) = σ a * σ b
  cube : ∀ a, σ (σ (σ a)) = a
  pi : σ π = π

section X197Gen

variable {R : Type} [NonUnitalCommRing R] {σ : R → R} {π : R}

theorem X197Good.zero (hg : X197Good σ π) : σ 0 = 0 := by
  have h := hg.add 0 0
  rw [add_zero] at h
  calc σ 0 = σ 0 + σ 0 - σ 0 := by abel
    _ = 0 := by rw [← h, sub_self]

theorem X197Good.neg (hg : X197Good σ π) (a : R) : σ (-a) = -σ a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hg.add, neg_add_cancel, hg.zero]

theorem x197_assoc (hg : X197Good σ π) (x y z : R × R × R) :
    cycMul (·+·) (·*·) σ π (cycMul (·+·) (·*·) σ π x y) z =
      cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z) := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨z0, z1, z2⟩ := z
  simp only [cycMul, hg.add, hg.mul, hg.cube, hg.pi, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Unitization.inr_injective (R := ℤ)
    simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
    ring

theorem x197_mat (hg : X197Good σ π) (x y : R × R × R) (i j : Fin 3) :
    cycMat (·*·) σ π (cycMul (·+·) (·*·) σ π x y) i j =
      matMul3 (·+·) (·*·) (cycMat (·*·) σ π x) (cycMat (·*·) σ π y) i j := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y
  fin_cases i <;> fin_cases j <;>
  simp only [cycMat, matMul3, cycMul, hg.add, hg.mul, hg.cube, hg.pi] <;>
  · apply Unitization.inr_injective (R := ℤ)
    simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
    ring

theorem x197_trd_sigma (hg : X197Good σ π) (x : R × R × R) :
    σ (cycTrd (·+·) σ x) = cycTrd (·+·) σ x := by
  simp only [cycTrd, hg.add, hg.cube]
  abel

theorem x197_trd_comm (hg : X197Good σ π) (x y : R × R × R) :
    cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x y) = cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y x) := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y
  simp only [cycTrd, cycMul, hg.add, hg.mul, hg.cube, hg.pi]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

theorem x197_nrd_det (x : R × R × R) :
    cycNrd (·+·) Neg.neg (·*·) σ π x = matDet3 (·+·) Neg.neg (·*·) (cycMat (·*·) σ π x) := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cycNrd, fieldNorm, matDet3, cycMat]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

theorem x197_nrd_sigma (hg : X197Good σ π) (x : R × R × R) :
    σ (cycNrd (·+·) Neg.neg (·*·) σ π x) = cycNrd (·+·) Neg.neg (·*·) σ π x := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cycNrd, fieldNorm, hg.add, hg.mul, hg.neg, hg.cube, hg.pi]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

theorem x197_adj (hg : X197Good σ π) (x : R × R × R) :
    cycMul (·+·) (·*·) σ π x (cycAdj (·+·) Neg.neg (·*·) σ π x) =
        cycEmbed 0 (cycNrd (·+·) Neg.neg (·*·) σ π x) ∧
      cycMul (·+·) (·*·) σ π (cycAdj (·+·) Neg.neg (·*·) σ π x) x =
        cycEmbed 0 (cycNrd (·+·) Neg.neg (·*·) σ π x) := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cycMul, cycAdj, cycEmbed, cycNrd, fieldNorm, hg.add, hg.mul, hg.neg, hg.cube,
    hg.pi, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · apply Unitization.inr_injective (R := ℤ)
    simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
      Unitization.inr_zero]
    ring

end X197Gen

section X197Lie

variable {R : Type} [NonUnitalCommRing R] {σ : R → R} {π : R}

theorem x197_br_trd (hg : X197Good σ π) (x y : R × R × R) :
    cycTrd (·+·) σ (cycBracket (·+·) Neg.neg (·*·) σ π x y) = 0 := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y
  simp only [cycTrd, cycBracket, cycSub, cycAdd, cycNeg, cycMul, hg.add, hg.mul, hg.neg,
    hg.cube, hg.pi]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg, Unitization.inr_zero]
  ring

theorem x197_br_self (x : R × R × R) :
    cycBracket (·+·) Neg.neg (·*·) σ π x x = cycZero 0 := by
  simp only [cycBracket, cycSub, cycAdd, cycNeg, cycZero, add_neg_cancel]

theorem x197_br_anti (x y : R × R × R) :
    cycBracket (·+·) Neg.neg (·*·) σ π x y = cycNeg Neg.neg (cycBracket (·+·) Neg.neg (·*·) σ π y x) := by
  simp only [cycBracket, cycSub, cycAdd, cycNeg, neg_add_rev, neg_neg, Prod.mk.injEq]

theorem x197_jacobi (hg : X197Good σ π) (x y z : R × R × R) :
    cycAdd (·+·) (cycAdd (·+·) (cycBracket (·+·) Neg.neg (·*·) σ π x (cycBracket (·+·) Neg.neg (·*·) σ π y z))
      (cycBracket (·+·) Neg.neg (·*·) σ π y (cycBracket (·+·) Neg.neg (·*·) σ π z x)))
      (cycBracket (·+·) Neg.neg (·*·) σ π z (cycBracket (·+·) Neg.neg (·*·) σ π x y)) = cycZero 0 := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨z0, z1, z2⟩ := z
  simp only [cycBracket, cycSub, cycAdd, cycNeg, cycMul, cycZero, hg.add, hg.mul, hg.neg,
    hg.cube, hg.pi, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Unitization.inr_injective (R := ℤ)
    simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg, Unitization.inr_zero]
    ring

theorem x197_kf_sigma (hg : X197Good σ π) (x y : R × R × R) :
    σ (OMA.S_mo_386608.killingForm (·+·) (·*·) σ π x y) = OMA.S_mo_386608.killingForm (·+·) (·*·) σ π x y := by
  simp only [OMA.S_mo_386608.killingForm, scaleSix, hg.add, x197_trd_sigma hg]

theorem x197_kf_symm (hg : X197Good σ π) (x y : R × R × R) :
    OMA.S_mo_386608.killingForm (·+·) (·*·) σ π x y = OMA.S_mo_386608.killingForm (·+·) (·*·) σ π y x := by
  simp only [OMA.S_mo_386608.killingForm, x197_trd_comm hg x y]

theorem x197_kf_inv (hg : X197Good σ π) (x y z : R × R × R) :
    OMA.S_mo_386608.killingForm (·+·) (·*·) σ π (cycBracket (·+·) Neg.neg (·*·) σ π x y) z =
      OMA.S_mo_386608.killingForm (·+·) (·*·) σ π x (cycBracket (·+·) Neg.neg (·*·) σ π y z) := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨z0, z1, z2⟩ := z
  simp only [OMA.S_mo_386608.killingForm, scaleSix, cycTrd, cycBracket, cycSub, cycAdd, cycNeg, cycMul, hg.add,
    hg.mul, hg.neg, hg.cube, hg.pi]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

theorem x197_om (hg : X197Good σ π) (x y z : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π x y z =
      cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) -
      (cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π x z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π x z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π x z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π x z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π x z)) +
        cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π x z))) := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨z0, z1, z2⟩ := z
  simp only [altTrilinear, OMA.S_mo_386608.killingForm, scaleSix, cycTrd, cycBracket, cycSub, cycAdd, cycNeg,
    cycMul, hg.add, hg.mul, hg.neg, hg.cube, hg.pi]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg, Unitization.inr_sub]
  ring

theorem x197_om_sigma (hg : X197Good σ π) (x y z : R × R × R) :
    σ (altTrilinear (·+·) Neg.neg (·*·) σ π x y z) = altTrilinear (·+·) Neg.neg (·*·) σ π x y z := by
  simp only [altTrilinear, x197_kf_sigma hg]

theorem x197_om_cyc (hg : X197Good σ π) (x y z : R × R × R) :
    cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π x (cycMul (·+·) (·*·) σ π y z)) =
      cycTrd (·+·) σ (cycMul (·+·) (·*·) σ π y (cycMul (·+·) (·*·) σ π z x)) := by
  rw [x197_trd_comm hg, x197_assoc hg]

theorem x197_om_swap12 (hg : X197Good σ π) (x y z : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π y x z = -altTrilinear (·+·) Neg.neg (·*·) σ π x y z := by
  rw [x197_om hg, x197_om hg]; abel

theorem x197_om_swap23 (hg : X197Good σ π) (x y z : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π x z y = -altTrilinear (·+·) Neg.neg (·*·) σ π x y z := by
  rw [x197_om hg, x197_om hg, x197_om_cyc hg y x z, x197_om_cyc hg z x y,
    x197_om_cyc hg x z y]
  abel

theorem x197_om_xx (hg : X197Good σ π) (x z : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π x x z = 0 := by
  rw [x197_om hg]; abel

theorem x197_om_xyx (hg : X197Good σ π) (x y : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π x y x = 0 := by
  rw [x197_om hg, x197_om_cyc hg x y x]; abel

theorem x197_om_yxx (hg : X197Good σ π) (x y : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π y x x = 0 := by
  rw [x197_om_swap12 hg x y x, x197_om_xyx hg, neg_zero]

theorem x197_om_scale (hg : X197Good σ π) (c : R) (hc : σ c = c) (x y z : R × R × R) :
    altTrilinear (·+·) Neg.neg (·*·) σ π (cycScale (·*·) c x) y z =
        c * altTrilinear (·+·) Neg.neg (·*·) σ π x y z ∧
      altTrilinear (·+·) Neg.neg (·*·) σ π x (cycScale (·*·) c y) z =
        c * altTrilinear (·+·) Neg.neg (·*·) σ π x y z ∧
      altTrilinear (·+·) Neg.neg (·*·) σ π x y (cycScale (·*·) c z) =
        c * altTrilinear (·+·) Neg.neg (·*·) σ π x y z := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y; obtain ⟨z0, z1, z2⟩ := z
  simp only [altTrilinear, OMA.S_mo_386608.killingForm, scaleSix, cycTrd, cycBracket, cycSub, cycAdd, cycNeg,
    cycMul, cycScale, hg.add, hg.mul, hg.neg, hg.cube, hg.pi, hc]
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Unitization.inr_injective (R := ℤ)
    simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
    ring

end X197Lie

section X197CR

variable {R : Type} [CommRing R] {σ : R → R} {π : R}

theorem x197_one (hg : X197Good σ π) (h1 : σ 1 = 1) (x : R × R × R) :
    cycMul (·+·) (·*·) σ π (cycOne 0 1) x = x ∧ cycMul (·+·) (·*·) σ π x (cycOne 0 1) = x := by
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cycMul, cycOne, hg.zero, h1, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring

theorem x197_e3 (hg : X197Good σ π) (h1 : σ 1 = 1) :
    cycMul (·+·) (·*·) σ π (cycMul (·+·) (·*·) σ π (cycGen 0 1) (cycGen 0 1)) (cycGen 0 1) =
      cycEmbed 0 π := by
  simp only [cycMul, cycGen, cycEmbed, hg.zero, h1, hg.add, hg.mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x197_el (hg : X197Good σ π) (h1 : σ 1 = 1) (l : R) :
    cycMul (·+·) (·*·) σ π (cycGen 0 1) (cycEmbed 0 l) =
      cycMul (·+·) (·*·) σ π (cycEmbed 0 (σ l)) (cycGen 0 1) := by
  simp only [cycMul, cycGen, cycEmbed, hg.zero, h1, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x197_det3 (A : Fin 3 → Fin 3 → R) :
    matDet3 (·+·) Neg.neg (·*·) A = (Matrix.of A).det := by
  rw [Matrix.det_fin_three]
  have e0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have e1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have e2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  simp only [matDet3, Matrix.of_apply, e0, e1, e2]
  ring

theorem x197_nrd_mul (hg : X197Good σ π) (x y : R × R × R) :
    cycNrd (·+·) Neg.neg (·*·) σ π (cycMul (·+·) (·*·) σ π x y) =
      cycNrd (·+·) Neg.neg (·*·) σ π x * cycNrd (·+·) Neg.neg (·*·) σ π y := by
  rw [x197_nrd_det, x197_nrd_det, x197_nrd_det, x197_det3, x197_det3, x197_det3,
    ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, x197_mat hg, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [matMul3, Matrix.of_apply]
  rfl

end X197CR

/-- Commutative ring structure from raw non-unital operations. -/
def x197NUCR (L : Type) (zero : L) (add mul : L → L → L) (neg : L → L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c)) (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a) (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) : NonUnitalCommRing L :=
  have hz : ∀ a, mul a zero = zero := fun a => by
    have e1 : mul a zero = add (mul a zero) (mul a zero) := by rw [← h8, h3]
    calc mul a zero = add zero (mul a zero) := (h3 _).symm
      _ = add (add (neg (mul a zero)) (mul a zero)) (mul a zero) := by rw [h4]
      _ = add (neg (mul a zero)) (mul a zero) := by rw [h1, ← e1]
      _ = zero := h4 _
  letI : Zero L := ⟨zero⟩
  letI : Add L := ⟨add⟩
  letI : Neg L := ⟨neg⟩
  letI : Mul L := ⟨mul⟩
  { add_assoc := h1
    zero_add := h3
    add_zero := fun a => by show add a zero = a; rw [h2]; exact h3 a
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := h4
    add_comm := h2
    left_distrib := h8
    right_distrib := fun a b c => by
      show mul (add a b) c = add (mul a c) (mul b c)
      rw [h6, h8, h6 c a, h6 c b]
    zero_mul := fun a => by show mul zero a = zero; rw [h6]; exact hz a
    mul_zero := hz
    mul_assoc := h5
    mul_comm := h6 }

/-- Commutative ring structure from raw unital operations. -/
def x197CR (L : Type) (zero one : L) (add mul : L → L → L) (neg : L → L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c)) (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a) (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (h6 : ∀ a b, mul a b = mul b a)
    (h7 : ∀ a, mul one a = a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) : CommRing L :=
  letI : One L := ⟨one⟩
  { x197NUCR L zero add mul neg h1 h2 h3 h4 h5 h6 h8 with
    one_mul := h7
    mul_one := fun a => by show mul a one = a; rw [h6]; exact h7 a }

theorem x197_part1 : ∀ (L : Type) (zero one : L) (add mul : L → L → L) (neg σ : L → L) (π : L),
      (∀ a b c, add (add a b) c = add a (add b c)) →
      (∀ a b, add a b = add b a) →
      (∀ a, add zero a = a) →
      (∀ a, add (neg a) a = zero) →
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a b, mul a b = mul b a) →
      (∀ a, mul one a = a) →
      (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) →
      σ one = one →
      (∀ a b, σ (add a b) = add (σ a) (σ b)) →
      (∀ a b, σ (mul a b) = mul (σ a) (σ b)) →
      (∀ a, σ (σ (σ a)) = a) →
      σ π = π →
      let e := cycGen zero one
      let mulD := cycMul add mul σ π
      let matD := cycMat mul σ π
      let trdD := cycTrd add σ
      let nrdD := cycNrd add neg mul σ π
      let adjD := cycAdj add neg mul σ π
      (∀ x y z, mulD (mulD x y) z = mulD x (mulD y z)) ∧
      (∀ x, mulD (cycOne zero one) x = x ∧ mulD x (cycOne zero one) = x) ∧
      (mulD (mulD e e) e = cycEmbed zero π) ∧
      (∀ l, mulD e (cycEmbed zero l) = mulD (cycEmbed zero (σ l)) e) ∧
      (∀ x y i j, matD (mulD x y) i j = matMul3 add mul (matD x) (matD y) i j) ∧
      (∀ x y, (∀ i j, matD x i j = matD y i j) → x = y) ∧
      (∀ x, trdD x = add (add (matD x ⟨0, by decide⟩ ⟨0, by decide⟩)
                              (matD x ⟨1, by decide⟩ ⟨1, by decide⟩))
                         (matD x ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧
      (∀ x, σ (trdD x) = trdD x) ∧
      (∀ x y, trdD (mulD x y) = trdD (mulD y x)) ∧
      (∀ x, nrdD x = matDet3 add neg mul (matD x)) ∧
      (∀ x, σ (nrdD x) = nrdD x) ∧
      (∀ x y, nrdD (mulD x y) = mul (nrdD x) (nrdD y)) ∧
      (∀ x, mulD x (adjD x) = cycEmbed zero (nrdD x) ∧
            mulD (adjD x) x = cycEmbed zero (nrdD x)) := by
  intro L zero one add mul neg σ π h1 h2 h3 h4 h5 h6 h7 h8 hs1 hsa hsm hs3 hsp
  letI : CommRing L := x197CR L zero one add mul neg h1 h2 h3 h4 h5 h6 h7 h8
  have hg : X197Good (R := L) σ π := ⟨hsa, hsm, hs3, hsp⟩
  intro e mulD matD trdD nrdD adjD
  refine ⟨x197_assoc hg, x197_one hg hs1, x197_e3 hg hs1, x197_el hg hs1, x197_mat hg, ?_,
    fun x => rfl, x197_trd_sigma hg, x197_trd_comm hg, x197_nrd_det, x197_nrd_sigma hg,
    x197_nrd_mul hg, x197_adj hg⟩
  intro x y h
  have a := h ⟨0, by decide⟩ ⟨0, by decide⟩
  have b := h ⟨0, by decide⟩ ⟨1, by decide⟩
  have c := h ⟨0, by decide⟩ ⟨2, by decide⟩
  exact Prod.ext a (Prod.ext b c)

theorem x197_part3 : ∀ (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L),
      (∀ a b c, add (add a b) c = add a (add b c)) →
      (∀ a b, add a b = add b a) →
      (∀ a, add zero a = a) →
      (∀ a, add (neg a) a = zero) →
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a b, mul a b = mul b a) →
      (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) →
      (∀ a b, σ (add a b) = add (σ a) (σ b)) →
      (∀ a b, σ (mul a b) = mul (σ a) (σ b)) →
      (∀ a, σ (σ (σ a)) = a) →
      σ π = π →
      let br := cycBracket add neg mul σ π
      let kf := OMA.S_mo_386608.killingForm add mul σ π
      let ω := altTrilinear add neg mul σ π
      (∀ x y, cycTrd add σ (br x y) = zero) ∧
      (∀ x, br x x = cycZero zero) ∧
      (∀ x y, br x y = cycNeg neg (br y x)) ∧
      (∀ x y z, cycAdd add (cycAdd add (br x (br y z)) (br y (br z x))) (br z (br x y)) =
        cycZero zero) ∧
      (∀ x y, σ (kf x y) = kf x y) ∧
      (∀ x y, kf x y = kf y x) ∧
      (∀ x y z, kf (br x y) z = kf x (br y z)) ∧
      (∀ x y z, σ (ω x y z) = ω x y z) ∧
      (∀ x z, ω x x z = zero) ∧
      (∀ x y, ω x y x = zero) ∧
      (∀ x y, ω y x x = zero) ∧
      (∀ x y z, ω y x z = neg (ω x y z) ∧ ω x z y = neg (ω x y z)) ∧
      (∀ c x y z, σ c = c →
        ω (cycScale mul c x) y z = mul c (ω x y z) ∧
        ω x (cycScale mul c y) z = mul c (ω x y z) ∧
        ω x y (cycScale mul c z) = mul c (ω x y z)) := by
  intro L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 hsa hsm hs3 hsp
  letI : NonUnitalCommRing L := x197NUCR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hg : X197Good (R := L) σ π := ⟨hsa, hsm, hs3, hsp⟩
  intro br kf ω
  exact ⟨x197_br_trd hg, x197_br_self, x197_br_anti, x197_jacobi hg, x197_kf_sigma hg,
    x197_kf_symm hg, x197_kf_inv hg, x197_om_sigma hg, x197_om_xx hg, x197_om_xyx hg,
    x197_om_yxx hg, fun x y z => ⟨x197_om_swap12 hg x y z, x197_om_swap23 hg x y z⟩,
    fun c x y z hc => x197_om_scale hg c hc x y z⟩

section X197Val

variable {R : Type} [CommRing R] (val : R → ℤ)

theorem x197_Padd
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (k : ℤ) (a b : R) (ha : a = 0 ∨ k < val a) (hb : b = 0 ∨ k < val b) :
    a + b = 0 ∨ k < val (a + b) := by
  by_cases h0 : a = 0
  · rw [h0, zero_add]; exact hb
  by_cases h1 : b = 0
  · rw [h1, add_zero]; exact ha
  by_cases h2 : a + b = 0
  · exact Or.inl h2
  right
  have := hvu a b h0 h1 h2
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  omega

theorem x197_Qadd
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (k : ℤ) (a b : R) (ha : a = 0 ∨ k ≤ val a) (hb : b = 0 ∨ k ≤ val b) :
    a + b = 0 ∨ k ≤ val (a + b) := by
  by_cases h0 : a = 0
  · rw [h0, zero_add]; exact hb
  by_cases h1 : b = 0
  · rw [h1, add_zero]; exact ha
  by_cases h2 : a + b = 0
  · exact Or.inl h2
  right
  have := hvu a b h0 h1 h2
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  omega

theorem x197_pickA
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (hvn : ∀ a : R, a ≠ 0 → val (-a) = val a)
    (A B C E : R) (hA : A ≠ 0) (hB : B = 0 ∨ val A < val B) (hC : C = 0 ∨ val A < val C)
    (hE : E = 0 ∨ val A < val E) : A + B + C + E ≠ 0 := by
  have hu := x197_Padd val hvu _ _ _ (x197_Padd val hvu _ _ _ hB hC) hE
  intro h
  have e : B + C + E = -A := by linear_combination h
  rw [e] at hu
  rcases hu with hu | hu
  · exact hA (neg_eq_zero.mp hu)
  · rw [hvn A hA] at hu; omega

theorem x197_pickB
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (hvn : ∀ a : R, a ≠ 0 → val (-a) = val a)
    (A B C E : R) (hB : B ≠ 0) (hA : A = 0 ∨ val B < val A) (hC : C = 0 ∨ val B < val C)
    (hE : E = 0 ∨ val B < val E) : A + B + C + E ≠ 0 := by
  have := x197_pickA val hvu hvn B A C E hB hA hC hE
  rwa [add_comm B A] at this

theorem x197_pickC
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (hvn : ∀ a : R, a ≠ 0 → val (-a) = val a)
    (A B C E : R) (hC : C ≠ 0) (hA : A = 0 ∨ val C < val A) (hB : B = 0 ∨ val C < val B)
    (hE : E = 0 ∨ val C < val E) : A + B + C + E ≠ 0 := by
  have := x197_pickA val hvu hvn C A B E hC hA hB hE
  have e : C + A + B + E = A + B + C + E := by abel
  rwa [e] at this

theorem x197_sum4
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (hvn : ∀ a : R, a ≠ 0 → val (-a) = val a)
    (A B C E : R) (a b c : ℤ)
    (hA : A = 0 ∨ (A ≠ 0 ∧ val A = a)) (hB : B = 0 ∨ (B ≠ 0 ∧ val B = b))
    (hC : C = 0 ∨ (C ≠ 0 ∧ val C = c))
    (ha : a % 3 = 0) (hb : b % 3 = 1) (hc : c % 3 = 2) (hne : ¬(A = 0 ∧ B = 0 ∧ C = 0))
    (hE : E = 0 ∨ (A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ E ≠ 0 ∧ a + b + c ≤ 3 * val E)) :
    A + B + C + E ≠ 0 := by
  rcases hA with hA0 | ⟨hA0, hAv⟩ <;> rcases hB with hB0 | ⟨hB0, hBv⟩ <;>
    rcases hC with hC0 | ⟨hC0, hCv⟩ <;>
    rcases hE with hE0 | ⟨hA1, hB1, hC1, hE1, hEv⟩
  all_goals
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with o1 | o1 <;>
    rcases lt_or_gt_of_ne (show a ≠ c by omega) with o2 | o2 <;>
    rcases lt_or_gt_of_ne (show b ≠ c by omega) with o3 | o3
  all_goals
    first
    | exact absurd ‹A = 0› ‹A ≠ 0›
    | exact absurd ‹B = 0› ‹B ≠ 0›
    | exact absurd ‹C = 0› ‹C ≠ 0›
    | exact absurd ⟨‹A = 0›, ‹B = 0›, ‹C = 0›⟩ hne
    | (refine x197_pickA val hvu hvn A B C E ‹_› ?_ ?_ ?_ <;>
        first | exact Or.inl ‹_› | (right; omega))
    | (refine x197_pickB val hvu hvn A B C E ‹_› ?_ ?_ ?_ <;>
        first | exact Or.inl ‹_› | (right; omega))
    | (refine x197_pickC val hvu hvn A B C E ‹_› ?_ ?_ ?_ <;>
        first | exact Or.inl ‹_› | (right; omega))

end X197Val

theorem x197_scale_l {R : Type} [CommRing R] {σ : R → R} {π : R} (hg : X197Good σ π) (c : R)
    (hc : σ c = c) (x y : R × R × R) :
    cycMul (·+·) (·*·) σ π x (cycScale (·*·) c y) = cycScale (·*·) c (cycMul (·+·) (·*·) σ π x y) ∧
    cycMul (·+·) (·*·) σ π (cycScale (·*·) c y) x = cycScale (·*·) c (cycMul (·+·) (·*·) σ π y x) := by
  obtain ⟨x0, x1, x2⟩ := x; obtain ⟨y0, y1, y2⟩ := y
  simp only [cycMul, cycScale, hg.mul, hc, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring

theorem x197_nrd_ne {R : Type} [CommRing R] (σ : R → R) (π : R) (val : R → ℤ)
    (hdom : ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0)
    (hg : X197Good σ π)
    (hvm : ∀ a b : R, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b)
    (hvn : ∀ a : R, a ≠ 0 → val (-a) = val a)
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (hvs : ∀ a : R, a ≠ 0 → val (σ a) = val a)
    (hπ0 : π ≠ 0) (hv : val π % 3 = 1)
    (x : R × R × R) (hx : x ≠ cycZero 0) :
    cycNrd (·+·) Neg.neg (·*·) σ π x ≠ 0 := by
  have hσne : ∀ a, a ≠ 0 → σ a ≠ 0 := fun a ha h => ha (by rw [← hg.cube a, h, hg.zero, hg.zero])
  have hv3 : ∀ p q r : R, p ≠ 0 → q ≠ 0 → r ≠ 0 →
      p * (q * r) ≠ 0 ∧ val (p * (q * r)) = val p + val q + val r := by
    intro p q r hp hq hr
    refine ⟨hdom _ _ hp (hdom _ _ hq hr), ?_⟩
    rw [hvm _ _ hp (hdom _ _ hq hr), hvm _ _ hq hr]; ring
  have hs1 : ∀ a : R, a ≠ 0 → σ a ≠ 0 ∧ val (σ a) = val a := fun a ha => ⟨hσne a ha, hvs a ha⟩
  have hs2 : ∀ a : R, a ≠ 0 → σ (σ a) ≠ 0 ∧ val (σ (σ a)) = val a := fun a ha =>
    ⟨hσne _ (hσne a ha), by rw [hvs _ (hσne a ha), hvs a ha]⟩
  have hN : ∀ a : R, a ≠ 0 → (a * (σ a * σ (σ a))) ≠ 0 ∧ val (a * (σ a * σ (σ a))) = 3 * val a := by
    intro a ha
    obtain ⟨h1, h2⟩ := hv3 a (σ a) (σ (σ a)) ha (hs1 a ha).1 (hs2 a ha).1
    refine ⟨h1, ?_⟩
    rw [h2, (hs1 a ha).2, (hs2 a ha).2]; ring
  obtain ⟨x0, x1, x2⟩ := x
  simp only [cycNrd, fieldNorm]
  have hππ : π * π ≠ 0 := hdom _ _ hπ0 hπ0
  refine x197_sum4 val hvu hvn _ _ _ _ (3 * val x0) (val π + 3 * val x1)
    (2 * val π + 3 * val x2) ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_ ?_
  · by_cases h : x0 = 0
    · left; simp [h, hg.zero]
    · right; exact hN x0 h
  · by_cases h : x1 = 0
    · left; simp [h, hg.zero]
    · right
      refine ⟨hdom _ _ hπ0 (hN x1 h).1, ?_⟩
      rw [hvm _ _ hπ0 (hN x1 h).1, (hN x1 h).2]
  · by_cases h : x2 = 0
    · left; simp [h, hg.zero]
    · right
      refine ⟨hdom _ _ hππ (hN x2 h).1, ?_⟩
      rw [hvm _ _ hππ (hN x2 h).1, (hN x2 h).2, hvm _ _ hπ0 hπ0]; ring
  · rintro ⟨hA, hB, hC⟩
    apply hx
    have h0 : x0 = 0 := by
      by_contra h; exact (hN x0 h).1 hA
    have h1 : x1 = 0 := by
      by_contra h; exact hdom _ _ hπ0 (hN x1 h).1 hB
    have h2 : x2 = 0 := by
      by_contra h; exact hdom _ _ hππ (hN x2 h).1 hC
    simp [h0, h1, h2, cycZero]
  · by_cases h0 : x0 = 0
    · left; simp [h0, hg.zero]
    by_cases h1 : x1 = 0
    · left; simp [h1, hg.zero]
    by_cases h2 : x2 = 0
    · left; simp [h2, hg.zero]
    by_cases hs0 : x0 * (σ x1 * σ (σ x2)) + σ x0 * (σ (σ x1) * x2) + σ (σ x0) * (x1 * σ x2) = 0
    · left; rw [hs0, mul_zero, neg_zero]
    right
    have c0 := hv3 x0 (σ x1) (σ (σ x2)) h0 (hs1 x1 h1).1 (hs2 x2 h2).1
    have c1 := hv3 (σ x0) (σ (σ x1)) x2 (hs1 x0 h0).1 (hs2 x1 h1).1 h2
    have c2 := hv3 (σ (σ x0)) x1 (σ x2) (hs2 x0 h0).1 h1 (hs1 x2 h2).1
    rw [(hs1 x1 h1).2, (hs2 x2 h2).2] at c0
    rw [(hs1 x0 h0).2, (hs2 x1 h1).2] at c1
    rw [(hs2 x0 h0).2, (hs1 x2 h2).2] at c2
    have hq := x197_Qadd val hvu (val x0 + val x1 + val x2)
      (x0 * (σ x1 * σ (σ x2)) + σ x0 * (σ (σ x1) * x2)) (σ (σ x0) * (x1 * σ x2))
      (x197_Qadd val hvu (val x0 + val x1 + val x2) (x0 * (σ x1 * σ (σ x2)))
        (σ x0 * (σ (σ x1) * x2)) (Or.inr (by omega)) (Or.inr (by omega)))
      (Or.inr (by omega))
    rcases hq with hq | hq
    · exact absurd hq hs0
    refine ⟨(hN x0 h0).1, hdom _ _ hπ0 (hN x1 h1).1, hdom _ _ hππ (hN x2 h2).1,
      neg_ne_zero.mpr (hdom _ _ hπ0 hs0), ?_⟩
    rw [hvn _ (hdom _ _ hπ0 hs0), hvm _ _ hπ0 hs0]
    omega

theorem x197_part2_gen {R : Type} [CommRing R] (inv σ : R → R) (π : R) (val : R → ℤ)
    (hinv : ∀ a : R, a ≠ 0 → a * inv a = 1)
    (hg : X197Good σ π)
    (hvm : ∀ a b : R, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b)
    (hvn : ∀ a : R, a ≠ 0 → val (-a) = val a)
    (hvu : ∀ a b : R, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b))
    (hvs : ∀ a : R, a ≠ 0 → val (σ a) = val a)
    (hπ0 : π ≠ 0) (hv : val π % 3 = 1)
    (x : R × R × R) (hx : x ≠ cycZero 0) :
    cycNrd (·+·) Neg.neg (·*·) σ π x ≠ 0 ∧
    cycMul (·+·) (·*·) σ π x (cycScale (·*·) (inv (cycNrd (·+·) Neg.neg (·*·) σ π x))
      (cycAdj (·+·) Neg.neg (·*·) σ π x)) = cycOne 0 1 ∧
    cycMul (·+·) (·*·) σ π (cycScale (·*·) (inv (cycNrd (·+·) Neg.neg (·*·) σ π x))
      (cycAdj (·+·) Neg.neg (·*·) σ π x)) x = cycOne 0 1 := by
  have hdom : ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
    intro a b ha hb h
    apply hb
    calc b = (a * inv a) * b := by rw [hinv a ha, one_mul]
      _ = inv a * (a * b) := by ring
      _ = 0 := by rw [h, mul_zero]
  have hs1 : σ 1 = 1 := by
    have h := hg.mul π 1
    rw [mul_one, hg.pi] at h
    by_contra hne
    exact hdom π (σ 1 - 1) hπ0 (sub_ne_zero.mpr hne) (by linear_combination -h)
  have hn := x197_nrd_ne σ π val hdom hg hvm hvn hvu hvs hπ0 hv x hx
  refine ⟨hn, ?_⟩
  have hσn := x197_nrd_sigma hg x
  set n := cycNrd (·+·) Neg.neg (·*·) σ π x with hn_def
  have hc1 := hinv _ hn
  have hσc : σ (inv n) = inv n := by
    have h1 : σ (inv n) * n = 1 := by
      calc σ (inv n) * n = σ (inv n) * σ n := by rw [hσn]
        _ = σ (inv n * n) := (hg.mul _ _).symm
        _ = 1 := by rw [mul_comm, hc1, hs1]
    calc σ (inv n) = σ (inv n) * (n * inv n) := by rw [hc1, mul_one]
      _ = inv n := by rw [← mul_assoc, h1, one_mul]
  obtain ⟨hl, hr⟩ := x197_scale_l hg _ hσc x (cycAdj (·+·) Neg.neg (·*·) σ π x)
  rw [hl, hr, (x197_adj hg x).1, (x197_adj hg x).2]
  simp only [cycScale, cycEmbed, cycOne, mul_zero, Prod.mk.injEq, and_true]
  rw [mul_comm]
  exact ⟨hc1, hc1⟩

theorem x197_part2 : ∀ (L : Type) (zero one : L) (add mul : L → L → L) (neg inv σ : L → L) (π : L) (val : L → Int),
      (∀ a b c, add (add a b) c = add a (add b c)) →
      (∀ a b, add a b = add b a) →
      (∀ a, add zero a = a) →
      (∀ a, add (neg a) a = zero) →
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a b, mul a b = mul b a) →
      (∀ a, mul one a = a) →
      (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) →
      (∀ a, a ≠ zero → mul a (inv a) = one) →
      (∀ a : L, a = zero ∨ a ≠ zero) →
      (∀ a b, σ (add a b) = add (σ a) (σ b)) →
      (∀ a b, σ (mul a b) = mul (σ a) (σ b)) →
      (∀ a, σ (σ (σ a)) = a) →
      σ π = π →
      (∀ a b, a ≠ zero → b ≠ zero → val (mul a b) = val a + val b) →
      (∀ a, a ≠ zero → val (neg a) = val a) →
      (∀ a b, a ≠ zero → b ≠ zero → add a b ≠ zero → min (val a) (val b) ≤ val (add a b)) →
      (∀ a, a ≠ zero → val (σ a) = val a) →
      π ≠ zero →
      val π % 3 = 1 →
      ∀ x : L × L × L, x ≠ cycZero zero →
        let nrd := cycNrd add neg mul σ π x
        let xInv := cycScale mul (inv nrd) (cycAdj add neg mul σ π x)
        nrd ≠ zero ∧
        cycMul add mul σ π x xInv = cycOne zero one ∧
        cycMul add mul σ π xInv x = cycOne zero one := by
  intro L zero one add mul neg inv σ π val h1 h2 h3 h4 h5 h6 h7 h8 hinv _ hsa hsm hs3 hsp hvm hvn
    hvu hvs hπ0 hv x hx
  letI : CommRing L := x197CR L zero one add mul neg h1 h2 h3 h4 h5 h6 h7 h8
  have hg : X197Good (R := L) σ π := ⟨hsa, hsm, hs3, hsp⟩
  exact x197_part2_gen inv σ π val hinv hg hvm hvn hvu hvs hπ0 hv x hx

theorem x197_nrd_shift {R : Type} [NonUnitalCommRing R] {σ : R → R} {π : R} (hg : X197Good σ π)
    (a b c : R) :
    cycNrd (·+·) Neg.neg (·*·) σ π (π * a, b, c) = π * cycNrd (·+·) Neg.neg (·*·) σ π (b, c, a) := by
  simp only [cycNrd, fieldNorm, hg.mul, hg.pi, hg.cube]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

theorem x197_nrd_split {R : Type} [NonUnitalCommRing R] (σ : R → R) (π : R) (a b c : R) :
    cycNrd (·+·) Neg.neg (·*·) σ π (a, b, c) = a * (σ a * σ (σ a)) +
      π * (b * (σ b * σ (σ b)) + π * (c * (σ c * σ (σ c))) +
        -(a * (σ b * σ (σ c)) + σ a * (σ (σ b) * c) + σ (σ a) * (b * σ c))) := by
  simp only [cycNrd, fieldNorm]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

/-- The ring structure of `ℤ[t]/(t³ + t² - 2t - 1)` on integer triples. -/
def x197O7 : CommRing (Int × Int × Int) :=
  x197CR (Int × Int × Int) (0, 0, 0) (1, 0, 0) addO7 mulO7 negO7
    (fun a b c => by
      obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b; obtain ⟨c0, c1, c2⟩ := c
      simp only [addO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun a b => by
      obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
      simp only [addO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun a => by obtain ⟨a0, a1, a2⟩ := a; simp only [addO7, zero_add])
    (fun a => by obtain ⟨a0, a1, a2⟩ := a; simp only [addO7, negO7, neg_add_cancel])
    (fun a b c => by
      obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b; obtain ⟨c0, c1, c2⟩ := c
      simp only [mulO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun a b => by
      obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
      simp only [mulO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun a => by
      obtain ⟨a0, a1, a2⟩ := a
      simp only [mulO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun a b c => by
      obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b; obtain ⟨c0, c1, c2⟩ := c
      simp only [mulO7, addO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)

theorem x197_sig_mul (a b : Int × Int × Int) :
    sigmaO7 (mulO7 a b) = mulO7 (sigmaO7 a) (sigmaO7 b) := by
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
  simp only [sigmaO7, mulO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x197_sig_cube (a : Int × Int × Int) : sigmaO7 (sigmaO7 (sigmaO7 a)) = a := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [sigmaO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x197_sig_add (a b : Int × Int × Int) :
    sigmaO7 (addO7 a b) = addO7 (sigmaO7 a) (sigmaO7 b) := by
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
  simp only [sigmaO7, addO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem x197_O7good : @X197Good (Int × Int × Int) (@CommRing.toNonUnitalCommRing _ x197O7)
    sigmaO7 (2, 0, 0) :=
  @X197Good.mk (Int × Int × Int) (@CommRing.toNonUnitalCommRing _ x197O7) sigmaO7 (2, 0, 0)
    x197_sig_add x197_sig_mul x197_sig_cube (by decide)

theorem x197_O7shift (a b c : Int × Int × Int) :
    cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (mulO7 (2, 0, 0) a, b, c) =
      mulO7 (2, 0, 0) (cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (b, c, a)) :=
  @x197_nrd_shift _ (@CommRing.toNonUnitalCommRing _ x197O7) _ _ x197_O7good a b c

theorem x197_O7split (a b c : Int × Int × Int) :
    ∃ t, cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (a, b, c) =
      addO7 (mulO7 a (mulO7 (sigmaO7 a) (sigmaO7 (sigmaO7 a)))) (mulO7 (2, 0, 0) t) :=
  ⟨_, @x197_nrd_split _ (@CommRing.toNonUnitalCommRing _ x197O7) sigmaO7 (2, 0, 0) a b c⟩

theorem x197_pimul (t : Int × Int × Int) : mulO7 (2, 0, 0) t = (2 * t.1, 2 * t.2.1, 2 * t.2.2) := by
  simp only [mulO7, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Multiplication of `O₇` reduced mod 2. -/
def x197mul2 (a b : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (a.1 * b.1 + (a.2.1 * b.2.2 + a.2.2 * b.2.1) - a.2.2 * b.2.2,
   (a.1 * b.2.1 + a.2.1 * b.1) + 2 * (a.2.1 * b.2.2 + a.2.2 * b.2.1) - a.2.2 * b.2.2,
   (a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1) - (a.2.1 * b.2.2 + a.2.2 * b.2.1) +
     3 * (a.2.2 * b.2.2))

/-- Frobenius of `O₇` reduced mod 2. -/
def x197sig2 (a : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (a.1 - 2 * a.2.1 + 3 * a.2.2, -a.2.2, a.2.1 - a.2.2)

/-- Reduction mod 2. -/
def x197red (a : Int × Int × Int) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ((a.1 : ZMod 2), (a.2.1 : ZMod 2), (a.2.2 : ZMod 2))

theorem x197_red_mul (a b : Int × Int × Int) :
    x197red (mulO7 a b) = x197mul2 (x197red a) (x197red b) := by
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
  simp only [x197red, mulO7, x197mul2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem x197_red_sig (a : Int × Int × Int) : x197red (sigmaO7 a) = x197sig2 (x197red a) := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [x197red, sigmaO7, x197sig2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem x197_norm2 : ∀ r : ZMod 2 × ZMod 2 × ZMod 2,
    x197mul2 r (x197mul2 (x197sig2 r) (x197sig2 (x197sig2 r))) = (0, 0, 0) → r = (0, 0, 0) := by
  decide

theorem x197_even (a : Int × Int × Int) (t : Int × Int × Int)
    (h : mulO7 a (mulO7 (sigmaO7 a) (sigmaO7 (sigmaO7 a))) = mulO7 (2, 0, 0) t) :
    ∃ a', a = mulO7 (2, 0, 0) a' := by
  have h2 := congrArg x197red h
  simp only [x197_red_mul, x197_red_sig, x197_pimul] at h2
  have h3 : x197red (2 * t.1, 2 * t.2.1, 2 * t.2.2) = (0, 0, 0) := by
    simp only [x197red, Int.cast_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul])
  rw [h3] at h2
  have h4 := x197_norm2 (x197red a) h2
  simp only [x197red, Prod.mk.injEq] at h4
  obtain ⟨e0, e1, e2⟩ := h4
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e0 e1 e2
  obtain ⟨q0, hq0⟩ := e0; obtain ⟨q1, hq1⟩ := e1; obtain ⟨q2, hq2⟩ := e2
  refine ⟨(q0, q1, q2), ?_⟩
  rw [x197_pimul]
  obtain ⟨a0, a1, a2⟩ := a
  simp only at hq0 hq1 hq2
  simp only [hq0, hq1, hq2]
  norm_num

theorem x197_step (a b c : Int × Int × Int)
    (h : cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (a, b, c) = (0, 0, 0)) :
    ∃ a', a = mulO7 (2, 0, 0) a' ∧
      cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (b, c, a') = (0, 0, 0) := by
  obtain ⟨t, ht⟩ := x197_O7split a b c
  have h1 := h
  rw [ht] at h1
  have hN : mulO7 a (mulO7 (sigmaO7 a) (sigmaO7 (sigmaO7 a))) = mulO7 (2, 0, 0) (negO7 t) := by
    rw [x197_pimul] at h1 ⊢
    generalize mulO7 a (mulO7 (sigmaO7 a) (sigmaO7 (sigmaO7 a))) = N at h1 ⊢
    obtain ⟨n0, n1, n2⟩ := N; obtain ⟨t0, t1, t2⟩ := t
    simp only [addO7, negO7, Prod.mk.injEq] at h1 ⊢
    omega
  obtain ⟨a', rfl⟩ := x197_even a _ hN
  refine ⟨a', rfl, ?_⟩
  rw [x197_O7shift, x197_pimul] at h
  generalize cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) (b, c, a') = S at h ⊢
  obtain ⟨s0, s1, s2⟩ := S
  simp only [Prod.mk.injEq] at h ⊢
  omega

/-- Size of an element of `D₇`. -/
def x197sz (x : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)) : ℕ :=
  x.1.1.natAbs + x.1.2.1.natAbs + x.1.2.2.natAbs + x.2.1.1.natAbs + x.2.1.2.1.natAbs +
    x.2.1.2.2.natAbs + x.2.2.1.natAbs + x.2.2.2.1.natAbs + x.2.2.2.2.natAbs

set_option maxHeartbeats 1000000 in
theorem x197_desc (n : ℕ) : ∀ x, x197sz x = n →
    cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) x = (0, 0, 0) → x = cycZero (0, 0, 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', rfl, h1⟩ := x197_step a b c h
    obtain ⟨b', rfl, h2⟩ := x197_step b c a' h1
    obtain ⟨c', rfl, h3⟩ := x197_step c a' b' h2
    have hsz : x197sz (mulO7 (2, 0, 0) a', mulO7 (2, 0, 0) b', mulO7 (2, 0, 0) c') =
        2 * x197sz (a', b', c') := by
      simp only [x197sz, x197_pimul, Int.natAbs_mul]
      norm_num
      ring
    by_cases hz : x197sz (a', b', c') = 0
    · clear h h1 h2 h3 ih hx hsz
      obtain ⟨a0, a1, a2⟩ := a'; obtain ⟨b0, b1, b2⟩ := b'; obtain ⟨c0, c1, c2⟩ := c'
      simp only [x197sz] at hz
      simp only [Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at hz
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
      simp only [x197_pimul, cycZero, mul_zero]
    · have hlt : x197sz (a', b', c') < n := by
        rw [← hx, hsz]
        generalize x197sz (a', b', c') = m at hz ⊢
        omega
      have := ih _ hlt (a', b', c') rfl h3
      simp only [cycZero, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      simp only [x197_pimul, cycZero, mul_zero]

theorem x197_part4 : (let zero7 : Int × Int × Int := (0, 0, 0)
     let one7 : Int × Int × Int := (1, 0, 0)
     let pi7 : Int × Int × Int := (2, 0, 0)
     (∀ a, sigmaO7 (sigmaO7 (sigmaO7 a)) = a) ∧
     (∀ a b, sigmaO7 (mulO7 a b) = mulO7 (sigmaO7 a) (sigmaO7 b)) ∧
     sigmaO7 pi7 = pi7 ∧
     sigmaO7 (0, 1, 0) ≠ (0, 1, 0) ∧
     (∀ x : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int),
       cycNrd addO7 negO7 mulO7 sigmaO7 pi7 x = zero7 → x = cycZero zero7) ∧
     (let xW := ((1, 3, 0), zero7, zero7)
      let yW := (zero7, one7, zero7)
      let zW := (zero7, zero7, (0, 1, 0))
      cycTrd addO7 sigmaO7 xW = zero7 ∧
      cycTrd addO7 sigmaO7 yW = zero7 ∧
      cycTrd addO7 sigmaO7 zW = zero7 ∧
      altTrilinear addO7 negO7 mulO7 sigmaO7 pi7 xW yW zW ≠ zero7)) := by
  intro zero7 one7 pi7
  refine ⟨x197_sig_cube, x197_sig_mul, by decide, by decide,
    fun x hx => x197_desc _ x rfl hx, ?_⟩
  decide

theorem OMA.solution : type_of% @OMA.S_mo_386608.main :=
  ⟨x197_part1, x197_part2, x197_part3, x197_part4⟩
