import OMAStatements.S_mo_461939
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w5B

open OMA.S_mo_461939

section ring
variable (R : CRing)

theorem r_add_zero (x : R.carrier) : R.add x R.zero = x := by rw [R.add_comm, R.zero_add]
theorem r_mul_one (x : R.carrier) : R.mul x R.one = x := by rw [R.mul_comm, R.one_mul]
theorem r_rdist (x y z : R.carrier) : R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z, R.mul_comm z]
theorem r_cancel (a b : R.carrier) (h : R.add a b = a) : b = R.zero := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [R.add_left_neg]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.zero := by rw [h, R.add_left_neg]
theorem r_zero_mul (x : R.carrier) : R.mul R.zero x = R.zero := by
  apply r_cancel R (R.mul R.zero x)
  rw [← r_rdist, R.zero_add]

def toCR : CommRing R.carrier where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  neg := R.neg
  sub := fun a b => R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := r_add_zero R
  add_comm := R.add_comm
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := r_mul_one R
  left_distrib := R.left_distrib
  right_distrib := r_rdist R
  zero_mul := r_zero_mul R
  mul_zero := fun x => by
    show R.mul x R.zero = R.zero
    rw [R.mul_comm]; exact r_zero_mul R x
  mul_comm := R.mul_comm

end ring

open Classical in
theorem kl_triv (R : CRing) (hR : KockLawvere R) (x : R.carrier) : x = R.zero := by
  let _ := toCR R
  have qa : ∀ a b : R.carrier, R.add a b = a + b := fun _ _ => rfl
  have qm : ∀ a b : R.carrier, R.mul a b = a * b := fun _ _ => rfl
  have q0 : R.zero = 0 := rfl
  have q1 : R.one = 1 := rfl
  obtain ⟨b, hb, -⟩ := hR (fun d => if d.val = R.zero then R.zero else R.one)
  have hall : ∀ d : D R, d.val = R.zero := by
    intro d
    by_contra hd
    have h1 := hb d
    have hz : (zeroD R).val = R.zero := rfl
    rw [if_neg hd, hz, if_pos rfl] at h1
    have hdd := d.property
    apply hd
    simp only [qa, qm, q0, q1] at h1 hdd ⊢
    linear_combination d.val * h1 + b * hdd
  obtain ⟨c, hc, hu⟩ := hR (fun _ => R.zero)
  have h2 := hu (R.add c R.one) (fun d => by rw [hall d]; simp only [qa, qm, q0]; ring)
  simp only [qa, q0, q1] at h2 ⊢
  linear_combination x * h2

theorem part14 :
    (∀ R : CRing, KockLawvere R →
      (∀ a b : R.carrier, (∀ d : D R, R.mul a d.val = R.mul b d.val) → a = b) ∧
      (R.zero ≠ R.one → ¬ ∀ d : D R, d.val = R.zero)) ∧
    (∀ R : CRing, KockLawvere R → R.zero ≠ R.one →
      ¬ ∃ eqZero : D R → Bool, ∀ d : D R, eqZero d = true ↔ d.val = R.zero) ∧
    (∀ R : CRing, KockLawvere R → R.zero ≠ R.one →
      (∀ x : R.carrier, R.add x x = R.zero → x = R.zero) →
      ¬ ∃ abs : R.carrier → R.carrier,
        abs R.zero = R.zero ∧
        (∀ x : R.carrier, abs (R.neg x) = abs x) ∧
        (∀ x : R.carrier, abs x = x ∨ abs x = R.neg x)) ∧
    (∀ R : CRing, KockLawvere R →
      (∀ (f : R.carrier → R.carrier) (x : R.carrier),
        ∃ y : R.carrier, HasDeriv R f x y ∧ ∀ y' : R.carrier, HasDeriv R f x y' → y' = y) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g x y₂ →
        HasDeriv R (fun t => R.add (f t) (g t)) x (R.add y₁ y₂)) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g x y₂ →
        HasDeriv R (fun t => R.mul (f t) (g t)) x (R.add (R.mul y₁ (g x)) (R.mul (f x) y₂))) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g (f x) y₂ →
        HasDeriv R (fun t => g (f t)) x (R.mul y₂ y₁))) := by
  have ne : ∀ R : CRing, KockLawvere R → R.zero ≠ R.one → False := fun R h h1 =>
    h1 (kl_triv R h R.one).symm
  refine ⟨fun R h => ⟨fun a b _ => by rw [kl_triv R h a, kl_triv R h b],
      fun h1 => (ne R h h1).elim⟩,
    fun R h h1 => (ne R h h1).elim, fun R h h1 => (ne R h h1).elim, fun R h => ?_⟩
  have t := kl_triv R h
  refine ⟨fun f x => ⟨R.zero, fun _ => (t _).trans (t _).symm, fun y' _ => t y'⟩,
    fun _ _ _ _ _ _ _ _ => (t _).trans (t _).symm,
    fun _ _ _ _ _ _ _ _ => (t _).trans (t _).symm,
    fun _ _ _ _ _ _ _ _ => (t _).trans (t _).symm⟩


def zC : CRing where
  carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  mul := fun a b => a * b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Dual numbers `A[ε]`. -/
def dual (A : CRing) : CRing where
  carrier := A.carrier × A.carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add := fun x y => (A.add x.1 y.1, A.add x.2 y.2)
  mul := fun x y => (A.mul x.1 y.1, A.add (A.mul x.1 y.2) (A.mul x.2 y.1))
  neg := fun x => (A.neg x.1, A.neg x.2)
  add_assoc := fun a b c => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  zero_add := fun a => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  add_comm := fun a b => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  add_left_neg := fun a => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  mul_assoc := fun a b c => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  one_mul := fun a => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  mul_comm := fun a b => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring
  left_distrib := fun a b c => by
    let _ := toCR A
    have qa : ∀ x y : A.carrier, A.add x y = x + y := fun _ _ => rfl
    have qm : ∀ x y : A.carrier, A.mul x y = x * y := fun _ _ => rfl
    have qn : ∀ x : A.carrier, A.neg x = -x := fun _ => rfl
    have q0 : A.zero = 0 := rfl
    have q1 : A.one = 1 := rfl
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [qa, qm, qn, q0, q1] <;> ring

theorem rh_ext {A B : CRing} (f g : S_mo_461939.RingHom A B) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have : f.toFun = g.toFun := funext h
  cases f; cases g
  simp only at this
  subst this; rfl

def iota (A : CRing) : S_mo_461939.RingHom A (dual A) where
  toFun x := (x, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    let _ := toCR A
    show ((x + y : A.carrier), (0 : A.carrier)) = (x + y, 0 + 0)
    rw [add_zero]
  map_mul x y := by
    let _ := toCR A
    show ((x * y : A.carrier), (0 : A.carrier)) = (x * y, x * 0 + 0 * y)
    rw [mul_zero, zero_mul, add_zero]

def proj (A : CRing) : S_mo_461939.RingHom (dual A) A where
  toFun x := x.1
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def psi {A B : CRing} (φ : S_mo_461939.RingHom A B) (d : D B) : S_mo_461939.RingHom (dual A) B where
  toFun x := B.add (φ.toFun x.1) (B.mul (φ.toFun x.2) d.val)
  map_zero := by
    let _ := toCR B
    show φ.toFun A.zero + φ.toFun A.zero * d.val = 0
    rw [φ.map_zero]
    show (0 : B.carrier) + 0 * d.val = 0
    ring
  map_one := by
    let _ := toCR B
    show φ.toFun A.one + φ.toFun A.zero * d.val = 1
    rw [φ.map_zero, φ.map_one]
    show (1 : B.carrier) + 0 * d.val = 1
    ring
  map_add x y := by
    let _ := toCR B
    show φ.toFun (A.add _ _) + φ.toFun (A.add _ _) * d.val =
      (φ.toFun _ + φ.toFun _ * d.val) + (φ.toFun _ + φ.toFun _ * d.val)
    rw [φ.map_add, φ.map_add]
    show (_ + _) + (_ + _) * d.val = _
    ring
  map_mul x y := by
    let _ := toCR B
    have hd : d.val * d.val = 0 := d.property
    show φ.toFun (A.mul _ _) + φ.toFun (A.add (A.mul _ _) (A.mul _ _)) * d.val =
      (φ.toFun _ + φ.toFun _ * d.val) * (φ.toFun _ + φ.toFun _ * d.val)
    rw [φ.map_mul, φ.map_add, φ.map_mul, φ.map_mul]
    show _ * _ + (_ * _ + _ * _) * d.val = _
    linear_combination (-(φ.toFun x.2 * φ.toFun y.2)) * hd

def epsD (A : CRing) : D (dual A) :=
  ⟨(A.zero, A.one), by
    let _ := toCR A
    show ((0 : A.carrier) * 0, 0 * 1 + 1 * 0) = ((0 : A.carrier), (0 : A.carrier))
    congr 1 <;> ring⟩

theorem kl5 (A : CRing) (f : InternalDFun A) :
    ∃ b : A.carrier,
      (∀ (B : CRing) (φ : S_mo_461939.RingHom A B) (d : D B),
        f.app B φ d = B.add (φ.toFun (f.app A (S_mo_461939.RingHom.id A) (zeroD A))) (B.mul (φ.toFun b) d.val)) ∧
      (∀ b' : A.carrier,
        (∀ (B : CRing) (φ : S_mo_461939.RingHom A B) (d : D B),
          f.app B φ d = B.add (φ.toFun (f.app A (S_mo_461939.RingHom.id A) (zeroD A))) (B.mul (φ.toFun b') d.val)) →
        b' = b) := by
  set e := f.app (dual A) (iota A) (epsD A) with he
  have h1 : e.1 = f.app A (S_mo_461939.RingHom.id A) (zeroD A) := by
    have := f.natural (proj A) (iota A) (epsD A)
    have c1 : S_mo_461939.RingHom.comp (proj A) (iota A) = S_mo_461939.RingHom.id A := rh_ext _ _ (fun _ => rfl)
    have c2 : mapD (proj A) (epsD A) = zeroD A := Subtype.ext rfl
    rw [c1, c2] at this
    exact this
  refine ⟨e.2, fun B φ d => ?_, fun b' hb' => ?_⟩
  · have := f.natural (psi φ d) (iota A) (epsD A)
    have c1 : S_mo_461939.RingHom.comp (psi φ d) (iota A) = φ := rh_ext _ _ (fun x => by
      let _ := toCR B
      show φ.toFun x + φ.toFun A.zero * d.val = φ.toFun x
      rw [φ.map_zero]
      show φ.toFun x + 0 * d.val = φ.toFun x
      ring)
    have c2 : mapD (psi φ d) (epsD A) = d := Subtype.ext (by
      let _ := toCR B
      show φ.toFun A.zero + φ.toFun A.one * d.val = d.val
      rw [φ.map_zero, φ.map_one]
      show (0 : B.carrier) + 1 * d.val = d.val
      ring)
    rw [c1, c2] at this
    rw [← this, ← h1]
    rfl
  · have h := congrArg Prod.snd (hb' (dual A) (iota A) (epsD A))
    rw [← he] at h
    rw [h]
    let _ := toCR A
    show b' = (0 : A.carrier) + (b' * 1 + 0 * 0)
    ring

theorem part5 : (∃ A : CRing, A.zero ≠ A.one) ∧
      (∀ (A : CRing) (f : InternalDFun A),
        ∃ b : A.carrier,
          (∀ (B : CRing) (φ : S_mo_461939.RingHom A B) (d : D B),
            f.app B φ d = B.add (φ.toFun (f.app A (S_mo_461939.RingHom.id A) (zeroD A))) (B.mul (φ.toFun b) d.val)) ∧
          (∀ b' : A.carrier,
            (∀ (B : CRing) (φ : S_mo_461939.RingHom A B) (d : D B),
              f.app B φ d = B.add (φ.toFun (f.app A (S_mo_461939.RingHom.id A) (zeroD A))) (B.mul (φ.toFun b') d.val)) →
            b' = b)) ∧
      (∀ (A : CRing) (f : InternalRFun A) (x : A.carrier),
        ∃ y : A.carrier,
          (∀ (B : CRing) (φ : S_mo_461939.RingHom A B) (d : D B),
            f.app B φ (B.add (φ.toFun x) d.val) =
              B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y) d.val)) ∧
          (∀ y' : A.carrier,
            (∀ (B : CRing) (φ : S_mo_461939.RingHom A B) (d : D B),
              f.app B φ (B.add (φ.toFun x) d.val) =
                B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y') d.val)) →
            y' = y)) := by
  refine ⟨⟨zC, Int.zero_ne_one⟩, kl5, fun A f x => ?_⟩
  let g : InternalDFun A :=
    { app := fun B φ d => f.app B φ (B.add (φ.toFun x) d.val)
      natural := fun ψ φ d => by
        rw [f.natural, ψ.map_add]
        rfl }
  have hg : ∀ (B : CRing) (φ : S_mo_461939.RingHom A B),
      φ.toFun (g.app A (S_mo_461939.RingHom.id A) (zeroD A)) = f.app B φ (φ.toFun x) := by
    intro B φ
    show φ.toFun (f.app A (S_mo_461939.RingHom.id A) (A.add x A.zero)) = _
    rw [r_add_zero, f.natural]
    rfl
  obtain ⟨b, hb, hu⟩ := kl5 A g
  refine ⟨b, fun B φ d => ?_, fun y' hy' => hu y' (fun B φ d => ?_)⟩
  · rw [← hg B φ]; exact hb B φ d
  · rw [hg B φ]; exact hy' B φ d

end OMA.X224w5B

theorem OMA.solution : type_of% @OMA.S_mo_461939.main :=
  ⟨OMA.X224w5B.part14.1, OMA.X224w5B.part14.2.1, OMA.X224w5B.part14.2.2.1,
    OMA.X224w5B.part14.2.2.2, OMA.X224w5B.part5⟩
