import OMAStatements.S_mo_285803
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_285803

abbrev rmodACS {R : Type} [CommRing R] (M : RMod R) : AddCommSemigroup M.carrier where
  add := M.add
  add_assoc := M.add_assoc
  add_comm := M.add_comm

theorem rmod_rearr {R : Type} [CommRing R] (M : RMod R) (a b p q r s : M.carrier) :
    M.add (M.add a b) (M.add (M.add p q) (M.add r s)) =
      M.add (M.add (M.add a p) (M.add b s)) (M.add q r) := by
  let _ := rmodACS M
  show (a + b) + ((p + q) + (r + s)) = ((a + p) + (b + s)) + (q + r)
  ac_rfl

theorem part1 : ∀ (R : Type) [CommRing R] (O : HopfOperad R),
      (∀ {m n} (μ : (O.op m).carrier) (ν : Fin m → (O.op n).carrier),
        O.counit (O.comp μ ν) = O.counit μ * (List.ofFn (fun i => O.counit (ν i))).foldr (· * ·) 1) →
      IsOperadMorph O (baseEndOperad R) (fun {n} x => O.counit (n := n) x) := by
  intro R _ O h
  refine ⟨fun n => ⟨(O.counit_lin n).1, (O.counit_lin n).2⟩, O.counit_id, ?_⟩
  intro m n μ ν
  exact h μ ν

theorem part2 : ∀ (R : Type) [CommRing R] (O : HopfOperad R) (E1 E2 : EndOperad R)
       (α1 : {n : Nat} → (O.op n).carrier → (E1.carrier n).carrier)
       (α2 : {n : Nat} → (O.op n).carrier → (E2.carrier n).carrier),
      IsOperadMorph O E1 α1 → IsOperadMorph O E2 α2 →
      ∀ {n} (μ : (O.op n).carrier) (f1 : (E1.carrier n).carrier → R) (f2 : (E2.carrier n).carrier → R),
        (∀ x y, f1 ((E1.carrier n).add x y) = f1 x + f1 y) →
        (∀ r x, f1 ((E1.carrier n).smul r x) = r * f1 x) →
        (∀ x y, f2 ((E2.carrier n).add x y) = f2 x + f2 y) →
        (∀ r x, f2 ((E2.carrier n).smul r x) = r * f2 x) →
        ((O.delta μ).map (fun p => f1 (α1 p.1) * O.counit p.2)).foldr (· + ·) 0 = f1 (α1 μ) ∧
        ((O.delta μ).map (fun p => O.counit p.1 * f2 (α2 p.2))).foldr (· + ·) 0 = f2 (α2 μ) := by
  intro R _ O E1 E2 α1 α2 h1 h2 n μ f1 f2 a1 s1 a2 s2
  refine ⟨O.delta_counit_right μ (fun x => f1 (α1 x)) ?_ ?_,
    O.delta_counit_left μ (fun x => f2 (α2 x)) ?_ ?_⟩
  · intro a b
    have e : α1 ((O.op n).add a b) = (E1.carrier n).add (α1 a) (α1 b) := (h1.1 n).1 a b
    rw [e, a1]
  · intro r a
    have e : α1 ((O.op n).smul r a) = (E1.carrier n).smul r (α1 a) := (h1.1 n).2 r a
    rw [e, s1]
  · intro a b
    have e : α2 ((O.op n).add a b) = (E2.carrier n).add (α2 a) (α2 b) := (h2.1 n).1 a b
    rw [e, a2]
  · intro r a
    have e : α2 ((O.op n).smul r a) = (E2.carrier n).smul r (α2 a) := (h2.1 n).2 r a
    rw [e, s2]

theorem part3 : ∀ (ε : Mat2 → Int),
      (∀ X Y, ε (mat2Add X Y) = ε X + ε Y) →
      (∀ X Y, ε (mat2Mul X Y) = ε X * ε Y) →
      ε mat2One ≠ 1 := by
  intro ε hadd hmul h1
  have e1 : mat2One = mat2Add ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ := by
    simp [mat2One, mat2Add]
  have e2 : (⟨1, 0, 0, 0⟩ : Mat2) = mat2Mul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ := by
    simp [mat2Mul]
  have e3 : (⟨0, 0, 0, 1⟩ : Mat2) = mat2Mul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ := by
    simp [mat2Mul]
  rw [e1, hadd, e2, e3, hmul, hmul] at h1
  rw [mul_comm (ε ⟨0, 0, 1, 0⟩)] at h1
  generalize ε ⟨0, 1, 0, 0⟩ * ε ⟨0, 0, 1, 0⟩ = t at h1
  omega

theorem part4 : ∀ (R : Type) [CommRing R] (A : DGAlg R) (φ1 φ2 : A.odd.carrier),
      IsMC A φ1 → IsMC A φ2 →
      A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero →
      IsMC A (A.odd.add φ1 φ2) := by
  intro R _ A φ1 φ2 h1 h2 h3
  unfold IsMC at *
  rw [A.dO_lin.1, A.mulOO_add_L, A.mulOO_add_R, A.mulOO_add_R, rmod_rearr, h1, h2, h3,
    A.even.zero_add, A.even.zero_add]

abbrev zRMod : RMod Int where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul

def witA : DGAlg Int where
  even := zRMod
  odd := zRMod
  one := (1 : Int)
  mulEE := fun (a b : Int) => a * b
  mulEO := fun (a b : Int) => a * b
  mulOE := fun (a b : Int) => a * b
  mulOO := fun _ _ => (0 : Int)
  dE := fun _ => (0 : Int)
  dO := fun _ => (0 : Int)
  mulEE_assoc := fun a b c => Int.mul_assoc a b c
  mulEO_assoc := fun a b c => Int.mul_assoc a b c
  mulOE_assoc := fun a b c => Int.mul_assoc a b c
  mulOO_assoc_L := fun _ _ _ => rfl
  mulOO_assoc_R := fun a _ c => by show (0 : Int) * c = a * 0; simp
  one_mulE := fun a => Int.one_mul a
  one_mulO := fun a => Int.one_mul a
  mulE_one := fun a => Int.mul_one a
  mulO_one := fun a => Int.mul_one a
  dE_lin := ⟨fun _ _ => by show (0 : Int) = 0 + 0; simp, fun r _ => by show (0 : Int) = r * 0; simp⟩
  dO_lin := ⟨fun _ _ => by show (0 : Int) = 0 + 0; simp, fun r _ => by show (0 : Int) = r * 0; simp⟩
  d_sq_E := fun _ => rfl
  d_sq_O := fun _ => rfl
  mulEE_add_L := fun a1 a2 b => Int.add_mul a1 a2 b
  mulEE_add_R := fun a b1 b2 => Int.mul_add a b1 b2
  mulOO_add_L := fun _ _ _ => by show (0 : Int) = 0 + 0; simp
  mulOO_add_R := fun _ _ _ => by show (0 : Int) = 0 + 0; simp
  mulEO_add_L := fun a1 a2 b => Int.add_mul a1 a2 b
  mulEO_add_R := fun a b1 b2 => Int.mul_add a b1 b2
  mulOE_add_L := fun a1 a2 b => Int.add_mul a1 a2 b
  mulOE_add_R := fun a b1 b2 => Int.mul_add a b1 b2
  d_leibniz_EE := fun a b => by show (0 : Int) = 0 * b + a * 0; simp
  d_leibniz_EO := fun a _ => by show (0 : Int) = 0 + a * 0; simp
  d_leibniz_OE := fun _ b => by show (0 : Int) = 0 * b + -0; simp
  d_leibniz_OO := fun a b => by show (0 : Int) = 0 * b + -(a * 0); simp

theorem part5 : ∃ (A : DGAlg Int) (φ1 φ2 : A.odd.carrier),
      φ1 ≠ A.odd.zero ∧ φ2 ≠ A.odd.zero ∧ A.odd.add φ1 φ2 ≠ A.odd.zero ∧
      IsMC A φ1 ∧ IsMC A φ2 ∧
      A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero ∧
      IsMC A (A.odd.add φ1 φ2) := by
  refine ⟨witA, (1 : Int), (1 : Int), ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · show (1 : Int) ≠ 0; omega
  · show (1 : Int) ≠ 0; omega
  · show (1 : Int) + 1 ≠ 0; omega

end OMA.S_mo_285803

theorem OMA.solution : type_of% @OMA.S_mo_285803.main :=
  ⟨OMA.S_mo_285803.part1, OMA.S_mo_285803.part2, OMA.S_mo_285803.part3,
    OMA.S_mo_285803.part4, OMA.S_mo_285803.part5⟩
