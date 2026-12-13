import OMAStatements.S_mo_488827
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic

namespace W31D

open OMA.S_mo_488827

theorem db_ext {k : Type*} : ∀ {u v : DbPlus k}, u.h = v.h → u.e = v.e → u.hStar = v.hStar →
    u.eStar = v.eStar → u = v
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

theorem mat_ext {k : Type*} : ∀ {X Y : Mat2 k}, X.a = Y.a → X.b = Y.b → X.c = Y.c → X.d = Y.d →
    X = Y
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

theorem gl_ext {k : Type*} [CommRing k] : ∀ {g h : GL2 k}, g.mat = h.mat → g.detInv = h.detInv →
    g = h
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

section P1

variable {k : Type*} [CommRing k]

theorem p1a (u v : DbPlus k) : u.bracket v = (v.bracket u).neg := by
  apply db_ext <;> simp only [DbPlus.bracket, DbPlus.neg] <;> ring

theorem p1b (u v w : DbPlus k) :
    ((u.bracket (v.bracket w)).add (v.bracket (w.bracket u))).add
      (w.bracket (u.bracket v)) = DbPlus.zero := by
  apply db_ext <;> simp only [DbPlus.bracket, DbPlus.add, DbPlus.zero] <;> ring

theorem p1c (u v w : DbPlus k) :
    u.pairing v = v.pairing u ∧ (u.bracket v).pairing w + v.pairing (u.bracket w) = 0 := by
  constructor
  · simp only [DbPlus.pairing]; ring
  · simp only [DbPlus.pairing, DbPlus.bracket]; ring

theorem p1d (u v : DbPlus k) (i j : Fin 4) :
    (u.bracket v).cobracket i j =
      DbPlus.adTensor u v.cobracket i j - DbPlus.adTensor v u.cobracket i j := by
  fin_cases i <;> fin_cases j <;>
    simp [DbPlus.cobracket, DbPlus.adTensor, sum4, DbPlus.bracket, DbPlus.basis,
      DbPlus.coord] <;> ring

theorem p1e (u v : DbPlus k) :
    (u.bracket v).toMat2 = u.toMat2.bracket v.toMat2 ∧
      (u.toMat2.mul v.toMat2).trace - u.toMat2.trace * v.toMat2.trace = 2 * u.pairing v := by
  constructor
  · apply mat_ext <;> simp only [DbPlus.toMat2, DbPlus.bracket, Mat2.bracket, Mat2.mul] <;> ring
  · simp only [Mat2.trace, Mat2.mul, DbPlus.toMat2, DbPlus.pairing]; ring

theorem p1f (t : k) (ht : 2 * t = 1) :
    (∀ u : DbPlus k, DbPlus.ofMat2 t u.toMat2 = u) ∧
      (∀ X : Mat2 k, (DbPlus.ofMat2 t X).toMat2 = X) := by
  constructor
  · intro u
    apply db_ext
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]; linear_combination u.h * ht
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]; linear_combination u.e * ht
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]; ring
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]
  · intro X
    apply mat_ext
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]; linear_combination X.a * ht
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]; linear_combination X.b * ht
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]
    · simp only [DbPlus.ofMat2, DbPlus.toMat2]; ring

end P1

section P2

variable {k : Type*} [CommRing k]

theorem p2a (g h l : GL2 k) : (g.mul h).mul l = g.mul (h.mul l) := by
  apply gl_ext
  · apply mat_ext <;> simp only [GL2.mul, Mat2.mul] <;> ring
  · simp only [GL2.mul]; ring

theorem p2b (g : GL2 k) : GL2.one.mul g = g ∧ g.mul GL2.one = g := by
  constructor
  · apply gl_ext
    · apply mat_ext <;> simp only [GL2.one, GL2.mul, Mat2.one, Mat2.mul] <;> ring
    · simp only [GL2.one, GL2.mul]; ring
  · apply gl_ext
    · apply mat_ext <;> simp only [GL2.one, GL2.mul, Mat2.one, Mat2.mul] <;> ring
    · simp only [GL2.one, GL2.mul]; ring

theorem p2c (g : GL2 k) : g.inv.mul g = GL2.one ∧ g.mul g.inv = GL2.one := by
  have hd := g.det_mul_inv
  simp only [Mat2.det] at hd
  constructor
  · apply gl_ext
    · apply mat_ext <;> simp only [GL2.one, GL2.inv, GL2.mul, Mat2.one, Mat2.mul] <;>
        first | ring1 | linear_combination hd
    · simp only [GL2.one, GL2.inv, GL2.mul, Mat2.det]; linear_combination hd
  · apply gl_ext
    · apply mat_ext <;> simp only [GL2.one, GL2.inv, GL2.mul, Mat2.one, Mat2.mul] <;>
        first | ring1 | linear_combination hd
    · simp only [GL2.one, GL2.inv, GL2.mul, Mat2.det]; linear_combination hd

end P2

section P3

variable {R : Type*} [CommRing R] (A : CoordDiffAlg R)

theorem dz (i : Fin 4) : A.der i 0 = 0 := by
  have h := A.der_add i 0 0
  rw [add_zero] at h
  linear_combination -h

theorem dn (i : Fin 4) (f : R) : A.der i (-f) = -A.der i f := by
  have h := A.der_add i f (-f)
  rw [add_neg_cancel, dz] at h
  linear_combination -h

theorem ds (i : Fin 4) (f g : R) : A.der i (f - g) = A.der i f - A.der i g := by
  rw [sub_eq_add_neg, A.der_add, dn, ← sub_eq_add_neg]

theorem d1 (i : Fin 4) : A.der i 1 = 0 := by
  have h := A.der_mul i 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem d2 (i : Fin 4) : A.der i 2 = 0 := by
  have h : (2 : R) = 1 + 1 := by norm_num
  rw [h, A.der_add, d1, add_zero]

theorem jac (f g h : R) :
    sklyaninBracket A f (sklyaninBracket A g h) + sklyaninBracket A g (sklyaninBracket A h f) +
      sklyaninBracket A h (sklyaninBracket A f g) = 0 := by
  have c10 : ∀ x, A.der 1 (A.der 0 x) = A.der 0 (A.der 1 x) := fun x => A.der_comm 1 0 x
  have c20 : ∀ x, A.der 2 (A.der 0 x) = A.der 0 (A.der 2 x) := fun x => A.der_comm 2 0 x
  have c30 : ∀ x, A.der 3 (A.der 0 x) = A.der 0 (A.der 3 x) := fun x => A.der_comm 3 0 x
  have c21 : ∀ x, A.der 2 (A.der 1 x) = A.der 1 (A.der 2 x) := fun x => A.der_comm 2 1 x
  have c31 : ∀ x, A.der 3 (A.der 1 x) = A.der 1 (A.der 3 x) := fun x => A.der_comm 3 1 x
  have c32 : ∀ x, A.der 3 (A.der 2 x) = A.der 2 (A.der 3 x) := fun x => A.der_comm 3 2 x
  simp only [sklyaninBracket, A.der_add, A.der_mul, ds, dn, d2, A.der_coord, c10, c20, c30,
    c21, c31, c32, Fin.isValue, Fin.reduceEq, reduceIte]
  ring

theorem p3 (f g h : R) :
    sklyaninBracket A f h = -sklyaninBracket A h f ∧
      sklyaninBracket A f (g * h) =
        sklyaninBracket A f g * h + g * sklyaninBracket A f h ∧
      sklyaninBracket A f (sklyaninBracket A g h) +
        sklyaninBracket A g (sklyaninBracket A h f) +
        sklyaninBracket A h (sklyaninBracket A f g) = 0 := by
  refine ⟨?_, ?_, jac A f g h⟩
  · simp only [sklyaninBracket]; ring
  · simp only [sklyaninBracket, A.der_mul]; ring

end P3

section P45

variable {k : Type*} [CommRing k]

theorem p4 (g h : Mat2 k) (i j : Fin 4) :
    sum4 (fun p => sum4 (fun q =>
        mulJacL h i p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g i p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [sum4, mulJacL, mulJacR, sklyaninPi, Mat2.mul] <;> ring

theorem p5 (u : DbPlus k) (i j : Fin 4) :
    sklyaninLinAtId u.toMat2 i j = cobracketOnMat2 u i j := by
  fin_cases i <;> fin_cases j <;>
    simp [sklyaninLinAtId, cobracketOnMat2, DbPlus.toMat2, DbPlus.cobracket] <;> ring

end P45

section P6

variable {k : Type*} [CommRing k]

theorem p6a (g h : GL2 k) (h1 : g.mat.c = 0) (h2 : g.mat.d = 1) (h3 : h.mat.c = 0)
    (h4 : h.mat.d = 1) :
    (g.mul h).mat.c = 0 ∧ (g.mul h).mat.d = 1 ∧ g.inv.mat.c = 0 ∧ g.inv.mat.d = 1 := by
  have hd := g.det_mul_inv
  simp only [Mat2.det, h1, h2] at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [GL2.mul, Mat2.mul, h1, h2, h3, h4]; ring
  · simp only [GL2.mul, Mat2.mul, h1, h2, h3, h4]; ring
  · simp only [GL2.inv, h1]; ring
  · simp only [GL2.inv]; linear_combination hd

theorem p6b (g h : GL2 k) (h1 : g.mat.a = 1) (h2 : g.mat.b = 0) (h3 : h.mat.a = 1)
    (h4 : h.mat.b = 0) :
    (g.mul h).mat.a = 1 ∧ (g.mul h).mat.b = 0 ∧ g.inv.mat.a = 1 ∧ g.inv.mat.b = 0 := by
  have hd := g.det_mul_inv
  simp only [Mat2.det, h1, h2] at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [GL2.mul, Mat2.mul, h1, h2, h3, h4]; ring
  · simp only [GL2.mul, Mat2.mul, h1, h2, h3, h4]; ring
  · simp only [GL2.inv]; linear_combination hd
  · simp only [GL2.inv, h2]; ring

theorem p6c (g : Mat2 k) (i j : Fin 4) :
    (g.c = 0 → g.d = 1 → (i.1 ≥ 2 ∨ j.1 ≥ 2) → sklyaninPi g i j = 0) ∧
      (g.a = 1 → g.b = 0 → (i.1 ≤ 1 ∨ j.1 ≤ 1) → sklyaninPi g i j = 0) := by
  constructor
  · intro hc hd hij
    fin_cases i <;> fin_cases j <;> simp_all [sklyaninPi]
  · intro ha hb hij
    fin_cases i <;> fin_cases j <;> simp_all [sklyaninPi]

theorem p6d : ∀ (g : GL2 k) (dInv : k), g.mat.d * dInv = 1 →
    ∃ bPlus bMinus : GL2 k,
      bPlus.mat.c = 0 ∧ bPlus.mat.d = 1 ∧
      bMinus.mat.a = 1 ∧ bMinus.mat.b = 0 ∧
      bPlus.mul bMinus = g ∧
      ∀ bPlus' bMinus' : GL2 k,
        bPlus'.mat.c = 0 → bPlus'.mat.d = 1 →
        bMinus'.mat.a = 1 → bMinus'.mat.b = 0 →
        bPlus'.mul bMinus' = g →
        bPlus' = bPlus ∧ bMinus' = bMinus := by
  rintro ⟨⟨a, b, c, d⟩, x, hx⟩ dInv hd
  simp only [Mat2.det] at hx
  change d * dInv = 1 at hd
  refine ⟨⟨⟨a - b * dInv * c, b * dInv, 0, 1⟩, x * d, ?_⟩, ⟨⟨1, 0, c, d⟩, dInv, ?_⟩,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Mat2.det]; linear_combination hx - b * c * x * hd
  · simp only [Mat2.det]; linear_combination hd
  · apply gl_ext
    · apply mat_ext
      · simp only [GL2.mul, Mat2.mul]; ring
      · simp only [GL2.mul, Mat2.mul]; linear_combination b * hd
      · simp only [GL2.mul, Mat2.mul]; ring
      · simp only [GL2.mul, Mat2.mul]; ring
    · simp only [GL2.mul]; linear_combination x * hd
  · rintro ⟨⟨a1, b1, c1, d1⟩, x1, hx1⟩ ⟨⟨a2, b2, c2, d2⟩, x2, hx2⟩ h1 h2 h3 h4 heq
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    simp only [Mat2.det] at hx2
    have e1 := congrArg (fun t => t.mat.a) heq
    have e2 := congrArg (fun t => t.mat.b) heq
    have e3 := congrArg (fun t => t.mat.c) heq
    have e4 := congrArg (fun t => t.mat.d) heq
    have e5 := congrArg (fun t => t.detInv) heq
    simp only [GL2.mul, Mat2.mul] at e1 e2 e3 e4 e5
    have hc2 : c2 = c := by linear_combination e3
    have hd2 : d2 = d := by linear_combination e4
    have hb1 : b1 = b * dInv := by linear_combination dInv * e2 - b1 * dInv * hd2 - b1 * hd
    have ha1 : a1 = a - b * dInv * c := by linear_combination e1 - b1 * hc2 - c * hb1
    have hx2' : x2 = dInv := by linear_combination dInv * hx2 - x2 * dInv * hd2 - x2 * hd
    have hx1' : x1 = x * d := by linear_combination d * e5 - x1 * d * hx2' - x1 * hd
    exact ⟨gl_ext (mat_ext ha1 hb1 rfl rfl) hx1', gl_ext (mat_ext rfl rfl hc2 hd2) hx2'⟩

end P6

end W31D

theorem OMA.solution : type_of% @OMA.S_mo_488827.main := by
  refine ⟨fun k _ => ⟨W31D.p1a, W31D.p1b, W31D.p1c, W31D.p1d, W31D.p1e, W31D.p1f⟩,
    fun k _ => ⟨W31D.p2a, W31D.p2b, W31D.p2c⟩,
    fun R _ A f g h => W31D.p3 A f g h, fun k _ g h i j => W31D.p4 g h i j,
    fun k _ u i j => W31D.p5 u i j,
    fun k _ => ⟨W31D.p6a, W31D.p6b, W31D.p6c, W31D.p6d⟩⟩
