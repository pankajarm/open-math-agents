import OMAStatements.S_mo_336945
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_336945

namespace MO336945Proof

/-! ### Field Structure & Basic Derivation Calculus on `DiffField` -/

private noncomputable def toField (L : DiffField) : Field L.F :=
  letI : Zero L.F := ⟨L.zero⟩
  letI : One L.F := ⟨L.one⟩
  letI : Add L.F := ⟨L.add⟩
  letI : Neg L.F := ⟨L.neg⟩
  letI : Mul L.F := ⟨L.mul⟩
  letI : Inv L.F := ⟨fun a => @ite _ (a = L.zero) (Classical.propDecidable _) L.zero (L.inv a)⟩
  { zero := L.zero
    one := L.one
    add := L.add
    neg := L.neg
    mul := L.mul
    inv := fun a => @ite _ (a = L.zero) (Classical.propDecidable _) L.zero (L.inv a)
    add_assoc := L.add_assoc
    zero_add := L.zero_add
    add_zero := fun a => by change L.add a L.zero = a; rw [L.add_comm, L.zero_add]
    add_comm := L.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => by
      change L.add (L.neg a) a = L.zero
      rw [L.add_comm, L.add_neg]
    mul_assoc := L.mul_assoc
    one_mul := L.one_mul
    mul_one := fun a => by change L.mul a L.one = a; rw [L.mul_comm, L.one_mul]
    zero_mul := fun a => by
      change L.mul L.zero a = L.zero
      have hadd_zero : ∀ x : L.F, L.add x L.zero = x := fun x => by rw [L.add_comm, L.zero_add]
      have hadd_mul : ∀ x y z : L.F, L.mul (L.add x y) z = L.add (L.mul x z) (L.mul y z) :=
        fun x y z => by rw [L.mul_comm, L.mul_add, L.mul_comm z x, L.mul_comm z y]
      have h1 : L.add (L.mul L.zero a) (L.mul L.zero a) = L.mul L.zero a := by
        rw [← hadd_mul, L.zero_add]
      have h2 := congrArg (fun x => L.add x (L.neg (L.mul L.zero a))) h1
      rw [L.add_assoc, L.add_neg, hadd_zero] at h2
      exact h2
    mul_zero := fun a => by
      change L.mul a L.zero = L.zero
      rw [L.mul_comm]
      have hadd_zero : ∀ x : L.F, L.add x L.zero = x := fun x => by rw [L.add_comm, L.zero_add]
      have hadd_mul : ∀ x y z : L.F, L.mul (L.add x y) z = L.add (L.mul x z) (L.mul y z) :=
        fun x y z => by rw [L.mul_comm, L.mul_add, L.mul_comm z x, L.mul_comm z y]
      have h1 : L.add (L.mul L.zero a) (L.mul L.zero a) = L.mul L.zero a := by
        rw [← hadd_mul, L.zero_add]
      have h2 := congrArg (fun x => L.add x (L.neg (L.mul L.zero a))) h1
      rw [L.add_assoc, L.add_neg, hadd_zero] at h2
      exact h2
    left_distrib := L.mul_add
    right_distrib := fun a b c => by
      change L.mul (L.add a b) c = L.add (L.mul a c) (L.mul b c)
      rw [L.mul_comm, L.mul_add, L.mul_comm c a, L.mul_comm c b]
    mul_comm := L.mul_comm
    exists_pair_ne := ⟨L.one, L.zero, L.one_ne_zero⟩
    mul_inv_cancel := fun a ha => by
      have ha' : a ≠ L.zero := ha
      change L.mul a (@ite _ (a = L.zero) (Classical.propDecidable _) L.zero (L.inv a)) = L.one
      rw [if_neg ha', L.mul_inv a ha']
    inv_zero := by
      change @ite _ (L.zero = L.zero) (Classical.propDecidable _) L.zero (L.inv L.zero) = L.zero
      simp
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

private lemma two_ne_zero_of_diffField (L : DiffField) :
    letI := toField L
    (2 : L.F) ≠ 0 := by
  letI := toField L
  rw [show (2 : L.F) = 1 + 1 by ring]
  exact L.two_ne_zero

private lemma four_ne_zero_of_diffField (L : DiffField) :
    letI := toField L
    (4 : L.F) ≠ 0 := by
  letI := toField L
  have h2 := two_ne_zero_of_diffField L
  have h4 : (4 : L.F) = 2 * 2 := by ring
  rw [h4]
  exact mul_ne_zero h2 h2

private lemma D_zero (L : DiffField) :
    letI := toField L
    L.D 0 = 0 := by
  letI := toField L
  have h : L.D (0 + 0) = L.D 0 + L.D 0 := L.D_add 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun x => x - L.D 0) h
  simpa using h2.symm

private lemma D_one (L : DiffField) :
    letI := toField L
    L.D 1 = 0 := by
  letI := toField L
  have h : L.D (1 * 1) = L.D 1 * 1 + 1 * L.D 1 := L.D_mul 1 1
  rw [one_mul, mul_one, one_mul] at h
  have h2 := congrArg (fun x => x - L.D 1) h
  simpa using h2.symm

private lemma D_neg (L : DiffField) (a : L.F) :
    letI := toField L
    L.D (-a) = -L.D a := by
  letI := toField L
  have h : L.D (a + -a) = L.D a + L.D (-a) := L.D_add a (-a)
  rw [add_neg_cancel, D_zero L] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma D_sub (L : DiffField) (a b : L.F) :
    letI := toField L
    L.D (a - b) = L.D a - L.D b := by
  letI := toField L
  have hDadd : ∀ x y : L.F, L.D (x + y) = L.D x + L.D y := L.D_add
  rw [sub_eq_add_neg, hDadd, D_neg L, ← sub_eq_add_neg]

private lemma D_inv (L : DiffField) (a : L.F) (ha : a ≠ L.zero) :
    letI := toField L
    L.D (a⁻¹) = -(L.D a) / (a * a) := by
  letI := toField L
  have ha' : a ≠ 0 := ha
  have h : L.D (a * a⁻¹) = L.D a * a⁻¹ + a * L.D (a⁻¹) := L.D_mul a (a⁻¹)
  rw [mul_inv_cancel₀ ha', D_one L] at h
  have h1 : a * L.D (a⁻¹) = -(L.D a * a⁻¹) := eq_neg_of_add_eq_zero_right h.symm
  rw [eq_div_iff (mul_ne_zero ha' ha')]
  calc L.D a⁻¹ * (a * a) = (a * L.D a⁻¹) * a := by ring
    _ = -(L.D a * a⁻¹) * a := by rw [h1]
    _ = -L.D a := by field_simp [ha']

private lemma D_div (L : DiffField) (a b : L.F) (hb : b ≠ L.zero) :
    letI := toField L
    L.D (a / b) = (L.D a * b - a * L.D b) / (b * b) := by
  letI := toField L
  have hb' : b ≠ 0 := hb
  have hDmul : ∀ x y : L.F, L.D (x * y) = L.D x * y + x * L.D y := L.D_mul
  rw [div_eq_mul_inv, hDmul, D_inv L b hb]
  field_simp [hb']
  ring

private lemma divF_eq_div (L : DiffField) (a b : L.F) (hb : b ≠ L.zero) :
    letI := toField L
    divF L a b = a / b := by
  classical
  letI := toField L
  change L.mul a (L.inv b) = L.mul a (if b = L.zero then L.zero else L.inv b)
  rw [if_neg hb]

private lemma twoF_eq (L : DiffField) :
    letI := toField L
    twoF L = 2 := by
  letI := toField L
  change (1 : L.F) + 1 = 2
  ring

private lemma fourF_eq (L : DiffField) :
    letI := toField L
    fourF L = 4 := by
  letI := toField L
  change ((1 : L.F) + 1) * ((1 : L.F) + 1) = 4
  ring

/-! ### Part 1: Normal-Form & Riccati Equivalence -/

private lemma part1 (L : DiffField) (a b r : L.F) (hr : r ≠ L.zero) :
    IsODE2Sol L a b r ↔
      IsRiccatiSol L (normalFormR L a b)
        (L.add (divF L (L.D r) r) (divF L a (twoF L))) := by
  letI := toField L
  have hr' : r ≠ 0 := hr
  have h2 : (2 : L.F) ≠ 0 := two_ne_zero_of_diffField L
  have h4 : (4 : L.F) ≠ 0 := four_ne_zero_of_diffField L
  have h2F : twoF L ≠ L.zero := L.two_ne_zero
  have h4F : fourF L ≠ L.zero := by rw [fourF_eq]; exact h4
  unfold IsODE2Sol IsRiccatiSol normalFormR subF
  rw [divF_eq_div L (L.D r) r hr, divF_eq_div L a (twoF L) h2F,
    divF_eq_div L (L.mul a a) (fourF L) h4F, divF_eq_div L (L.D a) (twoF L) h2F,
    twoF_eq L, fourF_eq L]
  change L.D (L.D r) + a * L.D r + b * r = 0 ↔
    L.D (L.D r / r + a / 2) + (L.D r / r + a / 2) * (L.D r / r + a / 2) =
      a * a / 4 + L.D a / 2 + -b
  have hDadd : ∀ x y : L.F, L.D (x + y) = L.D x + L.D y := L.D_add
  have hD2c : L.D (2 : L.F) = 0 := by
    rw [show (2 : L.F) = 1 + 1 by ring, hDadd, D_one L, add_zero]
  rw [hDadd, D_div L (L.D r) r hr, D_div L a 2 h2, hD2c]
  constructor
  · intro hode
    field_simp [hr', h2, h4]
    linear_combination 16 * r * hode
  · intro hric
    have hmul : (L.D (L.D r) * r - L.D r * L.D r) / (r * r) + (L.D a * 2 - a * 0) / (2 * 2) +
        (L.D r / r + a / 2) * (L.D r / r + a / 2) = a * a / 4 + L.D a / 2 + -b := hric
    have hclear : (L.D (L.D r) + a * L.D r + b * r) * (16 * r) = 0 := by
      field_simp [hr', h2, h4] at hmul
      linear_combination hmul
    have h16 : (16 : L.F) ≠ 0 := by
      rw [show (16 : L.F) = 4 * 4 by ring]; exact mul_ne_zero h4 h4
    exact (mul_eq_zero.mp hclear).resolve_right (mul_ne_zero h16 hr')

/-! ### Part 2: `Sym^2` Closure, Wronskian Constancy, and Case 2 Reconstruction -/

private lemma part2 (L : DiffField) (R : L.F) :
    (∀ z1 z2 : L.F,
      IsODE2Sol L L.zero (L.neg R) z1 →
      IsODE2Sol L L.zero (L.neg R) z2 →
      IsSym2Sol L R (L.mul z1 z2)) ∧
    (∀ P : L.F, IsSym2Sol L R P →
      L.D (wronskianSq L R P) = L.zero ∧
      ∀ W : L.F, P ≠ L.zero → L.mul W W = wronskianSq L R P → L.D W = L.zero →
        IsRiccatiSol L R (divF L (L.add (L.D P) W) (L.mul (twoF L) P)) ∧
        IsRiccatiSol L R (divF L (subF L (L.D P) W) (L.mul (twoF L) P))) := by
  letI := toField L
  have h2 : (2 : L.F) ≠ 0 := two_ne_zero_of_diffField L
  have hDadd : ∀ x y : L.F, L.D (x + y) = L.D x + L.D y := L.D_add
  have hDmul : ∀ x y : L.F, L.D (x * y) = L.D x * y + x * L.D y := L.D_mul
  have hD2c : L.D (2 : L.F) = 0 := by
    rw [show (2 : L.F) = 1 + 1 by ring, hDadd, D_one L, add_zero]
  have hD4c : L.D (4 : L.F) = 0 := by
    rw [show (4 : L.F) = 2 * 2 by ring, hDmul, hD2c]; ring
  constructor
  · intro z1 z2 hz1 hz2
    unfold IsODE2Sol at hz1 hz2
    have h1 : L.D (L.D z1) = R * z1 := by
      change L.D (L.D z1) + 0 * L.D z1 + (-R) * z1 = 0 at hz1
      linear_combination hz1
    have h2' : L.D (L.D z2) = R * z2 := by
      change L.D (L.D z2) + 0 * L.D z2 + (-R) * z2 = 0 at hz2
      linear_combination hz2
    unfold IsSym2Sol subF
    rw [twoF_eq L, fourF_eq L]
    change L.D (L.D (L.D (z1 * z2))) + -(4 * (R * L.D (z1 * z2))) + -(2 * (L.D R * (z1 * z2))) = 0
    have hD1 : L.D (z1 * z2) = L.D z1 * z2 + z1 * L.D z2 := hDmul z1 z2
    have hD2 : L.D (L.D (z1 * z2)) =
        (R * z1) * z2 + L.D z1 * L.D z2 + (L.D z1 * L.D z2 + z1 * (R * z2)) := by
      rw [hD1, hDadd, hDmul, hDmul, h1, h2']
    have hD3 : L.D (L.D (L.D (z1 * z2))) =
        (L.D R * z1 + R * L.D z1) * z2 + (R * z1) * L.D z2 +
        ((R * z1) * L.D z2 + L.D z1 * (R * z2)) +
        (((R * z1) * L.D z2 + L.D z1 * (R * z2)) +
          (L.D z1 * (R * z2) + z1 * (L.D R * z2 + R * L.D z2))) := by
      rw [hD2, hDadd, hDadd, hDadd, hDmul, hDmul, hDmul, hDmul, hDmul, h1, h2']
    rw [hD3, hD1]
    ring
  · intro P hP
    unfold IsSym2Sol subF at hP
    rw [twoF_eq L, fourF_eq L] at hP
    have hP' : L.D (L.D (L.D P)) = 4 * R * L.D P + 2 * L.D R * P := by
      change L.D (L.D (L.D P)) + -(4 * (R * L.D P)) + -(2 * (L.D R * P)) = 0 at hP
      linear_combination hP
    refine ⟨?_, ?_⟩
    · unfold wronskianSq subF
      rw [twoF_eq L, fourF_eq L]
      change L.D (L.D P * L.D P + -(2 * (P * L.D (L.D P))) + 4 * (R * (P * P))) = 0
      rw [hDadd, hDadd, D_neg L, hDmul, hDmul, hDmul, hDmul, hDmul, hDmul, hD2c, hD4c, hP']
      ring
    · intro W hPne hWsq hDW
      have hDW' : L.D W = 0 := hDW
      have hPne' : P ≠ 0 := hPne
      have h2P' : (2 : L.F) * P ≠ 0 := mul_ne_zero h2 hPne'
      have h2P : L.mul (twoF L) P ≠ L.zero := by
        change twoF L * P ≠ 0
        rw [twoF_eq L]
        exact h2P'
      have hWsq' : W * W = L.D P * L.D P - 2 * P * L.D (L.D P) + 4 * R * P * P := by
        unfold wronskianSq subF at hWsq
        rw [twoF_eq L, fourF_eq L] at hWsq
        change W * W = L.D P * L.D P + -(2 * (P * L.D (L.D P))) + 4 * (R * (P * P)) at hWsq
        linear_combination hWsq
      constructor
      · unfold IsRiccatiSol
        rw [divF_eq_div L (L.add (L.D P) W) (L.mul (twoF L) P) h2P, twoF_eq L]
        change L.D ((L.D P + W) / (2 * P)) + ((L.D P + W) / (2 * P)) * ((L.D P + W) / (2 * P)) = R
        rw [D_div L (L.D P + W) (2 * P) h2P', hDadd, hDW', hDmul, hD2c]
        field_simp [h2, hPne']
        linear_combination hWsq'
      · unfold IsRiccatiSol subF
        rw [divF_eq_div L (L.add (L.D P) (L.neg W)) (L.mul (twoF L) P) h2P, twoF_eq L]
        change L.D ((L.D P + -W) / (2 * P)) +
          ((L.D P + -W) / (2 * P)) * ((L.D P + -W) / (2 * P)) = R
        rw [D_div L (L.D P + -W) (2 * P) h2P', hDadd, D_neg L, hDW', hDmul, hD2c]
        field_simp [h2, hPne']
        linear_combination hWsq'

/-! ### Part 3: Quadratic Algebraic Extension `L = K[y]/(y^2 - g)` -/

private noncomputable def quadDiffField (K : DiffField) (g : K.F)
    (hg : g ≠ K.zero) (hnsq : ∀ s : K.F, K.mul s s ≠ g) : DiffField := by
  letI := toField K
  have h2 : (2 : K.F) ≠ 0 := two_ne_zero_of_diffField K
  have hg' : g ≠ 0 := hg
  have h2g : K.mul (twoF K) g ≠ K.zero := by
    change twoF K * g ≠ 0; rw [twoF_eq K]; exact mul_ne_zero h2 hg'
  have hnorm_ne : ∀ u : K.F × K.F, u ≠ (0, 0) → u.1 * u.1 - g * (u.2 * u.2) ≠ 0 := by
    rintro ⟨p, q⟩ hne h0
    by_cases hq : q = 0
    · subst hq
      have hp : p ≠ 0 := fun hp => hne (Prod.ext hp rfl)
      simp only [mul_zero, sub_zero, mul_eq_zero, or_self] at h0
      exact hp h0
    · apply hnsq (p / q)
      change (p / q) * (p / q) = g
      field_simp [hq]
      linear_combination h0
  exact {
    F := K.F × K.F
    zero := (K.zero, K.zero)
    one := (K.one, K.zero)
    add := qAdd K
    neg := qNeg K
    mul := qMul K g
    inv := fun u =>
      let d := u.1 * u.1 - g * (u.2 * u.2)
      (u.1 / d, -u.2 / d)
    D := qDeriv K g
    add_assoc := fun a b c => Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
    add_comm := fun a b => Prod.ext (K.add_comm _ _) (K.add_comm _ _)
    zero_add := fun a => Prod.ext (K.zero_add _) (K.zero_add _)
    add_neg := fun a => Prod.ext (K.add_neg _) (K.add_neg _)
    mul_assoc := fun a b c => Prod.ext
      (by change (a.1 * b.1 + g * (a.2 * b.2)) * c.1 + g * ((a.1 * b.2 + a.2 * b.1) * c.2) =
        a.1 * (b.1 * c.1 + g * (b.2 * c.2)) + g * (a.2 * (b.1 * c.2 + b.2 * c.1)); ring)
      (by change (a.1 * b.1 + g * (a.2 * b.2)) * c.2 + (a.1 * b.2 + a.2 * b.1) * c.1 =
        a.1 * (b.1 * c.2 + b.2 * c.1) + a.2 * (b.1 * c.1 + g * (b.2 * c.2)); ring)
    mul_comm := fun a b => Prod.ext
      (by change a.1 * b.1 + g * (a.2 * b.2) = b.1 * a.1 + g * (b.2 * a.2); ring)
      (by change a.1 * b.2 + a.2 * b.1 = b.1 * a.2 + b.2 * a.1; ring)
    one_mul := fun a => Prod.ext
      (by change 1 * a.1 + g * (0 * a.2) = a.1; ring)
      (by change 1 * a.2 + 0 * a.1 = a.2; ring)
    mul_add := fun a b c => Prod.ext
      (by change a.1 * (b.1 + c.1) + g * (a.2 * (b.2 + c.2)) =
        (a.1 * b.1 + g * (a.2 * b.2)) + (a.1 * c.1 + g * (a.2 * c.2)); ring)
      (by change a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) =
        (a.1 * b.2 + a.2 * b.1) + (a.1 * c.2 + a.2 * c.1); ring)
    mul_inv := fun u hu => by
      have hd := hnorm_ne u hu
      apply Prod.ext
      · change u.1 * (u.1 / (u.1 * u.1 - g * (u.2 * u.2))) +
          g * (u.2 * (-u.2 / (u.1 * u.1 - g * (u.2 * u.2)))) = 1
        have hd' : u.1 ^ 2 - g * u.2 ^ 2 ≠ 0 := by convert hd using 1; ring
        field_simp [hd, hd']
        ring
      · change u.1 * (-u.2 / (u.1 * u.1 - g * (u.2 * u.2))) +
          u.2 * (u.1 / (u.1 * u.1 - g * (u.2 * u.2))) = 0
        field_simp [hd]
        ring
    one_ne_zero := fun h => K.one_ne_zero (congrArg Prod.fst h)
    two_ne_zero := fun h => K.two_ne_zero (congrArg Prod.fst h)
    D_add := fun a b => by
      have hDadd : ∀ x y : K.F, K.D (x + y) = K.D x + K.D y := K.D_add
      apply Prod.ext
      · exact K.D_add a.1 b.1
      · change K.D (a.2 + b.2) + divF K (K.D g) (K.mul (twoF K) g) * (a.2 + b.2) =
          (K.D a.2 + divF K (K.D g) (K.mul (twoF K) g) * a.2) +
          (K.D b.2 + divF K (K.D g) (K.mul (twoF K) g) * b.2)
        rw [hDadd]; ring
    D_mul := fun a b => by
      have hDadd : ∀ x y : K.F, K.D (x + y) = K.D x + K.D y := K.D_add
      have hDmul : ∀ x y : K.F, K.D (x * y) = K.D x * y + x * K.D y := K.D_mul
      have hdiv : divF K (K.D g) (K.mul (twoF K) g) = K.D g / (2 * g) := by
        rw [divF_eq_div K (K.D g) (K.mul (twoF K) g) h2g]
        change K.D g / (twoF K * g) = K.D g / (2 * g)
        rw [twoF_eq K]
      apply Prod.ext
      · change K.D (a.1 * b.1 + g * (a.2 * b.2)) =
          (K.D a.1 * b.1 + g * ((K.D a.2 + divF K (K.D g) (K.mul (twoF K) g) * a.2) * b.2)) +
          (a.1 * K.D b.1 + g * (a.2 * (K.D b.2 + divF K (K.D g) (K.mul (twoF K) g) * b.2)))
        rw [hDadd, hDmul, hDmul, hDmul, hdiv]
        field_simp [h2, hg']
        ring
      · change K.D (a.1 * b.2 + a.2 * b.1) +
            divF K (K.D g) (K.mul (twoF K) g) * (a.1 * b.2 + a.2 * b.1) =
          (K.D a.1 * b.2 + (K.D a.2 + divF K (K.D g) (K.mul (twoF K) g) * a.2) * b.1) +
          (a.1 * (K.D b.2 + divF K (K.D g) (K.mul (twoF K) g) * b.2) + a.2 * K.D b.1)
        rw [hDadd, hDmul, hDmul]
        ring
  }

private lemma part3 (K : DiffField) (g : K.F) (hg : g ≠ K.zero)
    (hnsq : ∀ s : K.F, K.mul s s ≠ g) :
    ∃ L : DiffField,
      L.F = (K.F × K.F) ∧
      (∃ hF : L.F = (K.F × K.F),
        let cast := fun u : K.F × K.F => hF ▸ u
        cast (K.zero, K.zero) = L.zero ∧
        cast (K.one, K.zero) = L.one ∧
        (∀ u v, cast (qAdd K u v) = L.add (cast u) (cast v)) ∧
        (∀ u, cast (qNeg K u) = L.neg (cast u)) ∧
        (∀ u v, cast (qMul K g u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K g u) = L.D (cast u)) ∧
        (∀ a b r, IsODE2Sol L (cast a) (cast b) (cast r) ↔ IsCoupledODESol K g a b r)) ∧
      (∀ D' : K.F × K.F → K.F × K.F,
        (∀ u v, D' (qAdd K u v) = qAdd K (D' u) (D' v)) →
        (∀ u v, D' (qMul K g u v) = qAdd K (qMul K g (D' u) v) (qMul K g u (D' v))) →
        (∀ c, D' (c, K.zero) = (K.D c, K.zero)) →
        ∀ u, D' u = qDeriv K g u) := by
  let L := quadDiffField K g hg hnsq
  refine ⟨L, rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun a b r => ?_⟩, ?_⟩
  · unfold IsODE2Sol IsCoupledODESol
    exact Prod.ext_iff
  · intro D' hadd hmul hbase u
    letI := toField K
    have h2 : (2 : K.F) ≠ 0 := two_ne_zero_of_diffField K
    have hg' : g ≠ 0 := hg
    have h2g : K.mul (twoF K) g ≠ K.zero := by
      change twoF K * g ≠ 0; rw [twoF_eq K]; exact mul_ne_zero h2 hg'
    -- First find D' (0, 1)
    let y : K.F × K.F := (0, 1)
    have hy2 : qMul K g y y = (g, 0) :=
      Prod.ext (by change (0 : K.F) * 0 + g * (1 * 1) = g; ring)
        (by change (0 : K.F) * 1 + 1 * 0 = 0; ring)
    have hDy2 := hmul y y
    erw [hy2, hbase g] at hDy2
    have hDy1 : (D' y).1 = 0 := by
      have h := congrArg Prod.snd hDy2
      change (0 : K.F) = (D' y).1 * 1 + (D' y).2 * 0 + (0 * (D' y).2 + 1 * (D' y).1) at h
      have h2x : 2 * (D' y).1 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2x).resolve_left h2
    have hdiv : divF K (K.D g) (K.mul (twoF K) g) = K.D g / (2 * g) := by
      rw [divF_eq_div K (K.D g) (K.mul (twoF K) g) h2g]
      change K.D g / (twoF K * g) = K.D g / (2 * g)
      rw [twoF_eq K]
    have hDy2' : (D' y).2 = divF K (K.D g) (K.mul (twoF K) g) := by
      have h := congrArg Prod.fst hDy2
      change K.D g = ((D' y).1 * 0 + g * ((D' y).2 * 1)) + (0 * (D' y).1 + g * (1 * (D' y).2)) at h
      rw [hdiv]
      field_simp [h2, hg']
      linear_combination -h
    have hdecomp : u = qAdd K (u.1, 0) (qMul K g (u.2, 0) y) :=
      Prod.ext (by change u.1 = u.1 + (u.2 * 0 + g * (0 * 1)); ring)
        (by change u.2 = 0 + (u.2 * 1 + 0 * 0); ring)
    conv_lhs => rw [hdecomp]
    erw [hadd, hmul, hbase u.1, hbase u.2]
    apply Prod.ext
    · change K.D u.1 + ((K.D u.2 * 0 + g * (0 * 1)) + (u.2 * (D' y).1 + g * (0 * (D' y).2))) =
        K.D u.1
      rw [hDy1]; ring
    · change 0 + ((K.D u.2 * 1 + 0 * 0) + (u.2 * (D' y).2 + 0 * (D' y).1)) =
        K.D u.2 + divF K (K.D g) (K.mul (twoF K) g) * u.2
      rw [hDy1, hDy2']; ring

/-! ### Part 4: Concrete Witness `K = RatFunc ℚ` and `L = K[y]/(y^2 - x)` -/

private noncomputable def ratFuncDeriv (f : RatFunc ℚ) : RatFunc ℚ :=
  (RatFunc.num f).derivative / (RatFunc.denom f) -
    (RatFunc.num f) * (RatFunc.denom f).derivative / ((RatFunc.denom f) * (RatFunc.denom f))

private lemma ratFuncDeriv_eq_of_div (p q : Polynomial ℚ) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
    (algebraMap (Polynomial ℚ) (RatFunc ℚ) p.derivative *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q -
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q.derivative) /
    (algebraMap (Polynomial ℚ) (RatFunc ℚ) q *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q) := by
  let f : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) q
  have hq0 : (algebraMap (Polynomial ℚ) (RatFunc ℚ) q : RatFunc ℚ) ≠ 0 := by
    intro h
    exact hq (RatFunc.algebraMap_injective ℚ (by simpa using h))
  have hd0 : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) : RatFunc ℚ) ≠ 0 := by
    intro h
    exact RatFunc.denom_ne_zero f
      (RatFunc.algebraMap_injective ℚ (by simpa using h))
  have heq : p * RatFunc.denom f = RatFunc.num f * q := by
    apply RatFunc.algebraMap_injective ℚ
    have hnd := RatFunc.num_div_denom f
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num f) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q at hnd
    rw [div_eq_div_iff hd0 hq0] at hnd
    simpa [map_mul] using hnd.symm
  have hderiv := congrArg Polynomial.derivative heq
  simp only [Polynomial.derivative_mul] at hderiv
  have heq' : (algebraMap (Polynomial ℚ) (RatFunc ℚ) p : RatFunc ℚ) *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num f) *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
    simpa [map_mul] using congrArg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) heq
  have hderiv' :
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) p.derivative : RatFunc ℚ) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) +
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f).derivative =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num f).derivative *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) q +
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num f) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) q.derivative := by
    simpa [map_add, map_mul] using congrArg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hderiv
  unfold ratFuncDeriv
  change algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num f).derivative /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) -
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num f) *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f).derivative /
    (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f)) = _
  field_simp [hq0, hd0]
  linear_combination
    algebraMap (Polynomial ℚ) (RatFunc ℚ) q * algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f) *
      (-hderiv') +
    (algebraMap (Polynomial ℚ) (RatFunc ℚ) q *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f).derivative +
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q.derivative *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom f)) * heq'

private noncomputable def ratFuncDiffField : DiffField where
  F := RatFunc ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  D := ratFuncDeriv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_add := mul_add
  mul_inv := fun _ ha => mul_inv_cancel₀ ha
  one_ne_zero := one_ne_zero
  two_ne_zero := by
    have : (1 : RatFunc ℚ) + 1 = 2 := by ring
    rw [this]; exact two_ne_zero
  D_add := fun a b => by
    have ha := RatFunc.num_div_denom a
    have hb := RatFunc.num_div_denom b
    have hda : RatFunc.denom a ≠ 0 := RatFunc.denom_ne_zero a
    have hdb : RatFunc.denom b ≠ 0 := RatFunc.denom_ne_zero b
    have hda' : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) : RatFunc ℚ) ≠ 0 := by
      intro h; exact hda (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hdb' : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) : RatFunc ℚ) ≠ 0 := by
      intro h; exact hdb (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hsum : a + b =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a * RatFunc.denom b + RatFunc.num b * RatFunc.denom a) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a * RatFunc.denom b) := by
      conv_lhs => rw [← ha, ← hb]
      simp only [map_add, map_mul]
      field_simp [hda', hdb']
    have hDa : ratFuncDeriv a =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a).derivative *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) -
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a).derivative) /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a)) := by
      conv_lhs => rw [← ha]
      exact ratFuncDeriv_eq_of_div _ _ hda
    have hDb : ratFuncDeriv b =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b).derivative *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) -
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b).derivative) /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b)) := by
      conv_lhs => rw [← hb]
      exact ratFuncDeriv_eq_of_div _ _ hdb
    rw [hsum, ratFuncDeriv_eq_of_div _ _ (mul_ne_zero hda hdb), hDa, hDb]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hda', hdb']
    ring
  D_mul := fun a b => by
    have ha := RatFunc.num_div_denom a
    have hb := RatFunc.num_div_denom b
    have hda : RatFunc.denom a ≠ 0 := RatFunc.denom_ne_zero a
    have hdb : RatFunc.denom b ≠ 0 := RatFunc.denom_ne_zero b
    have hda' : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) : RatFunc ℚ) ≠ 0 := by
      intro h; exact hda (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hdb' : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) : RatFunc ℚ) ≠ 0 := by
      intro h; exact hdb (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hprod : a * b =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a * RatFunc.num b) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a * RatFunc.denom b) := by
      conv_lhs => rw [← ha, ← hb]
      simp only [map_mul]
      field_simp [hda', hdb']
    have hDa : ratFuncDeriv a =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a).derivative *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) -
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a).derivative) /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a)) := by
      conv_lhs => rw [← ha]
      exact ratFuncDeriv_eq_of_div _ _ hda
    have hDb : ratFuncDeriv b =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b).derivative *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) -
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b).derivative) /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b)) := by
      conv_lhs => rw [← hb]
      exact ratFuncDeriv_eq_of_div _ _ hdb
    calc ratFuncDeriv (a * b)
        = (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a * RatFunc.num b).derivative *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a * RatFunc.denom b) -
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a * RatFunc.num b) *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a * RatFunc.denom b).derivative) /
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a * RatFunc.denom b) *
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a * RatFunc.denom b)) := by
          rw [hprod, ratFuncDeriv_eq_of_div _ _ (mul_ne_zero hda hdb)]
      _ = ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a).derivative *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) -
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a) *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a).derivative) /
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a) *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a))) *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b) /
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b)) +
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num a) /
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom a)) *
          ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b).derivative *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) -
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num b) *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b).derivative) /
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b) *
              algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom b))) := by
          simp only [Polynomial.derivative_mul, map_add, map_mul]
          field_simp [hda', hdb']
          ring
      _ = ratFuncDeriv a * b + a * ratFuncDeriv b := by
          rw [hDa, hDb, ha, hb]

private lemma part4 :
    ∃ (K : DiffField) (x : K.F),
      x ≠ K.zero ∧ K.D x = K.one ∧ (∀ s : K.F, K.mul s s ≠ x) ∧
      ∃ (L : DiffField) (hF : L.F = (K.F × K.F)),
        let cast := fun u : K.F × K.F => hF ▸ u
        (∀ u v, cast (qMul K x u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K x u) = L.D (cast u)) ∧
        let invX := K.inv x
        let x2 := K.mul x x
        let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul (twoF K) x2)))
        let w1 : K.F × K.F := (K.zero, invX)
        let sixteen := K.mul (fourF K) (fourF K)
        let three := K.add (twoF K) K.one
        let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
        let P2 : K.F × K.F := (K.zero, K.one)
        let wp : K.F × K.F := (divF K K.one (K.mul (fourF K) x), invX)
        let wm : K.F × K.F := (divF K K.one (K.mul (fourF K) x), K.neg invX)
        R1.2 ≠ K.zero ∧
        w1.2 ≠ K.zero ∧
        IsRiccatiSol L (cast R1) (cast w1) ∧
        P2.2 ≠ K.zero ∧
        IsSym2Sol L (cast R2) (cast P2) ∧
        wronskianSq L (cast R2) (cast P2) = cast (fourF K, K.zero) ∧
        cast (fourF K, K.zero) ≠ L.zero ∧
        wp ≠ wm ∧
        IsRiccatiSol L (cast R2) (cast wp) ∧
        IsRiccatiSol L (cast R2) (cast wm) := by
  let x : RatFunc ℚ := RatFunc.X
  have hx_eq : x = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    simp [x, RatFunc.algebraMap_X]
  have hx_ne : x ≠ ratFuncDiffField.zero := by
    intro h
    have hX : (Polynomial.X : Polynomial ℚ) = 0 :=
      RatFunc.algebraMap_injective ℚ (by simpa [x, RatFunc.algebraMap_X, ratFuncDiffField] using h)
    exact Polynomial.X_ne_zero hX
  have hDx : ratFuncDiffField.D x = ratFuncDiffField.one := by
    change ratFuncDeriv x = 1
    rw [hx_eq, ratFuncDeriv_eq_of_div Polynomial.X 1 one_ne_zero]
    simp [Polynomial.derivative_X, Polynomial.derivative_one]
  have hnsq : ∀ s : ratFuncDiffField.F, ratFuncDiffField.mul s s ≠ x := by
    intro (s : RatFunc ℚ) hs
    have hnd := RatFunc.num_div_denom s
    have hd : RatFunc.denom s ≠ 0 := RatFunc.denom_ne_zero s
    have hd' : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom s) : RatFunc ℚ) ≠ 0 := by
      intro h; exact hd (RatFunc.algebraMap_injective ℚ (by simpa using h))
    have hpoly : RatFunc.num s * RatFunc.num s = Polynomial.X * (RatFunc.denom s * RatFunc.denom s) := by
      apply RatFunc.algebraMap_injective ℚ
      change s * s = x at hs
      rw [← hnd] at hs
      have hs' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num s) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.num s) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X *
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom s) *
           algebraMap (Polynomial ℚ) (RatFunc ℚ) (RatFunc.denom s)) := by
        rw [RatFunc.algebraMap_X]
        field_simp [hd'] at hs
        linear_combination hs
      simpa [map_mul] using hs'
    have hnum_ne : RatFunc.num s ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpoly
      exact mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hd hd) hpoly.symm
    have hdeg := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_mul hnum_ne hnum_ne,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hd hd),
      Polynomial.natDegree_mul hd hd, Polynomial.natDegree_X] at hdeg
    omega
  let L := quadDiffField ratFuncDiffField x hx_ne hnsq
  refine ⟨ratFuncDiffField, x, hx_ne, hDx, hnsq, L, rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  -- Basic calculus on ratFuncDeriv
  have hx0 : x ≠ 0 := hx_ne
  have hDadd : ∀ a b : RatFunc ℚ, ratFuncDeriv (a + b) = ratFuncDeriv a + ratFuncDeriv b :=
    ratFuncDiffField.D_add
  have hDmul : ∀ a b : RatFunc ℚ,
      ratFuncDeriv (a * b) = ratFuncDeriv a * b + a * ratFuncDeriv b :=
    ratFuncDiffField.D_mul
  have hD0 : ratFuncDeriv 0 = 0 := by
    have h := hDadd 0 0; rw [add_zero] at h; linear_combination -h
  have hD1 : ratFuncDeriv 1 = 0 := by
    have h := hDmul 1 1; rw [one_mul, mul_one, one_mul] at h; linear_combination -h
  have hDneg : ∀ a : RatFunc ℚ, ratFuncDeriv (-a) = -ratFuncDeriv a := fun a => by
    have h := hDadd a (-a); rw [add_neg_cancel, hD0] at h; linear_combination -h
  have hDinv : ∀ a : RatFunc ℚ, a ≠ 0 → ratFuncDeriv (a⁻¹) = -ratFuncDeriv a / (a * a) := by
    intro a ha
    have h := hDmul a (a⁻¹)
    rw [mul_inv_cancel₀ ha, hD1] at h
    rw [eq_div_iff (mul_ne_zero ha ha)]
    have h1 : a * ratFuncDeriv a⁻¹ = -(ratFuncDeriv a * a⁻¹) := by linear_combination -h
    calc ratFuncDeriv a⁻¹ * (a * a) = (a * ratFuncDeriv a⁻¹) * a := by ring
      _ = -(ratFuncDeriv a * a⁻¹) * a := by rw [h1]
      _ = -ratFuncDeriv a := by field_simp [ha]
  have hDnat : ∀ n : ℕ, ratFuncDeriv (n : RatFunc ℚ) = 0 := by
    intro n
    induction n with
    | zero => simpa using hD0
    | succ n ih => rw [Nat.cast_succ, hDadd, ih, hD1, add_zero]
  have hDx' : ratFuncDeriv x = 1 := hDx
  have hD_invX : ratFuncDeriv (x⁻¹) = -1 / (x * x) := by
    rw [hDinv x hx0, hDx']
  have hD_inv2x : ratFuncDeriv ((2 * x)⁻¹) = -1 / (2 * x * x) := by
    rw [hDinv (2 * x) (mul_ne_zero two_ne_zero hx0), hDmul, show ratFuncDeriv 2 = 0 from hDnat 2, hDx']
    field_simp [hx0]; ring
  have hD_inv4x : ratFuncDeriv ((4 * x)⁻¹) = -1 / (4 * x * x) := by
    rw [hDinv (4 * x) (mul_ne_zero (by norm_num) hx0), hDmul,
      show ratFuncDeriv 4 = 0 from hDnat 4, hDx']
    field_simp [hx0]; ring
  have hDP2 : qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ)) =
      ((0 : RatFunc ℚ), (2 * x)⁻¹) := by
    apply Prod.ext
    · exact hD0
    · change ratFuncDeriv 1 + (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * 1 = (2 * x)⁻¹
      rw [hD1, hDx']; field_simp [hx0]; ring
  have hDDP2 : qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), ((2 * x)⁻¹ : RatFunc ℚ)) =
      ((0 : RatFunc ℚ), -(4 * (x * x))⁻¹) := by
    apply Prod.ext
    · exact hD0
    · change ratFuncDeriv ((2 * x)⁻¹) +
        (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * (2 * x)⁻¹ = -(4 * (x * x))⁻¹
      rw [hD_inv2x, hDx']; field_simp [hx0]; ring
  have hDDDP2 : qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), -(4 * (x * x))⁻¹) =
      ((0 : RatFunc ℚ), 3 * (8 * (x * x * x))⁻¹) := by
    apply Prod.ext
    · exact hD0
    · change ratFuncDeriv (-(4 * (x * x))⁻¹) +
        (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * (-(4 * (x * x))⁻¹) =
        3 * (8 * (x * x * x))⁻¹
      rw [hDneg, hDinv (4 * (x * x)) (mul_ne_zero (by norm_num) (mul_ne_zero hx0 hx0)),
        hDmul, show ratFuncDeriv 4 = 0 from hDnat 4, hDmul, hDx']
      field_simp [hx0]; ring
  have hfourL : fourF L = ((4 : RatFunc ℚ), (0 : RatFunc ℚ)) := by
    apply Prod.ext
    · change (1 + 1) * (1 + 1) + x * ((0 + 0) * (0 + 0)) = (4 : RatFunc ℚ); ring
    · change (1 + 1) * (0 + 0) + (0 + 0) * (1 + 1) = (0 : RatFunc ℚ); ring
  have htwoL : twoF L = ((2 : RatFunc ℚ), (0 : RatFunc ℚ)) := by
    apply Prod.ext
    · change (1 : RatFunc ℚ) + 1 = 2; ring
    · change (0 : RatFunc ℚ) + 0 = 0; ring
  have hR2_1 : (subF ratFuncDiffField (ratFuncDiffField.inv x)
      (divF ratFuncDiffField (ratFuncDiffField.add (twoF ratFuncDiffField) ratFuncDiffField.one)
        (ratFuncDiffField.mul (ratFuncDiffField.mul (fourF ratFuncDiffField) (fourF ratFuncDiffField))
          (ratFuncDiffField.mul x x))) : RatFunc ℚ) =
      x⁻¹ + -(3 * ((16 * (x * x))⁻¹)) := by
    change x⁻¹ + -(((1 + 1) + 1) * ((((1 + 1) * (1 + 1)) * ((1 + 1) * (1 + 1)) * (x * x))⁻¹)) = _
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- R1.2 ≠ 0
    change -(1 * ((((1 : RatFunc ℚ) + 1) * (x * x))⁻¹)) ≠ (0 : RatFunc ℚ)
    simp [hx0]
  · -- w1.2 ≠ 0
    exact inv_ne_zero hx0
  · -- IsRiccatiSol L R1 w1
    apply Prod.ext
    · change ratFuncDeriv 0 + (0 * 0 + x * (x⁻¹ * x⁻¹)) = x⁻¹
      rw [hD0]; field_simp [hx0]; ring
    · change (ratFuncDeriv (x⁻¹) + (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * x⁻¹) +
        (0 * x⁻¹ + x⁻¹ * 0) = -(1 * (((1 : RatFunc ℚ) + 1) * (x * x))⁻¹)
      rw [hD_invX, hDx']
      field_simp [hx0]; ring
  · -- P2.2 ≠ 0
    exact (one_ne_zero : (1 : RatFunc ℚ) ≠ 0)
  · -- IsSym2Sol L R2 P2
    have hDR2 : qDeriv ratFuncDiffField x (x⁻¹ + -(3 * ((16 * (x * x))⁻¹)), (0 : RatFunc ℚ)) =
        (-1 / (x * x) + 6 / (16 * x * x * x), (0 : RatFunc ℚ)) := by
      apply Prod.ext
      · change ratFuncDeriv (x⁻¹ + -(3 * ((16 * (x * x))⁻¹))) = _
        rw [hDadd, hD_invX, hDneg, hDmul, show ratFuncDeriv 3 = 0 from hDnat 3,
          hDinv (16 * (x * x)) (mul_ne_zero (by norm_num) (mul_ne_zero hx0 hx0)),
          hDmul, show ratFuncDeriv 16 = 0 from hDnat 16, hDmul, hDx']
        field_simp [hx0]; ring
      · change ratFuncDeriv 0 + (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * 0 = 0
        rw [hD0]; ring
    unfold IsSym2Sol subF
    change qAdd ratFuncDiffField (qAdd ratFuncDiffField
      (qDeriv ratFuncDiffField x (qDeriv ratFuncDiffField x (qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ)))))
      (qNeg ratFuncDiffField (qMul ratFuncDiffField x (fourF L)
        (qMul ratFuncDiffField x (subF ratFuncDiffField (ratFuncDiffField.inv x)
          (divF ratFuncDiffField (ratFuncDiffField.add (twoF ratFuncDiffField) ratFuncDiffField.one)
            (ratFuncDiffField.mul (ratFuncDiffField.mul (fourF ratFuncDiffField) (fourF ratFuncDiffField))
              (ratFuncDiffField.mul x x))), (0 : RatFunc ℚ))
          (qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ)))))))
      (qNeg ratFuncDiffField (qMul ratFuncDiffField x (twoF L)
        (qMul ratFuncDiffField x (qDeriv ratFuncDiffField x
          (subF ratFuncDiffField (ratFuncDiffField.inv x)
            (divF ratFuncDiffField (ratFuncDiffField.add (twoF ratFuncDiffField) ratFuncDiffField.one)
              (ratFuncDiffField.mul (ratFuncDiffField.mul (fourF ratFuncDiffField) (fourF ratFuncDiffField))
                (ratFuncDiffField.mul x x))), (0 : RatFunc ℚ))) ((0 : RatFunc ℚ), (1 : RatFunc ℚ))))) =
      ((0 : RatFunc ℚ), (0 : RatFunc ℚ))
    erw [hDP2, hDDP2, hDDDP2, hfourL, htwoL, hR2_1, hDR2]
    apply Prod.ext
    · change 0 + -(4 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * 0 + x * (0 * (2 * x)⁻¹)) +
        x * (0 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * (2 * x)⁻¹ + 0 * 0))) +
        -(2 * ((-1 / (x * x) + 6 / (16 * x * x * x)) * 0 + x * (0 * 1)) +
        x * (0 * ((-1 / (x * x) + 6 / (16 * x * x * x)) * 1 + 0 * 0))) = 0
      ring
    · change 3 * (8 * (x * x * x))⁻¹ +
        -(4 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * (2 * x)⁻¹ + 0 * 0) +
          0 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * 0 + x * (0 * (2 * x)⁻¹))) +
        -(2 * ((-1 / (x * x) + 6 / (16 * x * x * x)) * 1 + 0 * 0) +
          0 * ((-1 / (x * x) + 6 / (16 * x * x * x)) * 0 + x * (0 * 1))) = 0
      field_simp [hx0]; ring
  · -- wronskianSq L R2 P2 = (fourF ratFuncDiffField, 0)
    unfold wronskianSq subF
    change qAdd ratFuncDiffField (qAdd ratFuncDiffField
      (qMul ratFuncDiffField x (qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ)))
        (qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ))))
      (qNeg ratFuncDiffField (qMul ratFuncDiffField x (twoF L)
        (qMul ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ))
          (qDeriv ratFuncDiffField x (qDeriv ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ))))))))
      (qMul ratFuncDiffField x (fourF L) (qMul ratFuncDiffField x
        (subF ratFuncDiffField (ratFuncDiffField.inv x)
          (divF ratFuncDiffField (ratFuncDiffField.add (twoF ratFuncDiffField) ratFuncDiffField.one)
            (ratFuncDiffField.mul (ratFuncDiffField.mul (fourF ratFuncDiffField) (fourF ratFuncDiffField))
              (ratFuncDiffField.mul x x))), (0 : RatFunc ℚ))
        (qMul ratFuncDiffField x ((0 : RatFunc ℚ), (1 : RatFunc ℚ)) ((0 : RatFunc ℚ), (1 : RatFunc ℚ))))) =
      (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1), (0 : RatFunc ℚ))
    erw [hDP2, hDDP2, htwoL, hfourL, hR2_1]
    apply Prod.ext
    · change (0 * 0 + x * ((2 * x)⁻¹ * (2 * x)⁻¹)) +
        -(2 * (0 * 0 + x * (1 * -(4 * (x * x))⁻¹)) + x * (0 * (0 * -(4 * (x * x))⁻¹ + 1 * 0))) +
        (4 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * (0 * 0 + x * (1 * 1)) + x * (0 * (0 * 1 + 1 * 0))) +
          x * (0 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * (0 * 1 + 1 * 0) + 0 * (0 * 0 + x * (1 * 1))))) =
        (1 + 1) * (1 + 1)
      field_simp [hx0]; ring
    · change (0 * (2 * x)⁻¹ + (2 * x)⁻¹ * 0) +
        -(2 * (0 * -(4 * (x * x))⁻¹ + 1 * 0) + 0 * (0 * 0 + x * (1 * -(4 * (x * x))⁻¹))) +
        (4 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * (0 * 1 + 1 * 0) + 0 * (0 * 0 + x * (1 * 1))) +
          0 * ((x⁻¹ + -(3 * (16 * (x * x))⁻¹)) * (0 * 0 + x * (1 * 1)) + x * (0 * (0 * 1 + 1 * 0)))) = 0
      ring
  · -- (fourF ratFuncDiffField, 0) ≠ L.zero
    intro h
    have h1 : ((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) = 0 := congrArg Prod.fst h
    have h2 : (4 : RatFunc ℚ) = 0 := by linear_combination h1
    norm_num at h2
  · -- wp ≠ wm
    intro h
    have h2 : x⁻¹ = -(x⁻¹) := congrArg Prod.snd h
    have h3 : (2 : RatFunc ℚ) * x⁻¹ = 0 := by linear_combination h2
    exact mul_ne_zero two_ne_zero (inv_ne_zero hx0) h3
  · -- IsRiccatiSol L R2 wp
    have h4x_eq : (1 : RatFunc ℚ) * (((1 + 1) * (1 + 1) * x)⁻¹) = (4 * x)⁻¹ := by
      field_simp [hx0]; ring
    apply Prod.ext
    · change ratFuncDeriv (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹) +
        (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹ *
          (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹) +
          x * (x⁻¹ * x⁻¹)) =
        x⁻¹ + -((((1 : RatFunc ℚ) + 1) + 1) *
          ((((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1)) * (x * x))⁻¹))
      rw [h4x_eq, hD_inv4x]
      field_simp [hx0]; ring
    · change (ratFuncDeriv (x⁻¹) + (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * x⁻¹) +
        (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹ * x⁻¹ +
          x⁻¹ * (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹)) = 0
      rw [hD_invX, hDx']
      field_simp [hx0]; ring
  · -- IsRiccatiSol L R2 wm
    have h4x_eq : (1 : RatFunc ℚ) * (((1 + 1) * (1 + 1) * x)⁻¹) = (4 * x)⁻¹ := by
      field_simp [hx0]; ring
    apply Prod.ext
    · change ratFuncDeriv (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹) +
        (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹ *
          (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹) +
          x * (-(x⁻¹) * -(x⁻¹))) =
        x⁻¹ + -((((1 : RatFunc ℚ) + 1) + 1) *
          ((((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1)) * (x * x))⁻¹))
      rw [h4x_eq, hD_inv4x]
      field_simp [hx0]; ring
    · change (ratFuncDeriv (-(x⁻¹)) + (ratFuncDeriv x * (((1 : RatFunc ℚ) + 1) * x)⁻¹) * -(x⁻¹)) +
        (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹ * -(x⁻¹) +
          -(x⁻¹) * (1 * (((1 : RatFunc ℚ) + 1) * ((1 : RatFunc ℚ) + 1) * x)⁻¹)) = 0
      rw [hDneg, hD_invX, hDx']
      field_simp [hx0]; ring

end MO336945Proof

theorem OMA.solution : type_of% @OMA.S_mo_336945.main :=
  ⟨MO336945Proof.part1, MO336945Proof.part2, MO336945Proof.part3, MO336945Proof.part4⟩
