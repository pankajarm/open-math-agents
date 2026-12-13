import OMAStatements.S_mo_408992
import Mathlib

namespace OMA.W31_408992
open OMA.S_mo_408992

noncomputable section

section Generic
variable {R : Type} [CommRing R]

def pacg (A : PoissonAlg R) : AddCommGroup A.carrier where
  add := A.add
  add_assoc := A.add_assoc
  zero := A.zero
  zero_add := A.zero_add
  add_zero := A.add_zero
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  neg := A.neg
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  neg_add_cancel := fun a => by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg_cancel a
  add_comm := A.add_comm

lemma pzero_mul (A : PoissonAlg R) (a : A.carrier) : A.mul A.zero a = A.zero := by
  let _ := pacg A
  have h : A.mul A.zero a + A.mul A.zero a = A.mul A.zero a + 0 := by
    show A.add (A.mul A.zero a) (A.mul A.zero a) = A.add (A.mul A.zero a) A.zero
    rw [A.add_zero, A.mul_comm A.zero a, ← A.left_distrib, A.zero_add]
  exact add_left_cancel h

instance pcr (A : PoissonAlg R) : CommRing A.carrier :=
  { pacg A with
    mul := A.mul
    one := A.one
    mul_assoc := A.mul_assoc
    one_mul := A.one_mul
    mul_one := A.mul_one
    mul_comm := A.mul_comm
    left_distrib := A.left_distrib
    right_distrib := fun a b c => by
      show A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c)
      rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]
    zero_mul := pzero_mul A
    mul_zero := fun a => by
      show A.mul a A.zero = A.zero
      rw [A.mul_comm]; exact pzero_mul A a
    npow := @npowRec _ ⟨A.one⟩ ⟨A.mul⟩ }

lemma psmul_zero (A : PoissonAlg R) (r : R) : A.smul r (0 : A.carrier) = 0 := by
  have h : A.smul r (0 : A.carrier) + A.smul r 0 = A.smul r 0 + 0 := by
    show A.add (A.smul r A.zero) (A.smul r A.zero) = A.add (A.smul r A.zero) A.zero
    rw [A.add_zero, ← A.smul_add, A.zero_add]
  exact add_left_cancel h

instance pmod (A : PoissonAlg R) : Module R A.carrier where
  smul := A.smul
  one_smul := A.one_smul
  mul_smul := A.mul_smul
  smul_zero := psmul_zero A
  smul_add := A.smul_add
  add_smul := A.add_smul
  zero_smul := A.zero_smul

variable (A : PoissonAlg R)

@[simp] lemma c_add (a b : A.carrier) : A.add a b = a + b := rfl
@[simp] lemma c_neg (a : A.carrier) : A.neg a = -a := rfl
@[simp] lemma c_mul (a b : A.carrier) : A.mul a b = a * b := rfl
@[simp] lemma c_zero : A.zero = 0 := rfl
@[simp] lemma c_one : A.one = 1 := rfl
@[simp] lemma c_smul (r : R) (a : A.carrier) : A.smul r a = r • a := rfl

lemma smul_mul' (r : R) (a b : A.carrier) : (r • a) * b = r • (a * b) := A.smul_mul_assoc r a b
lemma mul_smul' (r : R) (a b : A.carrier) : a * (r • b) = r • (a * b) := by
  rw [mul_comm, smul_mul', mul_comm]

lemma br_add_left (a b c : A.carrier) :
    A.bracket (a + b) c = A.bracket a c + A.bracket b c := A.bracket_add_left a b c
lemma br_skew (a b : A.carrier) : A.bracket b a = -A.bracket a b := A.bracket_skew a b
lemma br_add_right (a b c : A.carrier) :
    A.bracket a (b + c) = A.bracket a b + A.bracket a c := by
  rw [br_skew, br_add_left, neg_add, ← br_skew, ← br_skew]
lemma br_zero_left (b : A.carrier) : A.bracket 0 b = 0 := by
  have h : A.bracket 0 b + A.bracket 0 b = A.bracket 0 b + 0 := by
    rw [← br_add_left, add_zero, add_zero]
  exact add_left_cancel h
lemma br_zero_right (b : A.carrier) : A.bracket b 0 = 0 := by
  rw [br_skew, br_zero_left, neg_zero]
lemma br_neg_left (a b : A.carrier) : A.bracket (-a) b = -A.bracket a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← br_add_left, neg_add_cancel, br_zero_left]
lemma br_neg_right (a b : A.carrier) : A.bracket a (-b) = -A.bracket a b := by
  rw [br_skew, br_neg_left, br_skew A b a]
lemma br_smul_left (r : R) (a b : A.carrier) :
    A.bracket (r • a) b = r • A.bracket a b := A.bracket_smul_left r a b
lemma br_smul_right (r : R) (a b : A.carrier) :
    A.bracket a (r • b) = r • A.bracket a b := by
  rw [br_skew, br_smul_left, br_skew A a b, smul_neg, neg_neg]
lemma br_leib (a b c : A.carrier) :
    A.bracket a (b * c) = A.bracket a b * c + b * A.bracket a c := A.bracket_leibniz a b c
lemma br_one_right (a : A.carrier) : A.bracket a 1 = 0 := by
  have h : A.bracket a 1 + A.bracket a 1 = A.bracket a 1 + 0 := by
    have := br_leib A a 1 1
    rw [mul_one, mul_one, one_mul] at this
    rw [add_zero]; exact this.symm
  exact add_left_cancel h
lemma br_one_left (a : A.carrier) : A.bracket 1 a = 0 := by
  rw [br_skew, br_one_right, neg_zero]

variable {A}

lemma L_add {D : A.carrier → A.carrier} (hD : IsRLinear A D) (a b : A.carrier) :
    D (a + b) = D a + D b := hD.1 a b
lemma L_smul {D : A.carrier → A.carrier} (hD : IsRLinear A D) (r : R) (a : A.carrier) :
    D (r • a) = r • D a := hD.2 r a
lemma L_zero {D : A.carrier → A.carrier} (hD : IsRLinear A D) : D 0 = 0 := by
  have h : D 0 + D 0 = D 0 + 0 := by rw [← L_add hD, add_zero, add_zero]
  exact add_left_cancel h
lemma L_neg {D : A.carrier → A.carrier} (hD : IsRLinear A D) (a : A.carrier) :
    D (-a) = -D a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← L_add hD, neg_add_cancel, L_zero hD]
lemma L_br {D : A.carrier → A.carrier} (hD : IsLieDer A D) (a b : A.carrier) :
    D (A.bracket a b) = A.bracket (D a) b + A.bracket a (D b) := hD.2 a b
lemma L_mul {D : A.carrier → A.carrier} (hD : IsAssocDer A D) (a b : A.carrier) :
    D (a * b) = D a * b + a * D b := hD.2 a b

lemma der_one {D : A.carrier → A.carrier} (hD : IsAssocDer A D) : D 1 = 0 := by
  have h := L_mul hD 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h2 : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

lemma lin_comm {D1 D2 : A.carrier → A.carrier} (h1 : IsRLinear A D1) (h2 : IsRLinear A D2) :
    IsRLinear A (commDer A D1 D2) := by
  refine ⟨fun a b => ?_, fun r a => ?_⟩
  · simp only [commDer, c_add, c_neg]
    rw [L_add h2, L_add h1, L_add h1, L_add h2]
    abel
  · simp only [commDer, c_add, c_neg, c_smul]
    rw [L_smul h2, L_smul h1, L_smul h1, L_smul h2, smul_add, smul_neg]

lemma lie_comm {D1 D2 : A.carrier → A.carrier} (h1 : IsLieDer A D1) (h2 : IsLieDer A D2) :
    IsLieDer A (commDer A D1 D2) := by
  refine ⟨lin_comm h1.1 h2.1, fun a b => ?_⟩
  simp only [commDer, c_add, c_neg]
  rw [L_br h2, L_br h1, L_add h1.1, L_add h2.1, L_br h1, L_br h1, L_br h2, L_br h2,
    br_add_left, br_add_right, br_neg_left, br_neg_right]
  abel

lemma assoc_comm {D1 D2 : A.carrier → A.carrier} (h1 : IsAssocDer A D1) (h2 : IsAssocDer A D2) :
    IsAssocDer A (commDer A D1 D2) := by
  refine ⟨lin_comm h1.1 h2.1, fun a b => ?_⟩
  simp only [commDer, c_add, c_neg, c_mul]
  rw [L_mul h2, L_mul h1, L_add h1.1, L_add h2.1, L_mul h1, L_mul h1, L_mul h2, L_mul h2]
  ring

lemma ham_pois (h : A.carrier) : IsPoisDer A (hamDer A h) := by
  have hl : IsRLinear A (hamDer A h) :=
    ⟨fun a b => br_add_right A h a b, fun r a => br_smul_right A r h a⟩
  refine ⟨⟨hl, fun a b => br_leib A h a b⟩, ⟨hl, fun a b => ?_⟩⟩
  simp only [hamDer, c_add]
  have hj := A.bracket_jacobi h a b
  simp only [c_add, c_zero] at hj
  rw [br_skew A h b, br_neg_right, br_skew A (A.bracket h a) b] at hj
  linear_combination hj

lemma part1 (A : PoissonAlg R) :
      (∀ D1 D2, IsLieDer A D1 → IsLieDer A D2 → IsLieDer A (commDer A D1 D2)) ∧
      (∀ D1 D2, IsPoisDer A D1 → IsPoisDer A D2 → IsPoisDer A (commDer A D1 D2)) ∧
      (∀ h, IsPoisDer A (hamDer A h)) ∧
      (∀ D h, IsLieDer A D → commDer A D (hamDer A h) = hamDer A (D h)) ∧
      (∀ D h, IsLieDer A D → IsPoissonCentral A h → IsPoissonCentral A (D h)) := by
  refine ⟨fun D1 D2 h1 h2 => lie_comm h1 h2, fun D1 D2 h1 h2 => ⟨assoc_comm h1.1 h2.1,
    lie_comm h1.2 h2.2⟩, fun h => ham_pois h, fun D h hD => ?_, fun D h hD hc => ?_⟩
  · funext f
    simp only [commDer, hamDer, c_add, c_neg]
    rw [L_br hD]
    abel
  · have hc' : ∀ g, A.bracket h g = 0 := hc
    intro g
    have e := L_br hD h g
    rw [hc' g, L_zero hD.1, hc' (D g), add_zero] at e
    exact e.symm

lemma lin_conf {A : PoissonAlg R} {X : A.carrier → A.carrier} (hX : IsRLinear A X) (c : R) :
    IsRLinear A (fun u => A.add (X u) (A.smul c u)) := by
  refine ⟨fun a b => ?_, fun r a => ?_⟩
  · simp only [c_add, c_smul]
    rw [L_add hX, smul_add]
    abel
  · simp only [c_add, c_smul]
    rw [L_smul hX, smul_add, smul_comm c r a]

lemma part2 (A : PoissonAlg R) :
      (∀ (c : R) (X : A.carrier → A.carrier) (lam : A.carrier → R),
        IsConformalPoisDer A c X →
        IsRFunctional A lam →
        (∀ f g, lam (A.bracket f g) = 0) →
        IsLieDer A (fun f => A.add (A.add (X f) (A.smul c f)) (A.smul (lam f) A.one))) ∧
      (∀ (c : R) (X : A.carrier → A.carrier),
        IsConformalPoisDer A c X →
        (∀ f g, leibnizDefect A (fun u => A.add (X u) (A.smul c u)) f g =
          A.neg (A.smul c (A.mul f g))) ∧
        (IsAssocDer A (fun u => A.add (X u) (A.smul c u)) ↔ A.smul c A.one = A.zero)) ∧
      (∀ (lam : A.carrier → R), IsRFunctional A lam →
        (IsLieDer A (fun f => A.smul (lam f) A.one) ↔
          ∀ f g, A.smul (lam (A.bracket f g)) A.one = A.zero) ∧
        (A.smul (lam A.one) A.one ≠ A.zero →
          ¬ IsAssocDer A (fun f => A.smul (lam f) A.one))) := by
  refine ⟨fun c X lam hX hlam hlb => ?_, fun c X hX => ?_, fun lam hlam => ?_⟩
  · have hX2 : ∀ a b, X (A.bracket a b) =
        A.bracket (X a) b + A.bracket a (X b) + c • A.bracket a b := hX.2
    have hl1 : ∀ a b, lam (a + b) = lam a + lam b := hlam.1
    have hl2 : ∀ (r : R) a, lam (r • a) = r * lam a := hlam.2
    refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun a b => ?_⟩
    · simp only [c_add, c_smul, c_one]
      rw [L_add hX.1.1, smul_add, hl1, add_smul]
      abel
    · simp only [c_add, c_smul, c_one]
      rw [L_smul hX.1.1, hl2, mul_smul, smul_comm c r a, smul_add, smul_add]
    · simp only [c_add, c_smul, c_one]
      rw [hX2, hlb, zero_smul, br_add_left, br_add_left, br_add_right, br_add_right,
        br_smul_left, br_smul_left, br_smul_right, br_smul_right, br_one_left, br_one_right,
        smul_zero, smul_zero]
      abel
  · have hdef : ∀ f g, leibnizDefect A (fun u => A.add (X u) (A.smul c u)) f g =
        A.neg (A.smul c (A.mul f g)) := by
      intro f g
      simp only [leibnizDefect, c_add, c_neg, c_mul, c_smul]
      rw [L_mul hX.1, add_mul, mul_add, smul_mul', mul_smul']
      abel
    refine ⟨hdef, ⟨fun hD => ?_, fun hc => ?_⟩⟩
    · have h1 := hdef 1 1
      have h2 : A.add (X (A.mul 1 1)) (A.smul c (A.mul 1 1)) = _ := hD.2 1 1
      simp only [leibnizDefect] at h1
      rw [h2] at h1
      simp only [c_add, c_neg, c_mul, c_smul, c_zero, mul_one, add_neg_cancel] at h1 ⊢
      exact (neg_eq_zero.mp h1.symm)
    · have hc' : c • (1 : A.carrier) = 0 := hc
      have hz : ∀ u : A.carrier, c • u = 0 := by
        intro u
        rw [← one_mul u, ← smul_mul', hc', zero_mul]
      refine ⟨lin_conf hX.1.1 c, fun a b => ?_⟩
      simp only [c_add, c_mul, c_smul]
      rw [hz, hz, hz, add_zero, add_zero, add_zero, L_mul hX.1]
  · have hl1 : ∀ a b, lam (a + b) = lam a + lam b := hlam.1
    have hl2 : ∀ (r : R) a, lam (r • a) = r * lam a := hlam.2
    have hlin : IsRLinear A (fun f => A.smul (lam f) A.one) := by
      refine ⟨fun a b => ?_, fun r a => ?_⟩
      · simp only [c_add, c_smul, c_one]
        rw [hl1, add_smul]
      · simp only [c_smul, c_one]
        rw [hl2, mul_smul]
    refine ⟨⟨fun hD f g => ?_, fun hb => ⟨hlin, fun a b => ?_⟩⟩, fun hne hD => ?_⟩
    · have := hD.2 f g
      simp only [c_add, c_smul, c_one, c_zero] at this ⊢
      rw [this, br_smul_left, br_smul_right, br_one_left, br_one_right]
      simp
    · have hb' : lam (A.bracket a b) • (1 : A.carrier) = 0 := hb a b
      simp only [c_add, c_smul, c_one]
      rw [hb', br_smul_left, br_smul_right, br_one_left, br_one_right]
      simp
    · apply hne
      exact der_one (D := fun f => A.smul (lam f) A.one) hD

lemma lie_lin_comb {A : PoissonAlg R} {D E : A.carrier → A.carrier} (hD : IsLieDer A D)
    (hE : IsLieDer A E) (c : R) :
    IsLieDer A (fun f => A.add (D f) (A.neg (A.smul c (E f)))) := by
  refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun a b => ?_⟩
  · simp only [c_add, c_neg, c_smul]
    rw [L_add hD.1, L_add hE.1, smul_add, neg_add]
    abel
  · simp only [c_add, c_neg, c_smul]
    rw [L_smul hD.1, L_smul hE.1, smul_add, smul_neg, smul_comm c r]
  · simp only [c_add, c_neg, c_smul]
    rw [L_br hD, L_br hE, br_add_left, br_add_right, br_neg_left, br_neg_right, br_smul_left,
      br_smul_right, smul_add, neg_add]
    abel

end Generic

section P4
open AddMonoidAlgebra

def listFs (L : List (ℤ × ℤ × ℤ)) : (ℤ × ℤ) →₀ ℤ :=
  (L.map (fun t => Finsupp.single (t.1, t.2.1) t.2.2)).sum

lemma listFs_apply (L : List (ℤ × ℤ × ℤ)) (i j : ℤ) : listFs L (i, j) = torus2Eval L i j := by
  induction L with
  | nil => simp [listFs, torus2Eval]
  | cons t rest ih =>
    obtain ⟨m, n, c⟩ := t
    simp only [listFs, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih]
    simp [torus2Eval, Finsupp.single_apply, Prod.mk.injEq]

lemma listFs_support (s : (ℤ × ℤ) →₀ ℤ) :
    listFs (s.support.toList.map (fun x => (x.1, x.2, s x))) = s := by
  unfold listFs
  rw [List.map_map]
  have : ((fun t : ℤ × ℤ × ℤ => Finsupp.single (t.1, t.2.1) t.2.2) ∘
      (fun x : ℤ × ℤ => (x.1, x.2, s x))) = fun x => Finsupp.single x (s x) := by
    funext x; simp
  rw [this, Finset.sum_map_toList]
  exact Finsupp.sum_single s

def eT : Torus2 ≃ ((ℤ × ℤ) →₀ ℤ) where
  toFun := Quot.lift listFs (fun L1 L2 h => Finsupp.ext (fun x => by
    obtain ⟨i, j⟩ := x
    rw [listFs_apply, listFs_apply]; exact h i j))
  invFun := fun s => Quot.mk _ (s.support.toList.map (fun x => (x.1, x.2, s x)))
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk L =>
      apply Quot.sound
      intro i j
      rw [← listFs_apply, ← listFs_apply, listFs_support]
  right_inv := fun s => listFs_support s

abbrev S4 := AddMonoidAlgebra ℤ (ℤ × ℤ)

def eS : Torus2 ≃ S4 := eT.trans (AddMonoidAlgebra.coeffEquiv (R := ℤ) (M := ℤ × ℤ)).symm

lemma trace_eS (x : Torus2) : torus2Trace x = (eS x).coeff (0, 0) := by
  induction x using Quot.ind with
  | mk L =>
    show torus2Eval L 0 0 = listFs L (0, 0)
    rw [listFs_apply]

def B4 : PoissonAlg ℤ where
  carrier := Torus2
  zero := eS.symm 0
  one := eS.symm 1
  add := fun x y => eS.symm (eS x + eS y)
  neg := fun x => eS.symm (-eS x)
  mul := fun x y => eS.symm (eS x * eS y)
  smul := fun r x => eS.symm (r • eS x)
  bracket := fun _ _ => eS.symm 0
  add_assoc := by intros; simp [add_assoc]
  zero_add := by intros; simp
  add_zero := by intros; simp
  add_neg_cancel := by intros; simp
  add_comm := by intros; simp [add_comm]
  mul_assoc := by intros; simp [mul_assoc]
  one_mul := by intros; simp
  mul_one := by intros; simp
  mul_comm := by intros; simp [mul_comm]
  left_distrib := by intros; simp [mul_add]
  smul_add := by intros; simp [smul_add]
  add_smul := by intros; simp [add_smul]
  mul_smul := by intros; simp [mul_smul]
  one_smul := by intros; simp
  zero_smul := by intros; simp
  smul_mul_assoc := by intros; simp [mul_assoc]
  bracket_add_left := by intros; simp
  bracket_smul_left := by intros; simp
  bracket_skew := by intros; simp
  bracket_self := by intros; rfl
  bracket_jacobi := by intros; simp
  bracket_leibniz := by intros; simp

lemma B4_coeff_one : (1 : S4).coeff (0, 0) = 1 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_same

lemma eA (a b : B4.carrier) : eS (B4.add a b) = eS a + eS b := by
  show eS (eS.symm (eS a + eS b)) = _
  rw [Equiv.apply_symm_apply]

lemma eM (a b : B4.carrier) : eS (B4.mul a b) = eS a * eS b := by
  show eS (eS.symm (eS a * eS b)) = _
  rw [Equiv.apply_symm_apply]

lemma eSm (r : ℤ) (a : B4.carrier) : eS (B4.smul r a) = r • eS a := by
  show eS (eS.symm (r • eS a)) = _
  rw [Equiv.apply_symm_apply]

lemma eZ : eS B4.zero = 0 := by
  show eS (eS.symm 0) = _
  rw [Equiv.apply_symm_apply]

lemma eO : eS B4.one = 1 := by
  show eS (eS.symm 1) = _
  rw [Equiv.apply_symm_apply]

lemma eB (a b : B4.carrier) : eS (B4.bracket a b) = 0 := by
  show eS (eS.symm 0) = _
  rw [Equiv.apply_symm_apply]

lemma trB (x : B4.carrier) : torus2Trace x = (eS x).coeff (0, 0) := trace_eS x

lemma T_add (a b : B4.carrier) : torus2Trace (B4.add a b) = torus2Trace a + torus2Trace b := by
  rw [trB, trB, trB, eA, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma T_smul (r : ℤ) (a : B4.carrier) : torus2Trace (B4.smul r a) = r * torus2Trace a := by
  rw [trB, trB, eSm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma T_one : torus2Trace B4.one = 1 := by
  rw [trB, eO, B4_coeff_one]

lemma T_br (a b : B4.carrier) : torus2Trace (B4.bracket a b) = 0 := by
  rw [trB, eB]
  rfl

lemma one_ne_zero' : B4.one ≠ B4.zero := by
  intro h
  have := congrArg eS h
  rw [eO, eZ] at this
  exact one_ne_zero this

lemma P4c : IsLieDer B4 (fun f => B4.smul (torus2Trace f) B4.one) ∧
    ¬ IsAssocDer B4 (fun f => B4.smul (torus2Trace f) B4.one) ∧
    ∀ (X : B4.carrier → B4.carrier) (c : Int), IsAssocDer B4 X →
      (fun f => B4.smul (torus2Trace f) B4.one) ≠ fun f => B4.add (X f) (B4.smul c f) := by
  have hlin : IsRFunctional B4 torus2Trace := ⟨T_add, T_smul⟩
  have P2 := ((part2 B4).2.2 torus2Trace hlin)
  refine ⟨P2.1.mpr (fun f g => by rw [T_br, B4.zero_smul]), P2.2 (by
      rw [T_one, B4.one_smul]; exact one_ne_zero'), ?_⟩
  intro X c hX heq
  have hX1 : X B4.one = B4.zero := der_one hX
  have e1 : eS (B4.smul (torus2Trace B4.one) B4.one) = eS (B4.add (X B4.one) (B4.smul c B4.one)) :=
    congrArg eS (congrFun heq B4.one)
  rw [eA, eSm, eSm, T_one, hX1, eZ, eO, zero_add] at e1
  have hc : c = 1 := by
    have := congrArg (fun z : S4 => z.coeff (0, 0)) e1
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, B4_coeff_one, smul_eq_mul,
      mul_one] at this
    exact this.symm
  subst hc
  let u : B4.carrier := eS.symm (AddMonoidAlgebra.single (1, 0) 1)
  have heu : eS u = AddMonoidAlgebra.single (1, 0) 1 := Equiv.apply_symm_apply _ _
  have hu0 : torus2Trace u = 0 := by
    rw [trB, heu, AddMonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply]
  have huu : eS (B4.mul u u) = AddMonoidAlgebra.single (2, 0) 1 := by
    rw [eM, heu, AddMonoidAlgebra.single_mul_single]
    rfl
  have huu0 : torus2Trace (B4.mul u u) = 0 := by
    rw [trB, huu, AddMonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply]
  have e2 : eS (B4.smul (torus2Trace u) B4.one) = eS (B4.add (X u) (B4.smul 1 u)) :=
    congrArg eS (congrFun heq u)
  have e3 : eS (B4.smul (torus2Trace (B4.mul u u)) B4.one) =
      eS (B4.add (X (B4.mul u u)) (B4.smul 1 (B4.mul u u))) :=
    congrArg eS (congrFun heq (B4.mul u u))
  rw [eA, eSm, eSm, hu0, zero_smul, one_smul] at e2
  rw [eA, eSm, eSm, huu0, zero_smul, one_smul] at e3
  have hL : eS (X (B4.mul u u)) = eS (B4.add (B4.mul (X u) u) (B4.mul u (X u))) :=
    congrArg eS (hX.2 u u)
  rw [eA, eM, eM] at hL
  have hXu : eS (X u) = -eS u := by linear_combination -e2
  have hXuu : eS (X (B4.mul u u)) = -eS (B4.mul u u) := by linear_combination -e3
  rw [hXu, hXuu, eM] at hL
  have hz : eS u * eS u = 0 := by linear_combination hL
  rw [← eM, huu, AddMonoidAlgebra.single_eq_zero] at hz
  exact one_ne_zero hz

lemma part4 : (∃ B : PoissonAlg Int,
      ∃ hEq : B.carrier = Torus2,
        hEq ▸ B.one = torus2Mono 0 0 1 ∧
        (let tau : B.carrier → Int := fun x => torus2Trace (hEq ▸ x)
         IsRFunctional B tau ∧
         tau B.one = 1 ∧
         (∀ f g, tau (B.bracket f g) = 0) ∧
         (let Dtau : B.carrier → B.carrier := fun f => B.smul (tau f) B.one
          IsLieDer B Dtau ∧
          ¬ IsAssocDer B Dtau ∧
          ∀ (X : B.carrier → B.carrier) (c : Int),
            IsAssocDer B X → Dtau ≠ fun f => B.add (X f) (B.smul c f)))) := by
  refine ⟨B4, rfl, ?_, ?_⟩
  · show eS.symm 1 = torus2Mono 0 0 1
    rw [Equiv.symm_apply_eq]
    apply AddMonoidAlgebra.coeff_injective
    show (1 : S4).coeff = listFs [(0, 0, 1)]
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp [listFs]
    rfl
  · exact ⟨⟨T_add, T_smul⟩, T_one, T_br, P4c⟩

end P4

section P3
open Polynomial

abbrev PP := Polynomial (Polynomial ℤ)

lemma sumInt_eq (n : ℕ) (f : ℕ → ℤ) : sumInt n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumInt, ih, Finset.sum_range_succ]

lemma poly2_ext {f g : Poly2} (h : ∀ i j, f.coeff i j = g.coeff i j) : f = g := by
  cases f; cases g
  congr
  funext i j
  exact h i j

def NN (f : Poly2) : ℕ := Classical.choose f.finite
lemma NN_spec (f : Poly2) : ∀ i j, NN f ≤ i ∨ NN f ≤ j → f.coeff i j = 0 :=
  Classical.choose_spec f.finite

def Phi (f : Poly2) : PP :=
  ∑ j ∈ Finset.range (NN f), monomial j (∑ i ∈ Finset.range (NN f), monomial i (f.coeff i j))

lemma Phi_coeff (f : Poly2) (i j : ℕ) : ((Phi f).coeff j).coeff i = f.coeff i j := by
  unfold Phi
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rw [finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · simp only [Finset.mem_range, not_lt] at hi
      exact (NN_spec f i j (Or.inl hi)).symm
  · simp only [Finset.mem_range, not_lt] at hj
    rw [coeff_zero]
    exact (NN_spec f i j (Or.inr hj)).symm

lemma Phi_inj {f g : Poly2} (h : Phi f = Phi g) : f = g :=
  poly2_ext (fun i j => by rw [← Phi_coeff, ← Phi_coeff, h])

lemma PP_ext {F G : PP} (h : ∀ i j, (F.coeff j).coeff i = (G.coeff j).coeff i) : F = G :=
  Polynomial.ext (fun j => Polynomial.ext (fun i => h i j))

lemma Phi_add (f g : Poly2) : Phi (poly2Add f g) = Phi f + Phi g :=
  PP_ext (fun i j => by simp only [Phi_coeff, coeff_add]; rfl)

lemma Phi_neg (f : Poly2) : Phi (poly2Neg f) = -Phi f :=
  PP_ext (fun i j => by simp only [Phi_coeff, coeff_neg]; rfl)

lemma Phi_smul (r : ℤ) (f : Poly2) : Phi (poly2Smul r f) = C (C r) * Phi f :=
  PP_ext (fun i j => by simp only [Phi_coeff, coeff_C_mul]; rfl)

lemma Phi_const (c : ℤ) : Phi (poly2Const c) = C (C c) :=
  PP_ext (fun i j => by
    rw [Phi_coeff, coeff_C]
    simp only [poly2Const]
    by_cases hj : j = 0
    · subst hj
      simp only [and_true, ↓reduceIte, coeff_C]
    · simp [hj])

lemma Phi_Q : Phi poly2Q = C X :=
  PP_ext (fun i j => by
    rw [Phi_coeff, coeff_C]
    simp only [poly2Q]
    by_cases hj : j = 0
    · subst hj
      simp [coeff_X]
      split_ifs <;> omega
    · simp [hj])

lemma Phi_P : Phi poly2P = X :=
  PP_ext (fun i j => by
    rw [Phi_coeff, coeff_X]
    simp only [poly2P]
    by_cases hj : j = 1
    · subst hj
      simp [coeff_one]
    · have : ¬ (1 = j) := fun h => hj h.symm
      simp [hj, this])

lemma Phi_mul (f g : Poly2) : Phi (poly2Mul f g) = Phi f * Phi g :=
  PP_ext (fun i j => by
    rw [Phi_coeff]
    simp only [poly2Mul]
    rw [coeff_mul, finsetSum_coeff]
    simp only [coeff_mul, Phi_coeff]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sumInt_eq]
    rw [Finset.sum_comm])

def dq (F : PP) : PP := ∑ j ∈ F.support, monomial j (derivative (F.coeff j))

lemma dq_coeff (F : PP) (j : ℕ) : (dq F).coeff j = derivative (F.coeff j) := by
  unfold dq
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

lemma dq_add (F G : PP) : dq (F + G) = dq F + dq G :=
  Polynomial.ext (fun j => by simp [dq_coeff])
lemma dq_neg (F : PP) : dq (-F) = -dq F :=
  Polynomial.ext (fun j => by simp [dq_coeff])
lemma dq_sub (F G : PP) : dq (F - G) = dq F - dq G :=
  Polynomial.ext (fun j => by simp [dq_coeff])
lemma dq_mul (F G : PP) : dq (F * G) = dq F * G + F * dq G :=
  Polynomial.ext (fun j => by
    simp only [dq_coeff, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib])
lemma dq_C (a : Polynomial ℤ) : dq (C a) = C (derivative a) :=
  Polynomial.ext (fun j => by
    simp only [dq_coeff, coeff_C]
    split_ifs <;> simp)
lemma dq_X : dq (X : PP) = 0 :=
  Polynomial.ext (fun j => by
    simp only [dq_coeff, coeff_X, coeff_zero]
    split_ifs <;> simp)
lemma dq_comm (F : PP) : derivative (dq F) = dq (derivative F) :=
  Polynomial.ext (fun j => by
    simp only [coeff_derivative, dq_coeff, derivative_mul, derivative_add, derivative_natCast,
      derivative_one]
    simp)

lemma Phi_Dq (f : Poly2) : Phi (poly2Dq f) = dq (Phi f) :=
  PP_ext (fun i j => by
    rw [Phi_coeff, dq_coeff, coeff_derivative, Phi_coeff]
    simp only [poly2Dq]
    push_cast
    ring)

lemma Phi_Dp (f : Poly2) : Phi (poly2Dp f) = derivative (Phi f) :=
  PP_ext (fun i j => by
    rw [Phi_coeff, coeff_derivative]
    have : ((j : Polynomial ℤ) + 1) = C ((j : ℤ) + 1) := by simp
    rw [this, coeff_mul_C, Phi_coeff]
    simp only [poly2Dp]
    push_cast
    ring)

def brP (F G : PP) : PP := dq F * derivative G - derivative F * dq G

lemma Phi_br (f g : Poly2) : Phi (poly2Bracket f g) = brP (Phi f) (Phi g) := by
  unfold poly2Bracket brP
  rw [Phi_add, Phi_mul, Phi_neg, Phi_mul, Phi_Dq, Phi_Dp, Phi_Dp, Phi_Dq]
  ring

lemma brP_jac (a b c : PP) : brP a (brP b c) + brP b (brP c a) + brP c (brP a b) = 0 := by
  simp only [brP, dq_sub, dq_mul, derivative_sub, derivative_mul, dq_comm]
  ring

lemma brP_leib (a b c : PP) : brP a (b * c) = brP a b * c + b * brP a c := by
  simp only [brP, dq_mul, derivative_mul]
  ring

lemma brP_skew (a b : PP) : brP b a = -brP a b := by
  simp only [brP]
  ring

lemma brP_self (a : PP) : brP a a = 0 := by
  simp only [brP]
  ring

lemma brP_add (a b c : PP) : brP (a + b) c = brP a c + brP b c := by
  simp only [brP, dq_add, derivative_add]
  ring

lemma brP_smul (r : ℤ) (a b : PP) : brP (C (C r) * a) b = C (C r) * brP a b := by
  simp only [brP, dq_mul, dq_C, derivative_mul, derivative_C]
  simp
  ring

def A3 : PoissonAlg ℤ where
  carrier := Poly2
  zero := poly2Const 0
  one := poly2Const 1
  add := poly2Add
  neg := poly2Neg
  mul := poly2Mul
  smul := poly2Smul
  bracket := poly2Bracket
  add_assoc := fun a b c => Phi_inj (by simp only [Phi_add]; ring)
  zero_add := fun a => Phi_inj (by simp only [Phi_add, Phi_const]; simp)
  add_zero := fun a => Phi_inj (by simp only [Phi_add, Phi_const]; simp)
  add_neg_cancel := fun a => Phi_inj (by simp only [Phi_add, Phi_neg, Phi_const]; simp)
  add_comm := fun a b => Phi_inj (by simp only [Phi_add]; ring)
  mul_assoc := fun a b c => Phi_inj (by simp only [Phi_mul]; ring)
  one_mul := fun a => Phi_inj (by simp only [Phi_mul, Phi_const]; simp)
  mul_one := fun a => Phi_inj (by simp only [Phi_mul, Phi_const]; simp)
  mul_comm := fun a b => Phi_inj (by simp only [Phi_mul]; ring)
  left_distrib := fun a b c => Phi_inj (by simp only [Phi_mul, Phi_add]; ring)
  smul_add := fun r a b => Phi_inj (by simp only [Phi_smul, Phi_add]; ring)
  add_smul := fun r s a => Phi_inj (by simp only [Phi_smul, Phi_add, map_add]; ring)
  mul_smul := fun r s a => Phi_inj (by simp only [Phi_smul, map_mul]; ring)
  one_smul := fun a => Phi_inj (by simp only [Phi_smul]; simp)
  zero_smul := fun a => Phi_inj (by simp only [Phi_smul, Phi_const]; simp)
  smul_mul_assoc := fun r a b => Phi_inj (by simp only [Phi_smul, Phi_mul]; ring)
  bracket_add_left := fun a b c => Phi_inj (by simp only [Phi_br, Phi_add, brP_add])
  bracket_smul_left := fun r a b => Phi_inj (by simp only [Phi_br, Phi_smul, brP_smul])
  bracket_skew := fun a b => Phi_inj (by rw [Phi_br, Phi_neg, Phi_br, brP_skew])
  bracket_self := fun a => Phi_inj (by simp only [Phi_br, Phi_const, brP_self]; simp)
  bracket_jacobi := fun a b c => Phi_inj (by
    simp only [Phi_br, Phi_add, Phi_const, brP_jac]; simp)
  bracket_leibniz := fun a b c => Phi_inj (by simp only [Phi_br, Phi_mul, Phi_add, brP_leib])

lemma const_inj {a b : ℤ} (h : poly2Const a = poly2Const b) : a = b := by
  have := congrArg (fun f => f.coeff 0 0) h
  simpa [poly2Const] using this

lemma smul_one_const (c : ℤ) : poly2Smul c (poly2Const 1) = poly2Const c :=
  poly2_ext (fun i j => by
    simp only [poly2Smul, poly2Const]
    split_ifs <;> simp)

lemma center_iff (h : Poly2) :
    (∀ g, poly2Bracket h g = poly2Const 0) ↔ ∃ c : Int, h = poly2Const c := by
  constructor
  · intro hc
    have h1 := congrArg Phi (hc poly2Q)
    have h2 := congrArg Phi (hc poly2P)
    rw [Phi_br, Phi_Q, Phi_const] at h1
    rw [Phi_br, Phi_P, Phi_const] at h2
    simp only [brP, derivative_C, dq_C, derivative_X, map_one, mul_zero, mul_one, zero_sub,
      map_zero, neg_eq_zero] at h1
    simp only [brP, derivative_X, dq_X, mul_one, mul_zero, sub_zero, map_zero] at h2
    have hDp : poly2Dp h = poly2Const 0 := Phi_inj (by rw [Phi_Dp, Phi_const, h1]; simp)
    have hDq : poly2Dq h = poly2Const 0 := Phi_inj (by rw [Phi_Dq, Phi_const, h2]; simp)
    have hp : ∀ i j, h.coeff i (j + 1) = 0 := by
      intro i j
      have := congrArg (fun f => f.coeff i j) hDp
      simp only [poly2Dp, poly2Const] at this
      have h0 : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
      split_ifs at this <;> exact (mul_eq_zero.mp this).resolve_left h0
    have hq : ∀ i j, h.coeff (i + 1) j = 0 := by
      intro i j
      have := congrArg (fun f => f.coeff i j) hDq
      simp only [poly2Dq, poly2Const] at this
      have h0 : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
      split_ifs at this <;> exact (mul_eq_zero.mp this).resolve_left h0
    refine ⟨h.coeff 0 0, poly2_ext (fun i j => ?_)⟩
    simp only [poly2Const]
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp [hp]
    | succ i => simp [hq]
  · rintro ⟨c, rfl⟩ g
    apply Phi_inj
    rw [Phi_br, Phi_const, Phi_const]
    simp only [brP, dq_C, derivative_C, map_zero, zero_mul, mul_zero, sub_zero]

def Dconf (f : Poly2) : Poly2 := poly2Add f (poly2Neg (poly2Mul poly2Q (poly2Dq f)))

lemma Phi_Dconf (f : Poly2) : Phi (Dconf f) = Phi f - C X * dq (Phi f) := by
  unfold Dconf
  rw [Phi_add, Phi_neg, Phi_mul, Phi_Q, Phi_Dq]
  ring

lemma Dconf_lie : IsLieDer A3 Dconf := by
  refine ⟨⟨fun (a b : Poly2) => ?_, fun r (a : Poly2) => ?_⟩, fun (a b : Poly2) => ?_⟩
  · apply Phi_inj
    show Phi (Dconf (poly2Add a b)) = Phi (poly2Add (Dconf a) (Dconf b))
    rw [Phi_Dconf, Phi_add, Phi_add, Phi_Dconf, Phi_Dconf, dq_add]
    ring
  · apply Phi_inj
    show Phi (Dconf (poly2Smul r a)) = Phi (poly2Smul r (Dconf a))
    rw [Phi_Dconf, Phi_smul, Phi_smul, Phi_Dconf, dq_mul, dq_C]
    simp only [derivative_C, map_zero, zero_mul, zero_add]
    ring
  · apply Phi_inj
    show Phi (Dconf (poly2Bracket a b)) =
      Phi (poly2Add (poly2Bracket (Dconf a) b) (poly2Bracket a (Dconf b)))
    rw [Phi_Dconf, Phi_add, Phi_br, Phi_br, Phi_br, Phi_Dconf, Phi_Dconf]
    simp only [brP, dq_sub, dq_mul, derivative_sub, derivative_mul, dq_C, derivative_C,
      derivative_X, dq_comm]
    simp
    ring

lemma Dconf_one : Dconf A3.one = A3.one := by
  apply Phi_inj
  show Phi (Dconf (poly2Const 1)) = Phi (poly2Const 1)
  rw [Phi_Dconf, Phi_const, dq_C]
  simp

lemma one_ne_zero3 : A3.one ≠ A3.zero := fun h => by
  have := const_inj h
  omega

lemma scalar3 (D : Poly2 → Poly2) (hD : IsLieDer A3 D) : ∃! c : Int, D A3.one = A3.smul c A3.one := by
  have hcen : IsPoissonCentral A3 (D A3.one) :=
    (part1 A3).2.2.2.2 D A3.one hD (fun g => br_one_left A3 g)
  obtain ⟨c, hc⟩ := (center_iff (D A3.one)).mp hcen
  refine ⟨c, ?_, fun y hy => ?_⟩
  · show D A3.one = poly2Smul c (poly2Const 1)
    rw [smul_one_const, hc]
  · have : poly2Smul y (poly2Const 1) = poly2Const c := by
      rw [← hc]; exact hy.symm
    rw [smul_one_const] at this
    exact const_inj this

lemma part3 : (∃ A : PoissonAlg Int,
      ∃ hEq : A.carrier = Poly2,
        hEq ▸ A.zero = poly2Const 0 ∧
        hEq ▸ A.one = poly2Const 1 ∧
        (∀ f g, hEq ▸ A.add (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Add f g) ∧
        (∀ r f, hEq ▸ A.smul r (hEq.symm ▸ f) = poly2Smul r f) ∧
        (∀ f g, hEq ▸ A.mul (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Mul f g) ∧
        (∀ f g, hEq ▸ A.bracket (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Bracket f g) ∧
        poly2Bracket poly2Q poly2P = poly2Const 1 ∧
        (∀ h, IsPoissonCentral A (hEq.symm ▸ h) ↔ ∃ c : Int, h = poly2Const c) ∧
        (∀ D, IsLieDer A D → ∃! c : Int, D A.one = A.smul c A.one) ∧
        (∃ Dconf : A.carrier → A.carrier,
          IsLieDer A Dconf ∧
          ¬ IsAssocDer A Dconf ∧
          Dconf A.one = A.one ∧
          ∀ D, IsLieDer A D →
            ∃! c : Int,
              let D0 := fun f => A.add (D f) (A.neg (A.smul c (Dconf f)))
              IsLieDer A D0 ∧ D0 A.one = A.zero)) := by
  refine ⟨A3, rfl, rfl, rfl, fun f g => rfl, fun r f => rfl, fun f g => rfl, fun f g => rfl,
    ?_, fun h => center_iff h, scalar3, Dconf, Dconf_lie, ?_, Dconf_one, ?_⟩
  · apply Phi_inj
    rw [Phi_br, Phi_Q, Phi_P, Phi_const]
    simp [brP, dq_C, dq_X]
  · intro hD
    have := der_one (A := A3) (D := Dconf) hD
    exact one_ne_zero3 (Dconf_one.symm.trans this)
  · intro D hD
    obtain ⟨c, hc, huniq⟩ := scalar3 D hD
    refine ⟨c, ⟨lie_lin_comb hD Dconf_lie c, ?_⟩, fun y hy => ?_⟩
    · show A3.add (D A3.one) (A3.neg (A3.smul c (Dconf A3.one))) = A3.zero
      rw [Dconf_one, ← hc]
      exact A3.add_neg_cancel _
    · have h2 : A3.add (D A3.one) (A3.neg (A3.smul y (Dconf A3.one))) = A3.zero := hy.2
      rw [Dconf_one] at h2
      apply huniq y
      have h3 : (D A3.one : A3.carrier) + -(A3.smul y A3.one : A3.carrier) = (0 : A3.carrier) :=
        h2
      have h4 := add_neg_eq_zero.mp h3
      exact h4

end P3

end
end OMA.W31_408992

open OMA.W31_408992 in
theorem OMA.solution : type_of% @OMA.S_mo_408992.main := by
  exact ⟨fun R _ A => part1 A, fun R _ A => part2 A, part3, part4⟩
