import OMAStatements.S_mo_281762
import Mathlib.Tactic

open OMA.S_mo_281762

/-! Part 1: axiom chase -/

theorem w25c_add_zero (A : EvenCohomRing) (k : ℕ) (a : A.H k) : A.add k a (A.zero k) = a := by
  rw [A.add_comm]; exact A.zero_add k a

theorem w25c_add_left_cancel (A : EvenCohomRing) (k : ℕ) {a b c : A.H k}
    (h : A.add k a b = A.add k a c) : b = c := by
  have h2 := congrArg (A.add k (A.neg k a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

theorem w25c_cup_zero (A : EvenCohomRing) {i j : ℕ} (a : A.H i) :
    A.cup a (A.zero j) = A.zero (i + j) := by
  have h := A.cup_add_right a (A.zero j) (A.zero j)
  rw [A.zero_add] at h
  apply w25c_add_left_cancel A (i + j) (a := A.cup a (A.zero j))
  rw [← h, w25c_add_zero]

theorem w25c_cup_nsmul (A : EvenCohomRing) {i j : ℕ} (a : A.H i) (m : ℕ) (x : A.H j) :
    A.cup a (nsmulCohom A j m x) = nsmulCohom A (i + j) m (A.cup a x) := by
  induction m with
  | zero => exact w25c_cup_zero A a
  | succ m ih =>
    show A.cup a (A.add j (nsmulCohom A j m x) x) = A.add (i + j) (nsmulCohom A (i + j) m (A.cup a x)) (A.cup a x)
    rw [A.cup_add_right, ih]

theorem w25c_push_nsmul {A B : EvenCohomRing} (G : GysinMap A B) {k : ℕ} (m : ℕ) (x : A.H k) :
    G.push (nsmulCohom A k m x) = nsmulCohom B (k + 1) m (G.push x) := by
  induction m with
  | zero => exact G.push_zero
  | succ m ih =>
    show G.push (A.add k (nsmulCohom A k m x) x) = B.add (k + 1) (nsmulCohom B (k + 1) m (G.push x)) (G.push x)
    rw [G.push_add, ih]

theorem w25c_map_nsmul {A B : EvenCohomRing} (f : GradedRingHom B A) (k : ℕ) (m : ℕ) (x : B.H k) :
    f.map k (nsmulCohom B k m x) = nsmulCohom A k m (f.map k x) := by
  induction m with
  | zero => exact f.map_zero k
  | succ m ih =>
    show f.map k (B.add k (nsmulCohom B k m x) x) = A.add k (nsmulCohom A k m (f.map k x)) (f.map k x)
    rw [f.map_add, ih]

theorem w25c_part1a (D : BlowUpCohomologyData) (β : D.HX.H 1) :
    D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 β)) =
      D.HW.add 2 (D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))
        (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β)))) := by
  have s1 : D.j2.push (D.j2.pull.map 1 β) = D.HX.cup β (D.j2.push D.HZ.one) := by
    have h := D.j2.proj_formula β D.HZ.one
    rw [D.HZ.cup_one] at h
    exact h
  have s2 : D.pi_pull.map 2 (D.HX.cup β (D.j2.push D.HZ.one)) =
      D.HW.cup (D.pi_pull.map 1 β) (D.pi_pull.map 1 (D.j2.push D.HZ.one)) :=
    D.pi_pull.map_cup β (D.j2.push D.HZ.one)
  have s5 : D.HW.cup (D.pi_pull.map 1 β) (D.j1.push D.HY1.one) =
      D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)) := by
    have h := D.j1.proj_formula (D.pi_pull.map 1 β) D.HY1.one
    rw [D.HY1.cup_one, D.sq_strict] at h
    exact h.symm
  have s6 : D.HW.cup (D.pi_pull.map 1 β) (D.jE.push D.HE.one) =
      D.jE.push (D.pE_pull.map 1 (D.iY_pull.map 1 β)) := by
    have h := D.jE.proj_formula (D.pi_pull.map 1 β) D.HE.one
    rw [D.HE.cup_one, D.sq_exc] at h
    exact h.symm
  rw [s1, s2, D.strict_transform_class, D.HW.cup_add_right, s5, w25c_cup_nsmul, s6,
    w25c_map_nsmul, w25c_push_nsmul]

theorem w25c_part1b (D : BlowUpCohomologyData) (β : D.HX.H 1)
    (hne : nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β) ≠ D.HY.zero 1) :
    D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)) ≠
      D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))) := by
  intro heq
  rw [D.pi1_left_inv, w25c_part1a] at heq
  have h0 : D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β))) =
      D.HW.zero 2 := by
    apply w25c_add_left_cancel D.HW 2 (a := D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 β)))
    rw [← heq, w25c_add_zero]
  apply hne
  have := D.blowup_h4_inj (D.HX.zero 2) (D.HX.zero 2)
    (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 β)) (D.HY.zero 1) (by
      rw [h0, D.pE_pull.map_zero, D.jE.push_zero])
  exact this.2

/-! Part 3: toy integral model -/

def w25cZ : EvenCohomRing where
  H _ := ℤ
  zero _ := (0 : ℤ)
  add _ a b := (a + b : ℤ)
  neg _ a := (-a : ℤ)
  one := (1 : ℤ)
  cup a b := ((a : ℤ) * (b : ℤ) : ℤ)
  add_assoc _ a b c := add_assoc (a : ℤ) b c
  zero_add _ a := zero_add (a : ℤ)
  add_comm _ a b := add_comm (a : ℤ) b
  add_left_neg _ a := neg_add_cancel (a : ℤ)
  cup_one a := mul_one (a : ℤ)
  cup_add_right a b c := mul_add (a : ℤ) b c

def w25cW : EvenCohomRing where
  H _ := ℤ × ℤ
  zero _ := ((0 : ℤ), (0 : ℤ))
  add _ a b := ((a : ℤ × ℤ) + b : ℤ × ℤ)
  neg _ a := (-(a : ℤ × ℤ) : ℤ × ℤ)
  one := ((1 : ℤ), (1 : ℤ))
  cup a b := (((a : ℤ × ℤ).1 * (b : ℤ × ℤ).1, (a : ℤ × ℤ).2 * (b : ℤ × ℤ).2) : ℤ × ℤ)
  add_assoc _ a b c := add_assoc (a : ℤ × ℤ) b c
  zero_add _ a := zero_add (a : ℤ × ℤ)
  add_comm _ a b := add_comm (a : ℤ × ℤ) b
  add_left_neg _ a := neg_add_cancel (a : ℤ × ℤ)
  cup_one a := by
    show (((a : ℤ × ℤ).1 * 1, (a : ℤ × ℤ).2 * 1) : ℤ × ℤ) = a
    simp
  cup_add_right a b c := by
    show (((a : ℤ × ℤ).1 * ((b : ℤ × ℤ) + c).1, (a : ℤ × ℤ).2 * ((b : ℤ × ℤ) + c).2) : ℤ × ℤ) =
      ((a : ℤ × ℤ).1 * (b : ℤ × ℤ).1, (a : ℤ × ℤ).2 * (b : ℤ × ℤ).2) +
      ((a : ℤ × ℤ).1 * (c : ℤ × ℤ).1, (a : ℤ × ℤ).2 * (c : ℤ × ℤ).2)
    ext <;> simp [mul_add]

def w25cId (A : EvenCohomRing) : GradedRingHom A A where
  map _ x := x
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_one := rfl
  map_cup _ _ := rfl

def w25cDiag : GradedRingHom w25cZ w25cW where
  map _ x := (((x : ℤ), (x : ℤ)) : ℤ × ℤ)
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_one := rfl
  map_cup _ _ := rfl

def w25cFst : GradedRingHom w25cW w25cZ where
  map _ x := (x : ℤ × ℤ).1
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_one := rfl
  map_cup _ _ := rfl

def w25cSnd : GradedRingHom w25cW w25cZ where
  map _ x := (x : ℤ × ℤ).2
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_one := rfl
  map_cup _ _ := rfl

def w25cJ1 : GysinMap w25cZ w25cW where
  pull := w25cFst
  push a := (((a : ℤ), (0 : ℤ)) : ℤ × ℤ)
  push_zero := rfl
  push_add _ _ := Prod.ext rfl rfl
  proj_formula _ _ := Prod.ext rfl (mul_zero _).symm

def w25cJE : GysinMap w25cZ w25cW where
  pull := w25cSnd
  push a := (((0 : ℤ), (a : ℤ)) : ℤ × ℤ)
  push_zero := rfl
  push_add _ _ := Prod.ext rfl rfl
  proj_formula _ _ := Prod.ext (mul_zero _).symm rfl

def w25cJ2 : GysinMap w25cZ w25cZ where
  pull := w25cId w25cZ
  push a := (a : ℤ)
  push_zero := rfl
  push_add _ _ := rfl
  proj_formula _ _ := rfl

def w25cD : BlowUpCohomologyData where
  HX := w25cZ
  HY := w25cZ
  HZ := w25cZ
  HW := w25cW
  HE := w25cZ
  HY1 := w25cZ
  pi_pull := w25cDiag
  iY_pull := w25cId w25cZ
  pE_pull := w25cId w25cZ
  pi1_pull := w25cId w25cZ
  pi1_pull_inv := w25cId w25cZ
  pi1_left_inv _ _ := rfl
  pi1_right_inv _ _ := rfl
  j1 := w25cJ1
  j2 := w25cJ2
  jE := w25cJE
  sq_strict _ _ := rfl
  sq_exc _ _ := rfl
  mult := 1
  strict_transform_class := rfl
  blowup_h4_inj := by
    show ∀ a₁ a₂ b₁ b₂ : ℤ, (((a₁, a₁) : ℤ × ℤ) + (0, b₁) = (a₂, a₂) + (0, b₂)) →
      a₁ = a₂ ∧ b₁ = b₂
    intro a₁ a₂ b₁ b₂ h
    simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero, zero_add] at h
    exact ⟨h.1, by omega⟩

theorem w25c_part3 : ∃ (D : BlowUpCohomologyData) (α : D.HY1.H 1),
      D.mult = 1 ∧
      D.j1.push α ≠ D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 α)) :=
  ⟨w25cD, (1 : ℤ), rfl, fun h => absurd (congrArg Prod.snd h) (by decide)⟩

/-! Part 2: concrete geometry -/

theorem w25c_mul_zero (k : BaseField) (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h1 : k.add (k.neg (k.mul a k.zero)) (k.add (k.mul a k.zero) (k.mul a k.zero)) =
      k.add (k.neg (k.mul a k.zero)) (k.mul a k.zero) := by rw [h]
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
  exact h1

def w25cR (k : BaseField) : CommRing k.carrier where
  add := k.add
  zero := k.zero
  neg := k.neg
  mul := k.mul
  one := k.one
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_zero a := (k.add_comm a k.zero).trans (k.zero_add a)
  add_comm := k.add_comm
  neg_add_cancel := k.add_left_neg
  mul_assoc := k.mul_assoc
  one_mul := k.one_mul
  mul_one a := (k.mul_comm a k.one).trans (k.one_mul a)
  left_distrib := k.left_distrib
  right_distrib a b c := by
    show k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c)
    rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]
  zero_mul a := (k.mul_comm k.zero a).trans (w25c_mul_zero k a)
  mul_zero a := w25c_mul_zero k a
  mul_comm := k.mul_comm
  nsmul := @nsmulRec k.carrier ⟨k.zero⟩ ⟨k.add⟩
  zsmul := @zsmulRec k.carrier ⟨k.zero⟩ ⟨k.add⟩ ⟨k.neg⟩ (@nsmulRec k.carrier ⟨k.zero⟩ ⟨k.add⟩)

theorem w25c_cancel (k : BaseField) {a b : k.carrier} (ha : a ≠ k.zero) (h : k.mul a b = k.zero) :
    b = k.zero := by
  letI := w25cR k
  have hi : a * k.inv a = 1 := k.mul_inv_cancel a ha
  have h' : a * b = 0 := h
  show b = 0
  linear_combination (k.inv a) * h' - b * hi

theorem w25c_proj2 (k : BaseField) (u v : NonzeroVec k 1)
    (hdet : k.mul (u.1 ⟨0, by decide⟩) (v.1 ⟨1, by decide⟩) =
      k.mul (u.1 ⟨1, by decide⟩) (v.1 ⟨0, by decide⟩)) :
    (projSetoid k 1).r u v := by
  letI := w25cR k
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  have hdet' : u 0 * v 1 = u 1 * v 0 := hdet
  have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      obtain ⟨i, hi⟩ := hu
      rcases hall i with rfl | rfl
      · exact absurd h0 hi
      · exact hi
    have hv0 : v 0 = 0 := by
      have : u 1 * v 0 = 0 := by rw [← hdet', h0, zero_mul]
      exact w25c_cancel k h1 this
    have hi : u 1 * k.inv (u 1) = 1 := k.mul_inv_cancel _ h1
    refine ⟨v 1 * k.inv (u 1), ?_, ?_⟩
    · intro hc
      have hc' : v 1 * k.inv (u 1) = 0 := hc
      obtain ⟨i, hi'⟩ := hv
      rcases hall i with rfl | rfl
      · exact hi' hv0
      · apply hi'
        show v 1 = 0
        linear_combination (u 1) * hc' - (v 1) * hi
    · intro i
      show v i = v 1 * k.inv (u 1) * u i
      rcases hall i with rfl | rfl
      · rw [hv0, h0, mul_zero]
      · linear_combination (-(v 1)) * hi
  · have hi : u 0 * k.inv (u 0) = 1 := k.mul_inv_cancel _ h0
    refine ⟨v 0 * k.inv (u 0), ?_, ?_⟩
    · intro hc
      have hc' : v 0 * k.inv (u 0) = 0 := hc
      have hv0 : v 0 = 0 := by linear_combination (u 0) * hc' - (v 0) * hi
      have hv1 : v 1 = 0 := by
        have : u 0 * v 1 = 0 := by rw [hdet', hv0, mul_zero]
        exact w25c_cancel k h0 this
      obtain ⟨i, hi'⟩ := hv
      rcases hall i with rfl | rfl
      · exact hi' hv0
      · exact hi' hv1
    · intro i
      show v i = v 0 * k.inv (u 0) * u i
      rcases hall i with rfl | rfl
      · linear_combination (-(v 0)) * hi
      · linear_combination (k.inv (u 0)) * hdet' - (v 1) * hi

theorem w25c_zero_mul (k : BaseField) (a : k.carrier) : k.mul k.zero a = k.zero :=
  (k.mul_comm _ _).trans (w25c_mul_zero k a)

theorem w25c_det_of_inc (k : BaseField) (x2 x3 u0 u1 v0 v1 : k.carrier)
    (hx : ¬ (x2 = k.zero ∧ x3 = k.zero))
    (h1 : k.mul x2 u1 = k.mul x3 u0) (h2 : k.mul x2 v1 = k.mul x3 v0) :
    k.mul u0 v1 = k.mul u1 v0 := by
  letI := w25cR k
  have h1' : x2 * u1 = x3 * u0 := h1
  have h2' : x2 * v1 = x3 * v0 := h2
  show u0 * v1 = u1 * v0
  by_cases hx2 : x2 = 0
  · have hx3 : x3 ≠ 0 := fun h => hx ⟨hx2, h⟩
    have h3 : x3 * (u0 * v1 - u1 * v0) = 0 := by
      linear_combination (-v1) * h1' + u1 * h2'
    have h4 := w25c_cancel k hx3 h3
    have h4' : u0 * v1 - u1 * v0 = 0 := h4
    linear_combination h4'
  · have h3 : x2 * (u0 * v1 - u1 * v0) = 0 := by linear_combination u0 * h2' - v0 * h1'
    have h4 := w25c_cancel k hx2 h3
    have h4' : u0 * v1 - u1 * v0 = 0 := h4
    linear_combination h4'

def w25cE0 (k : BaseField) : NonzeroVec k 1 :=
  ⟨fun i => if i.1 = 0 then k.one else k.zero, ⟨⟨0, by decide⟩, fun h => k.zero_ne_one h.symm⟩⟩

def w25cE1 (k : BaseField) : NonzeroVec k 1 :=
  ⟨fun i => if i.1 = 0 then k.zero else k.one, ⟨⟨1, by decide⟩, fun h => k.zero_ne_one h.symm⟩⟩

def w25cP0 (k : BaseField) : NonzeroVec k 3 :=
  ⟨fun i => if i.1 = 0 then k.one else k.zero, ⟨⟨0, by decide⟩, fun h => k.zero_ne_one h.symm⟩⟩

theorem w25c_part2 (k : BaseField) :
      (∀ p₁ p₂ : BlowUpP3Line k, ¬ excDivisor k p₁ → ¬ excDivisor k p₂ →
        blowUpProj k p₁ = blowUpProj k p₂ → p₁ = p₂) ∧
      (∀ x : ProjSpace k 3, ¬ lineP3 k x → ∃ p : BlowUpP3Line k, ¬ excDivisor k p ∧ blowUpProj k p = x) ∧
      (∀ p₁ p₂ : BlowUpP3Line k, strictTransformH k p₁ → strictTransformH k p₂ →
        blowUpProj k p₁ = blowUpProj k p₂ → p₁ = p₂) ∧
      (∀ x : ProjSpace k 3, hyperplaneP3 k x → ∃ p : BlowUpP3Line k, strictTransformH k p ∧ blowUpProj k p = x) ∧
      (∃ p : BlowUpP3Line k, strictTransformH k p ∧ excDivisor k p) ∧
      (∃ p : BlowUpP3Line k, excDivisor k p ∧ ¬ strictTransformH k p) ∧
      (∀ p : BlowUpP3Line k, hyperplaneP3 k (blowUpProj k p) ↔ strictTransformH k p ∨ excDivisor k p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨X, U⟩, h₁⟩ ⟨⟨X', V⟩, h₂⟩ hE₁ _ hπ
    change X = X' at hπ
    subst hπ
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    obtain ⟨u, rfl⟩ := Quotient.exists_rep U
    obtain ⟨v, rfl⟩ := Quotient.exists_rep V
    have e1 : k.mul (x.1 ⟨2, by decide⟩) (u.1 ⟨1, by decide⟩) =
        k.mul (x.1 ⟨3, by decide⟩) (u.1 ⟨0, by decide⟩) := h₁
    have e2 : k.mul (x.1 ⟨2, by decide⟩) (v.1 ⟨1, by decide⟩) =
        k.mul (x.1 ⟨3, by decide⟩) (v.1 ⟨0, by decide⟩) := h₂
    have hx : ¬ (x.1 ⟨2, by decide⟩ = k.zero ∧ x.1 ⟨3, by decide⟩ = k.zero) := hE₁
    apply Subtype.ext
    exact Prod.ext rfl (Quotient.sound (w25c_proj2 k u v (w25c_det_of_inc k _ _ _ _ _ _ hx e1 e2)))
  · intro X hL
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    have hx : ¬ (x.1 ⟨2, by decide⟩ = k.zero ∧ x.1 ⟨3, by decide⟩ = k.zero) := hL
    let u : NonzeroVec k 1 := ⟨fun i => if i.1 = 0 then x.1 ⟨2, by decide⟩ else x.1 ⟨3, by decide⟩, by
      by_cases h2 : x.1 ⟨2, by decide⟩ = k.zero
      · exact ⟨⟨1, by decide⟩, fun h => hx ⟨h2, h⟩⟩
      · exact ⟨⟨0, by decide⟩, h2⟩⟩
    refine ⟨⟨(Quotient.mk _ x, Quotient.mk _ u), ?_⟩, hL, rfl⟩
    show k.mul (x.1 ⟨2, by decide⟩) (x.1 ⟨3, by decide⟩) = k.mul (x.1 ⟨3, by decide⟩) (x.1 ⟨2, by decide⟩)
    exact k.mul_comm _ _
  · rintro ⟨⟨X, U⟩, h₁⟩ ⟨⟨X', V⟩, h₂⟩ hY₁ hY₂ hπ
    change X = X' at hπ
    subst hπ
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    obtain ⟨u, rfl⟩ := Quotient.exists_rep U
    obtain ⟨v, rfl⟩ := Quotient.exists_rep V
    have hu : u.1 ⟨1, by decide⟩ = k.zero := hY₁.2
    have hv : v.1 ⟨1, by decide⟩ = k.zero := hY₂.2
    apply Subtype.ext
    refine Prod.ext rfl (Quotient.sound (w25c_proj2 k u v ?_))
    rw [hu, hv, w25c_mul_zero, w25c_zero_mul]
  · intro X hH
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    have h3 : x.1 ⟨3, by decide⟩ = k.zero := hH
    refine ⟨⟨(Quotient.mk _ x, Quotient.mk _ (w25cE0 k)), ?_⟩, ⟨hH, rfl⟩, rfl⟩
    show k.mul (x.1 ⟨2, by decide⟩) k.zero = k.mul (x.1 ⟨3, by decide⟩) k.one
    rw [h3, w25c_mul_zero, w25c_zero_mul]
  · refine ⟨⟨(Quotient.mk _ (w25cP0 k), Quotient.mk _ (w25cE0 k)), ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    show k.mul k.zero k.zero = k.mul k.zero k.one
    rw [w25c_zero_mul, w25c_zero_mul]
  · refine ⟨⟨(Quotient.mk _ (w25cP0 k), Quotient.mk _ (w25cE1 k)), ?_⟩, ⟨rfl, rfl⟩, ?_⟩
    · show k.mul k.zero k.one = k.mul k.zero k.zero
      rw [w25c_zero_mul, w25c_zero_mul]
    · intro h
      exact k.zero_ne_one h.2.symm
  · rintro ⟨⟨X, U⟩, h⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep X
    obtain ⟨u, rfl⟩ := Quotient.exists_rep U
    have e : k.mul (x.1 ⟨2, by decide⟩) (u.1 ⟨1, by decide⟩) =
        k.mul (x.1 ⟨3, by decide⟩) (u.1 ⟨0, by decide⟩) := h
    show x.1 ⟨3, by decide⟩ = k.zero ↔
      (x.1 ⟨3, by decide⟩ = k.zero ∧ u.1 ⟨1, by decide⟩ = k.zero) ∨
        (x.1 ⟨2, by decide⟩ = k.zero ∧ x.1 ⟨3, by decide⟩ = k.zero)
    constructor
    · intro h3
      by_cases h2 : x.1 ⟨2, by decide⟩ = k.zero
      · exact Or.inr ⟨h2, h3⟩
      · refine Or.inl ⟨h3, ?_⟩
        apply w25c_cancel k h2
        rw [e, h3, w25c_zero_mul]
    · rintro (⟨h3, _⟩ | ⟨_, h3⟩) <;> exact h3

theorem OMA.solution : type_of% @OMA.S_mo_281762.main :=
  ⟨fun D β => ⟨w25c_part1a D β, w25c_part1b D β⟩, w25c_part2, w25c_part3⟩
