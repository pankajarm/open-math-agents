import OMAStatements.S_mo_154628
import Mathlib

namespace OMA.W3019
open OMA.S_mo_154628

section sep
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

theorem sep_symm (h : Separated R X Y) : Separated R Y X := by
  intro x y
  obtain ⟨w, hw1, hw2⟩ := Function.bijective_iff_has_inverse.mp (h y x)
  refine Function.bijective_iff_has_inverse.mpr ⟨fun n => n - x (w (y n)), ?_, ?_⟩
  · intro n
    have e1 : w (y (n + x (y n))) = y n := by
      have := hw1 (y n)
      simpa only [map_add] using this
    show n + x (y n) - x (w (y (n + x (y n)))) = n
    rw [e1]
    abel
  · intro n
    have hv : w (y n) + y (x (w (y n))) = y n := hw2 (y n)
    have e2 : y (n - x (w (y n))) = w (y n) := by
      rw [map_sub]
      exact sub_eq_iff_eq_add.2 hv.symm
    show n - x (w (y n)) + x (y (n - x (w (y n)))) = n
    rw [e2]
    abel

theorem sep_iff_unit : Separated R X Y ↔
    ∀ (x : Y →ₗ[R] X) (y : X →ₗ[R] Y), IsUnit (1 + x.comp y : Module.End R X) := by
  unfold Separated
  refine forall₂_congr fun x y => ?_
  rw [Module.End.isUnit_iff]
  rfl

theorem sep_pi_right {κ : Type*} [Fintype κ] [DecidableEq κ] (N : κ → Type*)
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)] (h : ∀ j, Separated R X (N j)) :
    Separated R X (∀ j, N j) := by
  rw [sep_iff_unit]
  intro x y
  have hdec : x.comp y = ∑ j, (x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y) := by
    ext m
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.coe_proj, Function.eval]
    rw [← map_sum, Finset.univ_sum_single]
  rw [hdec]
  suffices H : ∀ s : Finset κ, IsUnit (1 + ∑ j ∈ s,
      (x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y) : Module.End R X) from
    H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    obtain ⟨u, hu⟩ := ih
    have key := (sep_iff_unit.1 (h j))
      ((↑u⁻¹ : Module.End R X).comp (x.comp (LinearMap.single R N j))) ((LinearMap.proj j).comp y)
    have e : (1 + ((x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y) +
        ∑ j ∈ s, (x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y)) :
          Module.End R X) =
        ↑u * (1 + ((↑u⁻¹ : Module.End R X).comp (x.comp (LinearMap.single R N j))).comp
          ((LinearMap.proj j).comp y)) := by
      rw [mul_add, mul_one, hu]
      have : (↑u : Module.End R X) * (((↑u⁻¹ : Module.End R X).comp
          (x.comp (LinearMap.single R N j))).comp ((LinearMap.proj j).comp y)) =
          (x.comp (LinearMap.single R N j)).comp ((LinearMap.proj j).comp y) := by
        have hu1 : ∀ z, (↑u : Module.End R X) ((↑u⁻¹ : Module.End R X) z) = z := fun z => by
          rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
        ext m
        simp only [Module.End.mul_apply, LinearMap.comp_apply, hu1]
      rw [← hu, this, hu]
      abel
    rw [e]
    exact u.isUnit.mul key

theorem partC (hloc : IsLocalRing (Module.End R X))
    (hne : ∀ (x : Y →ₗ[R] X) (y : X →ₗ[R] Y), x.comp y ≠ LinearMap.id) : Separated R X Y := by
  rw [sep_iff_unit]
  intro x y
  have hsum : -(x.comp y : Module.End R X) + (1 + x.comp y) = 1 := by abel
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h | h
  · exfalso
    obtain ⟨v, hv⟩ := (IsUnit.neg_iff _).1 h |>.exists_right_inv
    apply hne x (y.comp v)
    rw [← LinearMap.comp_assoc]
    exact hv
  · exact h

theorem base {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (hM : IsLocalRing (Module.End R M)) (hN : IsLocalRing (Module.End R N))
    (hiso : ¬ Nonempty (M ≃ₗ[R] N)) : Separated R M N := by
  apply partC hM
  intro x y hxy
  have he : (y.comp x : Module.End R N) * (y.comp x) = y.comp x := by
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc x y x, hxy,
      LinearMap.id_comp]
  have hsum : (y.comp x : Module.End R N) + (1 - y.comp x) = 1 := by abel
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h | h
  · have h1 : (y.comp x : Module.End R N) = 1 := by
      obtain ⟨u, hu⟩ := h
      have := congrArg (fun z => (↑u⁻¹ : Module.End R N) * z) he
      simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
      rw [← hu]
      exact this
    exact hiso ⟨LinearEquiv.ofLinearMap y x h1 hxy⟩
  · have h0 : (y.comp x : Module.End R N) = 0 := by
      obtain ⟨u, hu⟩ := h
      have h2 : (y.comp x : Module.End R N) * (1 - y.comp x) = 0 := by
        rw [mul_sub, mul_one, he, sub_self]
      have := congrArg (fun z => z * (↑u⁻¹ : Module.End R N)) h2
      simp only [← hu, mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
      exact this
    have : (LinearMap.id : Module.End R M) = 0 := by
      rw [← hxy]
      calc x.comp y = (x.comp y).comp (x.comp y) := by rw [hxy, LinearMap.id_comp]
        _ = x.comp ((y.comp x).comp y) := by
          rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
        _ = 0 := by rw [h0]; simp
    exact one_ne_zero (α := Module.End R M) this

end sep

theorem partA {R : Type*} [Ring R] (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ι → Type*)
    (N : κ → Type*) [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)]
    [∀ i, Module R (M i)] [∀ j, Module R (N j)]
    [∀ i, IsLocalRing (Module.End R (M i))] [∀ j, IsLocalRing (Module.End R (N j))]
    (h : ∀ i j, ¬ Nonempty (M i ≃ₗ[R] N j)) : Separated R (∀ i, M i) (∀ j, N j) := by
  classical
  refine sep_symm (sep_pi_right M fun i => sep_symm ?_)
  exact sep_pi_right N fun j => base inferInstance inferInstance (h i j)

section blocks
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

/-- Upper shear `(m, n) ↦ (m + x n, n)`. -/
def Ue (x : Y →ₗ[R] X) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (p.1 + x p.2, p.2)
  invFun p := (p.1 - x p.2, p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1
    abel
  map_smul' c p := by simp [smul_add]
  left_inv p := by simp
  right_inv p := by simp

/-- Lower shear `(m, n) ↦ (m, y m + n)`. -/
def Le (y : X →ₗ[R] Y) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (p.1, y p.1 + p.2)
  invFun p := (p.1, p.2 - y p.1)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1
    abel
  map_smul' c p := by simp [smul_add]
  left_inv p := by simp
  right_inv p := by simp

/-- Diagonal automorphism. -/
def De (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) : (X × Y) ≃ₗ[R] (X × Y) := LinearEquiv.prodCongr a b

@[simp] theorem Ue_apply (x : Y →ₗ[R] X) (p : X × Y) : Ue x p = (p.1 + x p.2, p.2) := rfl
@[simp] theorem Le_apply (y : X →ₗ[R] Y) (p : X × Y) : Le y p = (p.1, y p.1 + p.2) := rfl
@[simp] theorem De_apply (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (p : X × Y) :
    De a b p = (a p.1, b p.2) := rfl

theorem Ue_add (x x' : Y →ₗ[R] X) : Ue (x + x') = Ue x * Ue x' := by
  refine LinearEquiv.ext fun p => ?_
  simp only [Ue_apply, LinearEquiv.mul_apply, LinearMap.add_apply, Prod.mk.injEq, and_true]
  abel

theorem Ue_zero : Ue (0 : Y →ₗ[R] X) = 1 := by
  refine LinearEquiv.ext fun p => ?_
  simp

theorem Le_add (y y' : X →ₗ[R] Y) : Le (y + y') = Le y * Le y' := by
  refine LinearEquiv.ext fun p => ?_
  simp only [Le_apply, LinearEquiv.mul_apply, LinearMap.add_apply, Prod.mk.injEq, true_and]
  abel

theorem Le_zero : Le (0 : X →ₗ[R] Y) = 1 := by
  refine LinearEquiv.ext fun p => ?_
  simp

theorem De_mul (a a' : X ≃ₗ[R] X) (b b' : Y ≃ₗ[R] Y) : De (a * a') (b * b') = De a b * De a' b' := by
  refine LinearEquiv.ext fun p => ?_
  simp

theorem De_one : De (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) = 1 := by
  refine LinearEquiv.ext fun p => ?_
  simp

theorem act_apply (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (n : Y) :
    act a b x n = a (x (b.symm n)) := rfl

theorem conj_U (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) :
    De a b * Ue x = Ue (act a b x) * De a b := by
  refine LinearEquiv.ext fun p => ?_
  simp [act_apply]

theorem conj_L (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y) :
    De a b * Le y = Le (act b a y) * De a b := by
  refine LinearEquiv.ext fun p => ?_
  simp [act_apply]

/-- The lower-diagonal-upper form of an automorphism. -/
def IsLDU (g : (X × Y) ≃ₗ[R] (X × Y)) (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X)
    (y : X →ₗ[R] Y) : Prop :=
  ∀ m n, g (m, n) = (a (m + x n), y (a (m + x n)) + b n)

theorem isLDU_iff_eq {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X} {b : Y ≃ₗ[R] Y}
    {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} : IsLDU g a b x y ↔ g = Le y * De a b * Ue x := by
  constructor
  · intro h
    refine LinearEquiv.ext fun p => ?_
    rw [show p = (p.1, p.2) from rfl, h]
    rfl
  · rintro rfl m n
    rfl

theorem isLDU_unique {g : (X × Y) ≃ₗ[R] (X × Y)} {a a' : X ≃ₗ[R] X} {b b' : Y ≃ₗ[R] Y}
    {x x' : Y →ₗ[R] X} {y y' : X →ₗ[R] Y} (h1 : IsLDU g a b x y) (h2 : IsLDU g a' b' x' y') :
    a = a' ∧ b = b' ∧ x = x' ∧ y = y' := by
  have hm : ∀ m, a m = a' m ∧ y (a m) = y' (a' m) := by
    intro m
    have e := (h1 m 0).symm.trans (h2 m 0)
    simp only [map_zero, add_zero, Prod.mk.injEq] at e
    exact e
  have ha : a = a' := LinearEquiv.ext fun m => (hm m).1
  subst ha
  have hy : y = y' := by
    ext u
    have := (hm (a.symm u)).2
    simpa using this
  subst hy
  have hn : ∀ n, a (x n) = a (x' n) ∧ y (a (x n)) + b n = y (a (x' n)) + b' n := by
    intro n
    have e := (h1 0 n).symm.trans (h2 0 n)
    simp only [zero_add, Prod.mk.injEq] at e
    exact e
  have hx : x = x' := by
    ext n
    exact a.injective (hn n).1
  subst hx
  refine ⟨rfl, LinearEquiv.ext fun n => ?_, rfl, rfl⟩
  have := (hn n).2
  simpa using this

theorem exists_LDU (hS : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) :
    ∃ a b x y, IsLDU g a b x y := by
  let A : X →ₗ[R] X := (LinearMap.fst R X Y).comp (g.toLinearMap.comp (LinearMap.inl R X Y))
  let B : Y →ₗ[R] X := (LinearMap.fst R X Y).comp (g.toLinearMap.comp (LinearMap.inr R X Y))
  let C : X →ₗ[R] Y := (LinearMap.snd R X Y).comp (g.toLinearMap.comp (LinearMap.inl R X Y))
  let Dd : Y →ₗ[R] Y := (LinearMap.snd R X Y).comp (g.toLinearMap.comp (LinearMap.inr R X Y))
  let A' : X →ₗ[R] X := (LinearMap.fst R X Y).comp (g.symm.toLinearMap.comp (LinearMap.inl R X Y))
  let B' : Y →ₗ[R] X := (LinearMap.fst R X Y).comp (g.symm.toLinearMap.comp (LinearMap.inr R X Y))
  let C' : X →ₗ[R] Y := (LinearMap.snd R X Y).comp (g.symm.toLinearMap.comp (LinearMap.inl R X Y))
  have hg : ∀ m n, g (m, n) = (A m + B n, C m + Dd n) := by
    intro m n
    have : (m, n) = (m, (0 : Y)) + ((0 : X), n) := by simp
    rw [this, map_add]
    rfl
  have hg' : ∀ m, g.symm (m, 0) = (A' m, C' m) := fun m => rfl
  have r1 : ∀ m, A (A' m) + B (C' m) = m := by
    intro m
    have := congrArg Prod.fst (g.apply_symm_apply (m, 0))
    rw [hg', hg] at this
    exact this
  have r2 : ∀ m, A' (A m) + B' (C m) = m := by
    intro m
    have h0 : g (m, 0) = (A m, C m) := by rw [hg]; simp
    have := congrArg Prod.fst (g.symm_apply_apply (m, 0))
    rw [h0] at this
    have e : (A m, C m) = (A m, (0 : Y)) + ((0 : X), C m) := by simp
    rw [e, map_add] at this
    exact this
  have hAsurj : Function.Surjective A := by
    intro u
    obtain ⟨m, hm⟩ := (hS (-B) C').2 u
    refine ⟨A' m, ?_⟩
    rw [← hm]
    show A (A' m) = m + (-B) (C' m)
    rw [LinearMap.neg_apply, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq (r1 m)
  have hAinj : Function.Injective A := by
    intro m1 m2 h
    apply (hS (-B') C).1
    show m1 + (-B') (C m1) = m2 + (-B') (C m2)
    have e1 : m1 + (-B') (C m1) = A' (A m1) := by
      rw [LinearMap.neg_apply, ← sub_eq_add_neg]; exact (eq_sub_of_add_eq (r2 m1)).symm
    have e2 : m2 + (-B') (C m2) = A' (A m2) := by
      rw [LinearMap.neg_apply, ← sub_eq_add_neg]; exact (eq_sub_of_add_eq (r2 m2)).symm
    rw [e1, e2, h]
  let a : X ≃ₗ[R] X := LinearEquiv.ofBijective A ⟨hAinj, hAsurj⟩
  have haA : ∀ m, a m = A m := fun m => rfl
  let x : Y →ₗ[R] X := a.symm.toLinearMap.comp B
  let y : X →ₗ[R] Y := C.comp a.symm.toLinearMap
  let b0 : Y →ₗ[R] Y := Dd - C.comp (a.symm.toLinearMap.comp B)
  let h : (X × Y) ≃ₗ[R] (X × Y) := Le (-y) * g * Ue (-x)
  have hh : ∀ m n, h (m, n) = (a m, b0 n) := by
    intro m n
    simp only [h, LinearEquiv.mul_apply, Ue_apply, Le_apply, LinearMap.neg_apply, hg]
    have e1 : A (x n) = B n := by
      show A (a.symm (B n)) = B n
      rw [← haA, LinearEquiv.apply_symm_apply]
    have e2 : a.symm (A m) = m := by rw [← haA, LinearEquiv.symm_apply_apply]
    simp only [map_add, map_neg, e1]
    refine Prod.ext ?_ ?_
    · simp only [haA]; abel
    · simp only [y, x, b0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply, map_add,
        map_neg, e1, e2]
      abel
  have hb0 : Function.Bijective b0 := by
    constructor
    · intro n1 n2 hn
      have : h (0, n1) = h (0, n2) := by rw [hh, hh, hn]
      have := congrArg Prod.snd (h.injective this)
      exact this
    · intro v
      refine ⟨(h.symm (0, v)).2, ?_⟩
      have e := h.apply_symm_apply (0, v)
      rw [show h.symm (0, v) = ((h.symm (0, v)).1, (h.symm (0, v)).2) from rfl, hh] at e
      exact congrArg Prod.snd e
  refine ⟨a, LinearEquiv.ofBijective b0 hb0, x, y, fun m n => ?_⟩
  have e1 : a (m + x n) = A m + B n := by
    show a (m + a.symm (B n)) = A m + B n
    rw [map_add, LinearEquiv.apply_symm_apply]
    rfl
  rw [e1, hg]
  refine Prod.ext rfl ?_
  show C m + Dd n = C (a.symm (A m + B n)) + (Dd n - C (a.symm (B n)))
  rw [map_add, map_add, ← haA, LinearEquiv.symm_apply_apply]
  abel

theorem isLDU_mulU {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X} {b : Y ≃ₗ[R] Y}
    {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} (h : IsLDU g a b x y) (x' : Y →ₗ[R] X) :
    IsLDU (g * Ue x') a b (x + x') y := by
  intro m n
  rw [LinearEquiv.mul_apply, Ue_apply, h]
  simp only [LinearMap.add_apply]
  congr 2 <;> abel

theorem isLDU_mulD {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X} {b : Y ≃ₗ[R] Y}
    {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} (h : IsLDU g a b x y) (a' : X ≃ₗ[R] X) (b' : Y ≃ₗ[R] Y) :
    IsLDU (g * De a' b') (a * a') (b * b') (act a'⁻¹ b'⁻¹ x) y := by
  intro m n
  rw [LinearEquiv.mul_apply, De_apply, h]
  have e : (a * a') (m + act a'⁻¹ b'⁻¹ x n) = a (a' m + x (b' n)) := by
    have e0 : act a'⁻¹ b'⁻¹ x n = a'.symm (x (b' n)) := by
      rw [act_apply]
      rfl
    rw [e0, LinearEquiv.mul_apply, map_add, LinearEquiv.apply_symm_apply]
  rw [e]
  rfl

theorem gamma_symm {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} {α : X ≃ₗ[R] X} {γ : Y ≃ₗ[R] Y}
    (hα : ∀ m, α m = m + x (y m)) (hγ : ∀ n, γ n = n + y (x n)) (n : Y) :
    γ.symm n = n - y (α.symm (x n)) := by
  rw [LinearEquiv.symm_apply_eq, hγ]
  have hv : α.symm (x n) + x (y (α.symm (x n))) = x n := by
    rw [← hα, LinearEquiv.apply_symm_apply]
  have e : x (n - y (α.symm (x n))) = α.symm (x n) := by
    rw [map_sub]
    exact sub_eq_iff_eq_add.2 hv.symm
  rw [e]
  abel

theorem isLDU_mulL {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X} {b : Y ≃ₗ[R] Y}
    {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} (h : IsLDU g a b x y) (y' : X →ₗ[R] Y)
    {α : X ≃ₗ[R] X} {γ : Y ≃ₗ[R] Y}
    (hα : ∀ m, α m = m + x (y' m)) (hγ : ∀ n, γ n = n + y' (x n)) :
    IsLDU (g * Le y') (a * α) (b * γ⁻¹) (act α⁻¹ 1 x) (y + act b (a * α) y') := by
  intro m n
  rw [LinearEquiv.mul_apply, Le_apply, h]
  have e0 : act α⁻¹ 1 x n = α.symm (x n) := rfl
  have e1 : (a * α) (m + act α⁻¹ 1 x n) = a (m + x (y' m + n)) := by
    rw [e0, LinearEquiv.mul_apply, map_add α, LinearEquiv.apply_symm_apply, hα, map_add x]
    congr 1
    abel
  rw [e1]
  refine Prod.ext rfl ?_
  have e2 : (a * α).symm (a (m + x (y' m + n))) = m + α.symm (x n) := by
    rw [LinearEquiv.symm_apply_eq, ← e0, e1]
  show y (a (m + x (y' m + n))) + b (y' m + n) =
    y (a (m + x (y' m + n))) + b (y' ((a * α).symm (a (m + x (y' m + n))))) + b (γ.symm n)
  rw [e2, gamma_symm hα hγ, add_assoc, ← map_add b]
  congr 2
  rw [map_add]
  abel

end blocks

section quot
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

/-- The class of the block coordinates in the quotient. -/
def qc (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    Abelianization (Blocks R X Y) ⧸ relations R X Y :=
  QuotientGroup.mk' (relations R X Y) (Abelianization.of (coordinates a b x y))

theorem qc_mul (a a' : X ≃ₗ[R] X) (b b' : Y ≃ₗ[R] Y) (x x' : Y →ₗ[R] X) (y y' : X →ₗ[R] Y) :
    qc a b x y * qc a' b' x' y' = qc (a * a') (b * b') (x + x') (y + y') := by
  unfold qc
  rw [← map_mul, ← map_mul]
  rfl

theorem qc_upper (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) :
    qc (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) (act a b x - x) 0 = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure (Relation.upper a b x))

theorem qc_lower (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y) :
    qc (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) 0 (act b a y - y) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure (Relation.lower a b y))

theorem qc_transfer {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} {a : X ≃ₗ[R] X} {b : Y ≃ₗ[R] Y}
    (ha : ∀ m, a m = m + x (y m)) (hb : ∀ n, b n = n + y (x n)) : qc a b⁻¹ 0 0 = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure (Relation.transfer x y a b ha hb))

theorem exists_LDU' (hS : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) :
    ∃ t : (X ≃ₗ[R] X) × (Y ≃ₗ[R] Y) × (Y →ₗ[R] X) × (X →ₗ[R] Y),
      IsLDU g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  obtain ⟨a, b, x, y, h⟩ := exists_LDU hS g
  exact ⟨(a, b, x, y), h⟩

/-- The block-coordinate map on automorphisms. -/
noncomputable def phi (hS : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) :
    Abelianization (Blocks R X Y) ⧸ relations R X Y :=
  qc (Classical.choose (exists_LDU' hS g)).1 (Classical.choose (exists_LDU' hS g)).2.1
    (Classical.choose (exists_LDU' hS g)).2.2.1 (Classical.choose (exists_LDU' hS g)).2.2.2

theorem phi_spec (hS : Separated R X Y) {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X}
    {b : Y ≃ₗ[R] Y} {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} (h : IsLDU g a b x y) :
    phi hS g = qc a b x y := by
  have ht := Classical.choose_spec (exists_LDU' hS g)
  obtain ⟨h1, h2, h3, h4⟩ := isLDU_unique ht h
  unfold phi
  rw [h1, h2, h3, h4]

theorem isLDU_U (x : Y →ₗ[R] X) : IsLDU (Ue x) 1 1 x 0 := by
  intro m n; simp

theorem isLDU_L (y : X →ₗ[R] Y) : IsLDU (Le y) 1 1 0 y := by
  intro m n; simp

theorem isLDU_D (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) : IsLDU (De a b) a b 0 0 := by
  intro m n; simp

theorem isLDU_one : IsLDU (1 : (X × Y) ≃ₗ[R] (X × Y)) 1 1 0 0 := by
  intro m n; simp

theorem phi_mulU (hS : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) (x' : Y →ₗ[R] X) :
    phi hS (g * Ue x') = phi hS g * phi hS (Ue x') := by
  obtain ⟨a, b, x, y, h⟩ := exists_LDU hS g
  rw [phi_spec hS (isLDU_mulU h x'), phi_spec hS h, phi_spec hS (isLDU_U x'), qc_mul, mul_one,
    mul_one, add_zero]

theorem phi_mulD (hS : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) (a' : X ≃ₗ[R] X)
    (b' : Y ≃ₗ[R] Y) : phi hS (g * De a' b') = phi hS g * phi hS (De a' b') := by
  obtain ⟨a, b, x, y, h⟩ := exists_LDU hS g
  rw [phi_spec hS (isLDU_mulD h a' b'), phi_spec hS h, phi_spec hS (isLDU_D a' b'), qc_mul,
    add_zero, add_zero]
  have e : qc (a * a') (b * b') (act a'⁻¹ b'⁻¹ x) y =
      qc (a * a') (b * b') x y * qc 1 1 (act a'⁻¹ b'⁻¹ x - x) 0 := by
    rw [qc_mul, mul_one, mul_one, add_zero, add_sub_cancel]
  rw [e, qc_upper, mul_one]

theorem phi_mulL (hS : Separated R X Y) (g : (X × Y) ≃ₗ[R] (X × Y)) (y' : X →ₗ[R] Y) :
    phi hS (g * Le y') = phi hS g * phi hS (Le y') := by
  obtain ⟨a, b, x, y, h⟩ := exists_LDU hS g
  let α : X ≃ₗ[R] X := LinearEquiv.ofBijective (LinearMap.id + x.comp y') (hS x y')
  let γ : Y ≃ₗ[R] Y := LinearEquiv.ofBijective (LinearMap.id + y'.comp x) (sep_symm hS y' x)
  have hα : ∀ m, α m = m + x (y' m) := fun m => rfl
  have hγ : ∀ n, γ n = n + y' (x n) := fun n => rfl
  rw [phi_spec hS (isLDU_mulL h y' hα hγ), phi_spec hS h, phi_spec hS (isLDU_L y'), qc_mul]
  have e : qc (a * α) (b * γ⁻¹) (act α⁻¹ 1 x) (y + act b (a * α) y') =
      qc (a * 1) (b * 1) (x + 0) (y + y') *
        (qc α γ⁻¹ 0 0 * (qc 1 1 (act α⁻¹ 1 x - x) 0 * qc 1 1 0 (act b (a * α) y' - y'))) := by
    rw [qc_mul, qc_mul, qc_mul]
    congr 1 <;> first | abel1 | simp
  rw [e, qc_transfer hα hγ, qc_upper, qc_lower]
  simp only [mul_one]

theorem phi_mul (hS : Separated R X Y) (g h : (X × Y) ≃ₗ[R] (X × Y)) :
    phi hS (g * h) = phi hS g * phi hS h := by
  obtain ⟨a, b, x, y, hh⟩ := exists_LDU hS h
  have e := isLDU_iff_eq.1 hh
  rw [e, ← mul_assoc, ← mul_assoc, phi_mulU, phi_mulD, phi_mulL,
    phi_spec hS (isLDU_iff_eq.2 rfl : IsLDU (Le y * De a b * Ue x) a b x y),
    phi_spec hS (isLDU_L y), phi_spec hS (isLDU_D a b), phi_spec hS (isLDU_U x),
    mul_assoc, mul_assoc, qc_mul, qc_mul]
  congr 2 <;> simp

/-- `phi` as a monoid homomorphism. -/
noncomputable def phiHom (hS : Separated R X Y) :
    ((X × Y) ≃ₗ[R] (X × Y)) →* Abelianization (Blocks R X Y) ⧸ relations R X Y where
  toFun := phi hS
  map_one' := by
    rw [phi_spec hS isLDU_one]
    rfl
  map_mul' := phi_mul hS

/-- Upper shears as a monoid hom. -/
def Uhom : Multiplicative (Y →ₗ[R] X) →* ((X × Y) ≃ₗ[R] (X × Y)) where
  toFun x := Ue (Multiplicative.toAdd x)
  map_one' := Ue_zero
  map_mul' x x' := Ue_add _ _

/-- Lower shears as a monoid hom. -/
def Lhom : Multiplicative (X →ₗ[R] Y) →* ((X × Y) ≃ₗ[R] (X × Y)) where
  toFun y := Le (Multiplicative.toAdd y)
  map_one' := Le_zero
  map_mul' y y' := Le_add _ _

/-- Diagonal automorphisms as a monoid hom. -/
def Dhom : (X ≃ₗ[R] X) × (Y ≃ₗ[R] Y) →* ((X × Y) ≃ₗ[R] (X × Y)) where
  toFun p := De p.1 p.2
  map_one' := De_one
  map_mul' p p' := De_mul _ _ _ _

/-- The map from block coordinates back to the abelianized automorphism group. -/
def psi : Blocks R X Y →* Abelianization ((X × Y) ≃ₗ[R] (X × Y)) :=
  (Abelianization.of.comp (Lhom.comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))) *
    (Abelianization.of.comp (Dhom.comp (MonoidHom.fst _ _))) *
    (Abelianization.of.comp (Uhom.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))))

theorem psi_coords (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    psi (coordinates a b x y) =
      Abelianization.of (Le y) * Abelianization.of (De a b) * Abelianization.of (Ue x) := rfl

theorem of_U_act (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) :
    Abelianization.of (Ue (act a b x)) = Abelianization.of (Ue x) := by
  have := congrArg Abelianization.of (conj_U a b x)
  rw [map_mul, map_mul, mul_comm (Abelianization.of (Ue (act a b x)))] at this
  exact (mul_left_cancel this).symm

theorem of_L_act (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (y : X →ₗ[R] Y) :
    Abelianization.of (Le (act b a y)) = Abelianization.of (Le y) := by
  have := congrArg Abelianization.of (conj_L a b y)
  rw [map_mul, map_mul, mul_comm (Abelianization.of (Le (act b a y)))] at this
  exact (mul_left_cancel this).symm

theorem psibar_rel : relations R X Y ≤ (Abelianization.lift (psi (R := R) (X := X) (Y := Y))).ker := by
  rw [relations, Subgroup.closure_le]
  intro z hz
  simp only [SetLike.mem_coe, MonoidHom.mem_ker]
  cases hz with
  | upper a b x =>
    rw [Abelianization.lift_apply_of, psi_coords, Le_zero, De_one, map_one, one_mul, one_mul,
      sub_eq_add_neg, Ue_add, map_mul, of_U_act, ← map_mul, ← Ue_add, add_neg_cancel, Ue_zero,
      map_one]
  | lower a b y =>
    rw [Abelianization.lift_apply_of, psi_coords, Ue_zero, De_one, map_one, mul_one, mul_one,
      sub_eq_add_neg, Le_add, map_mul, of_L_act, ← map_mul, ← Le_add, add_neg_cancel, Le_zero,
      map_one]
  | transfer x y a b ha hb =>
    rw [Abelianization.lift_apply_of, psi_coords, Le_zero, Ue_zero, map_one, one_mul, mul_one]
    have hl := isLDU_mulL (isLDU_U x) y ha hb
    simp only [zero_add, one_mul] at hl
    have e := congrArg Abelianization.of (isLDU_iff_eq.1 hl)
    rw [map_mul, map_mul, map_mul, of_U_act, of_L_act] at e
    have e2 : Abelianization.of (Le y) * Abelianization.of (De a b⁻¹) * Abelianization.of (Ue x) =
        Abelianization.of (De a b⁻¹) * (Abelianization.of (Ue x) * Abelianization.of (Le y)) := by
      rw [mul_comm (Abelianization.of (Ue x)), mul_comm (Abelianization.of (Le y)), ← mul_assoc]
    rw [e2] at e
    exact (mul_eq_right.1 e.symm)

/-- `psi` on the quotient. -/
def psiQ : Abelianization (Blocks R X Y) ⧸ relations R X Y →*
    Abelianization ((X × Y) ≃ₗ[R] (X × Y)) :=
  QuotientGroup.lift (relations R X Y) (Abelianization.lift psi) psibar_rel

theorem psiQ_qc (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    psiQ (qc a b x y) = Abelianization.of (Le y * De a b * Ue x) := by
  show (Abelianization.lift psi) (Abelianization.of (coordinates a b x y)) = _
  rw [Abelianization.lift_apply_of, psi_coords, map_mul, map_mul]

/-- The isomorphism. -/
noncomputable def eIso (hS : Separated R X Y) :
    Abelianization ((X × Y) ≃ₗ[R] (X × Y)) ≃* Abelianization (Blocks R X Y) ⧸ relations R X Y :=
  MonoidHom.toMulEquiv (Abelianization.lift (phiHom hS)) psiQ
    (by
      apply Abelianization.hom_ext
      refine MonoidHom.ext fun g => ?_
      obtain ⟨a, b, x, y, h⟩ := exists_LDU hS g
      simp only [MonoidHom.comp_apply, Abelianization.lift_apply_of, MonoidHom.id_apply]
      show psiQ (phi hS g) = Abelianization.of g
      rw [phi_spec hS h, psiQ_qc, ← isLDU_iff_eq.1 h])
    (by
      apply QuotientGroup.monoidHom_ext
      apply Abelianization.hom_ext
      refine MonoidHom.ext fun p => ?_
      obtain ⟨⟨a, b⟩, x, y⟩ := p
      show Abelianization.lift (phiHom hS) (psiQ (qc a b (Multiplicative.toAdd x)
        (Multiplicative.toAdd y))) = qc a b (Multiplicative.toAdd x) (Multiplicative.toAdd y)
      rw [psiQ_qc, Abelianization.lift_apply_of]
      show phi hS (Le _ * De a b * Ue _) = _
      rw [phi_spec hS (isLDU_iff_eq.2 rfl)])

theorem eIso_of (hS : Separated R X Y) {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X}
    {b : Y ≃ₗ[R] Y} {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} (h : IsLDU g a b x y) :
    eIso hS (Abelianization.of g) = qc a b x y := by
  show Abelianization.lift (phiHom hS) (Abelianization.of g) = _
  rw [Abelianization.lift_apply_of]
  exact phi_spec hS h

theorem comm_iff (hS : Separated R X Y) {g : (X × Y) ≃ₗ[R] (X × Y)} {a : X ≃ₗ[R] X}
    {b : Y ≃ₗ[R] Y} {x : Y →ₗ[R] X} {y : X →ₗ[R] Y} (h : IsLDU g a b x y) :
    g ∈ commutator ((X × Y) ≃ₗ[R] (X × Y)) ↔
      Abelianization.of (coordinates a b x y) ∈ relations R X Y := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← (eIso hS).map_eq_one_iff, eIso_of hS h]
  exact QuotientGroup.eq_one_iff _

theorem partD (hS : Separated R X Y) :
    ∃ e : Abelianization ((X × Y) ≃ₗ[R] (X × Y)) ≃*
        Abelianization (Blocks R X Y) ⧸ relations R X Y,
      ∀ g : (X × Y) ≃ₗ[R] (X × Y),
        ∃ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y),
          (∀ m n, g (m, n) = (a (m + x n), y (a (m + x n)) + b n)) ∧
          e (Abelianization.of g) =
            QuotientGroup.mk' (relations R X Y) (Abelianization.of (coordinates a b x y)) ∧
          (g ∈ commutator ((X × Y) ≃ₗ[R] (X × Y)) ↔
            Abelianization.of (coordinates a b x y) ∈ relations R X Y) := by
  refine ⟨eIso hS, fun g => ?_⟩
  obtain ⟨a, b, x, y, h⟩ := exists_LDU hS g
  exact ⟨a, b, x, y, h, eIso_of hS h, comm_iff hS h⟩

/-- Projection to the upper coordinate modulo differences. -/
def chi0 : Blocks R X Y →* Multiplicative ((Y →ₗ[R] X) ⧸ differences R X Y) :=
  (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (differences R X Y))).comp
    ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))

theorem chi_rel : relations R X Y ≤ (Abelianization.lift (chi0 (R := R) (X := X) (Y := Y))).ker := by
  rw [relations, Subgroup.closure_le]
  intro z hz
  simp only [SetLike.mem_coe, MonoidHom.mem_ker]
  cases hz with
  | upper a b x =>
    rw [Abelianization.lift_apply_of]
    show Multiplicative.ofAdd (QuotientAddGroup.mk' (differences R X Y) (act a b x - x)) = 1
    have e : QuotientAddGroup.mk' (differences R X Y) (act a b x - x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
        (show act a b x - x ∈ {z | ∃ (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X),
          z = act a b x - x} from ⟨a, b, x, rfl⟩))
    rw [e]
    rfl
  | lower a b y =>
    rw [Abelianization.lift_apply_of]
    show Multiplicative.ofAdd (QuotientAddGroup.mk' (differences R X Y) 0) = 1
    rw [map_zero]
    rfl
  | transfer x y a b ha hb =>
    rw [Abelianization.lift_apply_of]
    show Multiplicative.ofAdd (QuotientAddGroup.mk' (differences R X Y) 0) = 1
    rw [map_zero]
    rfl

theorem coords_mul (a a' : X ≃ₗ[R] X) (b b' : Y ≃ₗ[R] Y) (x x' : Y →ₗ[R] X) (y y' : X →ₗ[R] Y) :
    coordinates a b x y * coordinates a' b' x' y' =
      coordinates (a * a') (b * b') (x + x') (y + y') := rfl

theorem coords_inv (a : X ≃ₗ[R] X) (b : Y ≃ₗ[R] Y) (x : Y →ₗ[R] X) (y : X →ₗ[R] Y) :
    (coordinates a b x y)⁻¹ = coordinates a⁻¹ b⁻¹ (-x) (-y) := rfl

theorem diff_mem {x : Y →ₗ[R] X} (hx : x ∈ differences R X Y) :
    Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) x 0) ∈ relations R X Y := by
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, b, x0, rfl⟩ := hz
    exact Subgroup.subset_closure (Relation.upper a b x0)
  | zero => exact (relations R X Y).one_mem
  | add u v _ _ hu hv =>
    have e : Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) (u + v) 0) =
        Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) u 0) *
          Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) v 0) := by
      rw [← map_mul, coords_mul, mul_one, mul_one, add_zero]
    rw [e]
    exact (relations R X Y).mul_mem hu hv
  | neg u _ hu =>
    have e : Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) (-u) 0) =
        (Abelianization.of (coordinates (1 : X ≃ₗ[R] X) (1 : Y ≃ₗ[R] Y) u 0))⁻¹ := by
      rw [← map_inv, coords_inv, inv_one, inv_one, neg_zero]
    rw [e]
    exact (relations R X Y).inv_mem hu

theorem partB (hS : Separated R X Y) (x : Y →ₗ[R] X) (g : (X × Y) ≃ₗ[R] (X × Y))
    (hg : ∀ m n, g (m, n) = (m + x n, n)) :
    g ∈ commutator ((X × Y) ≃ₗ[R] (X × Y)) ↔ x ∈ differences R X Y := by
  have h : IsLDU g 1 1 x 0 := by
    intro m n; rw [hg]; simp
  rw [comm_iff hS h]
  constructor
  · intro hmem
    have := chi_rel hmem
    rw [MonoidHom.mem_ker, Abelianization.lift_apply_of] at this
    have h2 : QuotientAddGroup.mk' (differences R X Y) x = 0 := this
    exact (QuotientAddGroup.eq_zero_iff _).1 h2
  · exact diff_mem

end quot

end OMA.W3019

theorem OMA.W3019.aux.{u1, u2, u3, u4, u5, u6, u7} :
    type_of% @OMA.S_mo_154628.main.{u1, u2, u3, u4, u5, u6, u7} :=
  fun _ _ _ _ _ _ _ _ =>
    ⟨fun ι κ _ _ M N _ _ _ _ _ _ h => OMA.W3019.partA ι κ M N h,
      fun hS x g hg => OMA.W3019.partB hS x g hg,
      fun hloc hne => OMA.W3019.partC hloc hne,
      fun hS => OMA.W3019.partD hS⟩

theorem OMA.solution : type_of% @OMA.S_mo_154628.main := OMA.W3019.aux

