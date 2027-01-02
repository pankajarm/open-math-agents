import OMAStatements.S_mo_308881_c2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_308881_c2
noncomputable section

variable (L : Type) [Ring L] [Algebra ℚ L]

private def upper : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) L) where
  carrier := {m | m 1 0 = 0}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' := by
    intro x y (hx : x 1 0 = 0) (hy : y 1 0 = 0)
    change x 1 0 + y 1 0 = 0
    rw [hx, hy, zero_add]
  mul_mem' := by
    intro x y (hx : x 1 0 = 0) (hy : y 1 0 = 0)
    change (x * y) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, zero_mul, mul_zero, zero_add]
  algebraMap_mem' := by intro _; rfl

variable {L}

private def diag (i : Fin 2) : upper L →ₐ[ℚ] L where
  toFun x := x.val i i
  map_one' := Matrix.one_apply_eq i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.val * y.val) i i = x.val i i * y.val i i
    have hx : x.val 1 0 = 0 := x.property
    have hy : y.val 1 0 = 0 := y.property
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  commutes' r := by
    change algebraMap ℚ (Matrix (Fin 2) (Fin 2) L) r i i = algebraMap ℚ L r
    simp [Matrix.algebraMap_matrix_apply]

private def off : upper L →ₗ[ℚ] L where
  toFun x := x.val 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma off_mul (x y : upper L) :
    off (x*y) = diag 0 x * off y + off x * diag 1 y := by
  change (x.val*y.val) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

private def mat (a b c : L) : upper L := ⟨!![a, b; 0, c], rfl⟩

private lemma tri_inv (x y : Lˣ) (b : L) : IsUnit (mat x.val b y.val) := by
  let w := -(x.inv * b * y.inv)
  have hx : x.val * w + b * y.inv = 0 := by
    rw [show w = -(x.inv * b * y.inv) from rfl, mul_neg, ← mul_assoc, ← mul_assoc,
      x.val_inv, one_mul, neg_add_cancel]
  have hy : x.inv * b + w * y.val = 0 := by
    rw [show w = -(x.inv * b * y.inv) from rfl, neg_mul, mul_assoc, y.inv_val, mul_one,
      add_neg_cancel]
  refine ⟨⟨mat x.val b y.val, mat x.inv w y.inv, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    change !![x.val,b; (0 : L),y.val] * !![x.inv,w; 0,y.inv] =
      (1 : Matrix (Fin 2) (Fin 2) L)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact hx
  · apply Subtype.ext
    change !![x.inv,w; (0 : L),y.inv] * !![x.val,b; 0,y.val] =
      (1 : Matrix (Fin 2) (Fin 2) L)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact hy

private lemma unit_of_diag (x : upper L) (h : IsUnit (diag 0 x)) (k : IsUnit (diag 1 x)) :
    IsUnit x := by
  have he : mat h.unit.val (off x) k.unit.val = x := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (show x.val 1 0 = 0 from x.property).symm
    · rfl
  exact he ▸ tri_inv h.unit k.unit (off x)

variable {n : ℕ}

private lemma byGen (f g : GroupRing n →ₐ[ℚ] L)
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  apply (MonoidAlgebra.lift ℚ L (FreeGroup (Fin n))).symm.injective
  exact FreeGroup.ext_hom _ _ h

private lemma eps_gen (i : Fin n) : epsilon n (gen i) = 1 := by
  unfold gen epsilon
  rw [MonoidAlgebra.lift_of]
  rfl

private lemma fox (f : GroupRing n →ₐ[ℚ] L) (hf : Cohn f)
    (e : L →ₐ[ℚ] ℚ) (he : e.comp f = epsilon n) (j : Fin n) :
    ∃ D : L →ₗ[ℚ] L, (∀ i, D (f (gen i)) = if i = j then 1 else 0) ∧
      (∀ a b, D (a*b) = a * D b + D a * algebraMap ℚ L (e b)) ∧
      D 1 = 0 := by
  let M (i : Fin n) := mat (f (gen i)) (if i = j then 1 else 0) 1
  have hM (i : Fin n) : IsUnit (M i) :=
    unit_of_diag (M i) (hf.1 _ (by rw [eps_gen]; exact one_ne_zero)) isUnit_one
  let rep : GroupRing n →ₐ[ℚ] upper L :=
    MonoidAlgebra.lift ℚ (upper L) _ ((Units.coeHom (upper L)).comp
      (FreeGroup.lift fun i : Fin n => (hM i).unit))
  have gen_rep (i : Fin n) : rep (gen i) = M i := by
    dsimp only [rep, gen]
    rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  let q := Algebra.ofId ℚ L
  have first : (diag 0).comp rep = f := by
    apply byGen
    intro i
    rw [AlgHom.comp_apply, gen_rep]
    rfl
  have second : (diag 1).comp rep = q.comp (epsilon n) := by
    apply byGen
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, gen_rep, eps_gen, map_one]
    rfl

  have liftable : Inverts rep := by
    intro s hs
    apply unit_of_diag
    · rw [← AlgHom.comp_apply, first]
      exact hf.1 s hs
    · rw [← AlgHom.comp_apply, second, AlgHom.comp_apply]
      exact (isUnit_iff_ne_zero.mpr hs).map q
  obtain ⟨P,hP,_⟩ := hf.2 (upper L) rep liftable
  have d0 : (diag 0).comp P = AlgHom.id ℚ L := by
    apply (hf.2 L f hf.1).unique
    · rw [AlgHom.comp_assoc, hP, first]
    · rfl
  have d1 : (diag 1).comp P = q.comp e := by
    apply (hf.2 L (q.comp (epsilon n))
      (fun s hs => (isUnit_iff_ne_zero.mpr hs).map q)).unique
    · rw [AlgHom.comp_assoc, hP, second]
    · rw [AlgHom.comp_assoc, he]
  refine ⟨off.comp P.toLinearMap, ?_, ?_, ?_⟩
  · intro i
    change off (P (f (gen i))) = _
    rw [← AlgHom.comp_apply, hP, gen_rep]
    rfl
  · intro a b
    change off (P (a*b)) = _
    rw [map_mul, off_mul, ← AlgHom.comp_apply, d0]
    rw [← AlgHom.comp_apply (diag 1), d1]
    rfl
  · change off (P 1) = 0
    rw [map_one]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_308881_c2.main := by
  intro n L _ _ f hf
  obtain ⟨e, he, _⟩ := hf.2 ℚ (epsilon n) (fun _ hs => isUnit_iff_ne_zero.mpr hs)
  choose D hD using fox f hf e he
  have split (a : Fin n → L) (j : Fin n) : D j (differential f a) = a j := by
    have one (i : Fin n) : D j (a i * (f (gen i) - 1)) = if i = j then a i else 0 := by
      have h : e (f (gen i)) = 1 := (DFunLike.congr_fun he _).trans (eps_gen i)
      rw [(hD j).2.1, map_sub, map_sub, (hD j).2.2, (hD j).1, h, map_one]
      simp
    rw [differential, map_sum]
    simp only [one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨?_, e, D, he, fun i j => (hD j).1 i, fun j => (hD j).2.1, split⟩
  intro a b h
  funext j
  rw [← split a j, ← split b j, h]

end

