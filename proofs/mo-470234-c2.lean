import OMAStatements.S_mo_470234_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_470234_c2 Polynomial

namespace ConstantCurve

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

private lemma countRoots {T : Type} [DecidableEq K] (s : Finset T) (w : T → K) (q : K) :
    rootMultiplicity q (∏ t ∈ s, (X - C (w t))) = ∑ t ∈ s, if q = w t then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s h ih =>
    have hn : ∏ r ∈ s, (X - C (w r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
    rw [Finset.prod_insert h,Finset.sum_insert h,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),rootMultiplicity_X_sub_C,ih]

private lemma rank [DecidableEq K] (a : I → K) (b : J → K) :
    Module.finrank K (intertwiners a b) =
      ∑ p : I × J, if a p.1 = b p.2 then 1 else 0 := by
  let good (p : I × J) := a p.1 = b p.2
  let : DecidablePred good := fun p => inferInstanceAs (Decidable (a p.1 = b p.2))
  let L : intertwiners a b →ₗ[K] ({p // good p} → K) := {
    toFun := fun x p => x.val p.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have vanish (x : intertwiners a b) (p) (hp : ¬good p) : x.val p = 0 := by
    have h : (a p.1 - b p.2) * x.val p = 0 := by rw [sub_mul,x.property p,sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp)
  have inj : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    funext p
    by_cases hp : good p
    · exact congrFun h ⟨p,hp⟩
    · exact (vanish x p hp).trans (vanish y p hp).symm
  have surj : Function.Surjective L := by
    intro f
    let x (p : I × J) := if hp : good p then f ⟨p,hp⟩ else 0
    have hx : x ∈ intertwiners a b := by
      intro p
      by_cases hp : good p
      · rw [show a p.1 = b p.2 from hp]
      · simp [x,hp]
    refine ⟨⟨x,hx⟩,?_⟩
    funext p
    change x p.val = f p
    simp [x,p.property]
  rw [(LinearEquiv.ofBijective L ⟨inj,surj⟩).finrank_eq,Module.finrank_pi,
    Fintype.card_subtype,Finset.card_filter]

end ConstantCurve

open ConstantCurve

theorem OMA.solution : type_of% @OMA.S_mo_470234_c2.main := by
  intro K I J _ _ _ q a b σ hq ha hb
  classical
  have hn : num a b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hd : (den q a).eval q ≠ 0 := by
    rw [den,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_X,eval_C]
    refine mul_ne_zero (sub_ne_zero.mpr (ha i).1.symm) (sub_ne_zero.mpr ?_)
    intro h
    exact (ha i).2 (mul_left_cancel₀ hq (h.symm.trans (mul_one q).symm))
  refine ⟨hn,hd,?_⟩
  have h0 : rootMultiplicity q (den q a) = 0 := rootMultiplicity_eq_zero hd
  rw [h0,Nat.cast_zero,sub_zero]
  apply congrArg (fun n : ℕ => (n : ℤ))
  rw [num,countRoots,rank]
  apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl I) σ)
  rintro ⟨i,j⟩
  have nz : b j ≠ 0 := right_ne_zero_of_mul (by rw [hb j]; exact hq : b (σ j) * b j ≠ 0)
  change (if q = a i * b j then 1 else 0) = if a i = b (σ j) then 1 else 0
  rw [← hb j,mul_left_inj' nz,eq_comm (a := b (σ j))]
