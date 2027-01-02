import OMAStatements.S_mo_431086_c2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

open OMA.S_mo_431086_c2 CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Loop431086

private lemma gen {I : Type} (i : I) : Prim (FreeAlgebra.ι ℚ i) :=
  FreeAlgebra.lift_ι_apply _ _

private lemma bracket {I : Type} {x y : T I} (hx : Prim x) (hy : Prim y) :
    Prim (x*y-y*x) := by
  unfold Prim at *
  simp only [map_sub, map_mul, hx, hy, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

private lemma nonzero {I : Type} {i j : I} (h : i ≠ j) (n : ℕ) :
    series i j n ≠ 0 := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![1,0;0,0]
  let B : Matrix (Fin 2) (Fin 2) ℚ := !![0,1;0,0]
  let g := FreeAlgebra.lift ℚ (fun z : I => if z = i then A else B)
  have gi : g (FreeAlgebra.ι ℚ i) = A := by simp [g]
  have gj : g (FreeAlgebra.ι ℚ j) = B := by simp [g,h.symm]
  have image : g (series i j n) = B := by
    induction n with
    | zero => exact gj
    | succ n ih =>
      rw [series, map_sub, map_mul, map_mul, gi, ih]
      ext x y
      fin_cases x <;> fin_cases y <;> simp [A,B,Matrix.mul_apply,Fin.sum_univ_two]
  intro e
  rw [e, map_zero] at image
  have := congrArg (fun M => M 0 1) image
  simp [B] at this

end Loop431086
open Loop431086

theorem OMA.solution : type_of% @OMA.S_mo_431086_c2.main := by
  constructor
  · intro C _ _ A B D _ op hx hy hn X x y
    have h : op (A ⊞ B) biprod.inl biprod.inr = 0 := by
      apply biprod.hom_ext
      · rw [hn]
        simp [hx]
      · rw [hn]
        simp [hy]
    have e := hn _ _ (biprod.desc x y) biprod.inl biprod.inr
    simpa [h] using e.symm
  · intro I i j h
    have steps (n : ℕ) : Prim (series i j n) := by
      induction n with
      | zero => exact gen j
      | succ n ih => exact bracket (gen i) ih
    refine ⟨fun n => ⟨steps n, nonzero h n⟩, ?_⟩
    intro V _ f hf inj
    have e := inj ((hf _ _ (gen i) (gen j) (bracket (gen i) (gen j))).trans
      (hf _ _ (gen i) (gen i) (bracket (gen i) (gen i))).symm)
    apply nonzero h 1
    simpa only [series,sub_self] using congrArg Subtype.val e
