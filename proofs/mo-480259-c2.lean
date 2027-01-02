import OMAStatements.S_mo_480259_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Monoidal.Category

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open OMA.S_mo_480259_c2

theorem OMA.solution : type_of% @OMA.S_mo_480259_c2.main := by
  intro D _ _ _ _
  have tc (n : ℕ) (i : Fin n) : trunc D n ≫ coeff D i = coeff D i.val :=
    Pi.lift_π (f := fun _ : Fin n => 𝟙_ D) _ _
  have dc (n : ℕ) (i : Fin n) : dropLast D n ≫ coeff D i = coeff D i.castSucc :=
    Pi.lift_π (f := fun _ : Fin n => 𝟙_ D) _ _
  have detect {X : D} (u v : X ⟶ Series D ℕ) (h : ∀ n, u ≫ trunc D n = v ≫ trunc D n) :
      u = v := by
    apply Pi.hom_ext (f := fun _ : ℕ => 𝟙_ D)
    intro j
    have hj := congrArg (fun f => f ≫ coeff D (Fin.last j)) (h (j+1))
    simpa only [Category.assoc, tc, Fin.val_last] using hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    apply Pi.hom_ext (f := fun _ : Fin n => 𝟙_ D)
    intro i
    change (_ ≫ _) ≫ coeff D i = _ ≫ coeff D i
    rw [Category.assoc, dc, tc, tc]
    rfl
  · intro X x hx
    let p : ℕ → (X ⟶ 𝟙_ D) := fun j => x (j+1) ≫ coeff D (Fin.last j)
    have hp (n : ℕ) (i : Fin n) : p i.val = x n ≫ coeff D i := by
      induction n with
      | zero => exact Fin.elim0 i
      | succ n ih =>
        by_cases h : i.val < n
        · let j : Fin n := ⟨i.val,h⟩
          have e : j.castSucc = i := Fin.ext rfl
          have H := ih j
          rw [← hx n, Category.assoc, dc, e] at H
          exact H
        · have e : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [e]
          rfl
    let f := Pi.lift (f := fun _ : ℕ => 𝟙_ D) p
    have hf (n : ℕ) : f ≫ trunc D n = x n := by
      apply Pi.hom_ext (f := fun _ : Fin n => 𝟙_ D)
      intro i
      change (f ≫ _) ≫ coeff D i = _ ≫ coeff D i
      rw [Category.assoc, tc]
      exact (Pi.lift_π (f := fun _ : ℕ => 𝟙_ D) p _).trans (hp n i)
    exact ⟨f, hf, fun g hg => detect g f fun n => (hg n).trans (hf n).symm⟩
  · intro X b
    let s (n : ℕ) : Series D (Fin n) ⟶ Series D (Fin (n+1)) :=
      Pi.lift (f := fun _ : Fin (n+1) => 𝟙_ D) fun i =>
        if h : i.val < n then coeff D (⟨i.val,h⟩ : Fin n) else 0
    have hs (n : ℕ) : s n ≫ dropLast D n = 𝟙 _ := by
      apply Pi.hom_ext (f := fun _ : Fin n => 𝟙_ D)
      intro i
      change (_ ≫ _) ≫ coeff D i = 𝟙 _ ≫ coeff D i
      rw [Category.assoc, dc, Category.id_comp]
      simp only [s, coeff, Pi.lift_π, Fin.val_castSucc, dif_pos i.isLt]
    let x : ∀ n, X ⟶ Series D (Fin n) :=
      Nat.rec (motive := fun n => X ⟶ Series D (Fin n)) 0 fun n f => (f - b n) ≫ s n
    refine ⟨x, fun n => ?_⟩
    change x n - ((x n - b n) ≫ s n) ≫ dropLast D n = b n
    rw [Category.assoc, hs, Category.comp_id, sub_sub_cancel]
  · let m := Pi.lift (f := fun _ : ℕ => 𝟙_ D) (convolution D (coeff D))
    have hm (j : ℕ) : m ≫ coeff D j = convolution D (coeff D) j :=
      Pi.lift_π (f := fun _ : ℕ => 𝟙_ D) _ _
    have he (n : ℕ) : m ≫ trunc D n = (trunc D n ⊗ₘ trunc D n) ≫ truncMul D n := by
      apply Pi.hom_ext (f := fun _ : Fin n => 𝟙_ D)
      intro j
      change (_ ≫ _) ≫ coeff D j = (_ ≫ _) ≫ coeff D j
      rw [Category.assoc, tc, hm, Category.assoc]
      simp only [truncMul, coeff, Pi.lift_π, convolution, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h₁ : i < n := by omega
      have h₂ : j.val - i < n := by omega
      rw [dif_pos h₁, dif_pos h₂, tensorHom_comp_tensorHom_assoc]
      simp only [trunc, coeff, Pi.lift_π]
    exact ⟨m, hm, he, fun u hu => detect u m fun n => (hu n).trans (he n).symm⟩
