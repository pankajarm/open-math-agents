import OMAStatements.S_mo_456677_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Pi

open OMA.S_mo_456677_c2

namespace IrisComparison

private theorem transfer (M E : Coh) (c : ∀ A, M.obj A →+ E.obj A)
    (nat : ∀ (A B : Ab.{0}) (f : A →+ B) (x : M.obj A),
      c B (M.map A B f x) = E.map A B f (c A x))
    (A B : Ab.{0}) (n : ℕ) (e : A ≃+ (Fin n → B))
    (h : Function.Bijective (c B)) : Function.Bijective (c A) := by
  let pr : Fin n → (A →+ B) := fun i =>
    { toFun := fun x => e x i
      map_zero' := by simp
      map_add' := by intro x y; simp }
  let inc : Fin n → (B →+ A) := fun i =>
    e.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun _ : Fin n => B) i)
  have total : (∑ i, (inc i).comp (pr i)) = AddMonoidHom.id A := by
    apply AddMonoidHom.ext
    intro x
    apply e.injective
    rw [AddMonoidHom.finsetSum_apply, map_sum]
    funext j
    simp [inc, pr, Finset.sum_apply, Pi.single_apply]
  have expand (F : Coh) (x : F.obj A) :
      (∑ i, F.map B A (inc i) (F.map A B (pr i) x)) = x := by
    have eq := congrArg (F.map A A) total
    rw [map_sum, F.unit] at eq
    simpa only [AddMonoidHom.finsetSum_apply, F.comp, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply] using DFunLike.congr_fun eq x
  constructor
  · intro x y hxy
    calc
      x = _ := (expand M x).symm
      _ = ∑ i, M.map B A (inc i) (M.map A B (pr i) y) := by
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg (M.map B A (inc i))
        apply h.1
        rw [nat, nat, hxy]
      _ = y := expand M y
  · intro y
    have pre (i : Fin n) := h.2 (E.map A B (pr i) y)
    refine ⟨∑ i, M.map B A (inc i) (Classical.choose (pre i)), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) (expand E y)
    intro i _
    rw [nat, Classical.choose_spec (pre i)]

end IrisComparison

theorem OMA.solution : type_of% @OMA.S_mo_456677_c2.main := by
  intro M E c nat p hp h K _ _ _
  exact IrisComparison.transfer M E c nat (AddCommGrpCat.of K)
    (AddCommGrpCat.of (ZMod p)) _ (Module.finBasis (ZMod p) K).equivFun.toAddEquiv h
