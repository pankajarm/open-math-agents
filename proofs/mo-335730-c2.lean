import OMAStatements.S_mo_335730_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_335730_c2

private theorem reflSpace {F A : Type} [Field F] [Fintype A] :
    Function.Bijective (ev (K := F) (I := A)) := by
  classical
  let coord : A → Forms F A := fun i => {
    toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let basis : A → V F A := fun i j => if i = j then 1 else 0
  have ex (x : V F A) : x = ∑ i, x i • basis i := by
    funext j
    simp [Finset.sum_apply,basis]
  have dual (b : Forms F A) : b = ∑ i, b (basis i) • coord i := by
    apply LinearMap.ext
    intro x
    change b x = ev x (∑ i, b (basis i) • coord i)
    conv => lhs; rw [ex x,map_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    exact mul_comm _ _
  constructor
  · intro x y h
    funext i
    exact DFunLike.congr_fun h (coord i)
  intro t
  let x := fun i => t (coord i)
  refine ⟨x,?_⟩
  apply LinearMap.ext
  intro b
  rw [dual b,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_335730_c2.main := by
  intro F A _ _ d square
  have h (a b : Forms F A) : compatible d a b ↔ a = b.comp d := by
    constructor
    · intro hab
      exact LinearMap.ext (fun x => (congrArg Prod.snd (hab x)).symm)
    rintro rfl x
    simp [square]
  refine ⟨h,?_,reflSpace,fun _ => rfl,?_⟩
  · intro a b hab
    have e := (h a b).mp hab
    refine ⟨(h _ _).mpr ?_,e⟩
    rw [e]
    apply LinearMap.ext
    intro x
    simp [square]
  intro B _ e _
  refine ⟨fun f x => rfl,?_⟩
  intro T ht
  let iso : V F B ≃ₗ[F] Twice F B := LinearEquiv.ofBijective ev reflSpace
  let f : V F A →ₗ[F] V F B := iso.symm.toLinearMap.comp (T.comp ev)
  have action (x : V F A) : ev (f x) = T (ev x) := iso.apply_symm_apply _
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x
    apply iso.injective
    change ev (f (d x)) = push e (ev (f x))
    rw [action,action]
    exact ht (ev x)
  · intro t
    obtain ⟨x,rfl⟩ := (reflSpace (F := F) (A := A)).2 t
    exact action x
  · intro g hg
    apply LinearMap.ext
    intro x
    apply iso.injective
    exact (hg.2 (ev x)).trans (action x).symm
