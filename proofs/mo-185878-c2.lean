import OMAStatements.S_mo_185878_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

open OMA.S_mo_185878_c2

private theorem primitive (v : ℤ → ℂ) : ∃ f : ℤ → ℂ, ∀ i, v i = f (i+1) - f i := by
  let f := fun i : ℤ => Int.inductionOn' (motive := fun _ => ℂ) i 0 0
    (fun j _ u => u + v j) (fun j _ u => u - v (j-1))
  refine ⟨f, ?_⟩
  intro i
  by_cases h : 0 ≤ i
  · have e : f (i+1) = f i + v i := Int.inductionOn'_add_one h
    rw [e]
    ring
  · have e : f ((i+1)-1) = f (i+1) - v ((i+1)-1) :=
      Int.inductionOn'_sub_one (show i+1 ≤ 0 by omega)
    simp only [add_sub_cancel_right] at e
    rw [e]
    ring

private theorem constB {m : Nat} {x : Co m} (h : closed x) (i : ℤ) :
    x.2.1 i = x.2.1 0 := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => rfl
  | succ k _ ih => exact (h k).trans ih
  | pred k _ ih =>
    have e := h (k-1)
    rw [sub_add_cancel] at e
    exact e.symm.trans ih

private theorem compareH {m : Nat} (x y : Co m) (hx : closed x) (hy : closed y) :
    sameClass x y ↔ x.2.1 0 = y.2.1 0 ∧ x.2.2 = y.2.2 := by
  constructor
  · rintro ⟨e,h,_⟩
    exact ⟨congrFun e _,h⟩
  · rintro ⟨e,h⟩
    refine ⟨?_,h,primitive (fun i => x.1 i - y.1 i)⟩
    funext i
    rw [constB hx i,constB hy i,e]

private noncomputable def spike (k : ℤ) (i : ℤ) : ℂ :=
  if i = k then 1 else 0

private theorem separate (L : List (ℤ → ℂ)) (b : ℤ) :
    ∃ F : (ℤ → ℂ) → ℂ, F 0 = 0 ∧
      (∀ (a : ℂ) (x y : ℤ → ℂ), F (a • x + y) = a * F x + F y) ∧
      (∀ x ∈ L, F x = 0) ∧ (∀ k < b, F (spike k) = 0) ∧
      ∃ k, F (spike k) ≠ 0 := by
  induction L generalizing b with
  | nil =>
    refine ⟨fun x => x b,rfl,fun _ _ _ => rfl,by simp,?_,b,by simp [spike]⟩
    intro k hk
    simp [spike,ne_of_gt hk]
  | cons x L ih =>
    obtain ⟨F,f0,fl,fa,fb,k,fk⟩ := ih b
    obtain ⟨G,g0,gl,ga,gb,j,gj⟩ := ih (max b (k+1))
    have low (i : ℤ) (hi : i < b) := gb i (by omega)
    by_cases e : G x = 0
    · exact ⟨G,g0,gl,by simpa using And.intro e ga,low,j,gj⟩
    refine ⟨fun z => G x * F z - F x * G z,?_,?_,?_,?_,k,?_⟩
    · simp [f0,g0]
    · intro a v w
      dsimp only
      rw [fl,gl]
      ring
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · ring
      · simp [fa y hm,ga y hm]
    · intro i hi
      simp [fb i hi,low i hi]
    · dsimp only
      rw [gb k (by omega),mul_zero,sub_zero]
      exact mul_ne_zero e fk

theorem OMA.solution : type_of% @OMA.S_mo_185878_c2.main := by
  intro m
  refine ⟨fun x y => compareH x y,?_⟩
  constructor
  · rintro ⟨L,_,gen⟩
    by_cases h : m = 0
    · exact h
    let j : Fin (2*m) := ⟨0,by omega⟩
    let proj := fun x : Co m => fun i : ℤ => x.2.2 i j
    obtain ⟨F,f0,fl,fa,_,k,fk⟩ := separate (L.map proj) 0
    have vanish (y : Co m) (hy : Span L y) : F (proj y) = 0 := by
      induction hy with
      | zero => exact f0
      | @step a x y hx _ ih =>
        change F (a • proj x + proj y) = 0
        rw [fl,fa (proj x) (List.mem_map_of_mem hx),ih,mul_zero,add_zero]
    let z : Co m := (0,0,fun i _ => spike k i)
    obtain ⟨y,hy,_,ey,_⟩ := gen z (fun _ => rfl)
    have e : spike k = proj y := funext fun i =>
      congrFun (congrFun ey i) j
    exact (fk (e.symm ▸ vanish y hy)).elim
  · intro h
    subst m
    let u : Co 0 := (0,fun _ => 1,0)
    refine ⟨[u],?_,?_⟩
    · intro x hx
      have e : x = u := List.mem_singleton.mp hx
      subst x
      exact fun _ => rfl
    · intro x hx
      let a := x.2.1 0
      refine ⟨a • u + 0,Span.step a (by simp) Span.zero,?_⟩
      apply (compareH x _ hx (fun _ => rfl)).mpr
      refine ⟨?_,?_⟩
      · simp [a,u]
      · funext i j
        exact Fin.elim0 j
