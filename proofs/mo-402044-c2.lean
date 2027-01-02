import OMAStatements.S_mo_402044_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
open OMA.S_mo_402044_c2
open Finset hiding attach

variable {A B C M N : Type} [AddCommMonoid M] [AddCommMonoid N]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

private lemma wedge (f : A → Option B) (u : A ⊕ C → M) (v : B → M) :
    push (attach f) u = push inc v ↔
      push f (fun a => u (.inl a)) = v ∧ ∀ c, u (.inr c) = 0 := by
  have l (b : B) : push (attach f) u (.inl b) = push f (fun a => u (.inl a)) b := by
    simp only [push,Fintype.sum_sum_type,attach]
    simp only [reduceCtorEq,Option.some.injEq,ite_false,sum_const_zero,add_zero]
    apply sum_congr rfl
    intro a _
    rcases Option.eq_none_or_eq_some (f a) with h | ⟨b',h⟩ <;> simp [h]
  have r (c : C) : push (attach f) u (.inr c) = u (.inr c) := by
    have ne (a : A) : (f a).map (Sum.inl : B → B ⊕ C) ≠ some (.inr c) := by
      cases f a <;> simp
    simp [push,Fintype.sum_sum_type,attach,ne]
  constructor
  · intro h
    exact ⟨funext fun b => by simpa [push,inc] using (l b).symm.trans (congrFun h (.inl b)),
      fun c => by simpa [push,inc] using (r c).symm.trans (congrFun h (.inr c))⟩
  · rintro ⟨h,k⟩
    funext i
    cases i with
    | inl b => rw [l,h]; simp [push,inc]
    | inr c => rw [r,k]; simp [push,inc]

omit [Fintype C] in
private lemma restrictInc (x : A → M) (a : A) :
    push (inc (C := C)) x (.inl a) = x a := by simp [push,inc]

private lemma naturalLabels
    (T : ∀ (A : Type) [Fintype A] [DecidableEq A], (A → M) → A → N) (h : Natural T) :
    ∃! k : M →+ N, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (x : A → M) (a : A), T A x a = k (x a) := by
  let p := fun m => T Unit (fun _ => m) ()
  have ev (A : Type) [Fintype A] [DecidableEq A] (x : A → M) (a : A) :
      T A x a = p (x a) := by
    let f := fun b => if b = a then some () else none
    have e (z : A → M) : push f z = fun _ => z a := by
      funext b
      cases b
      simp [push,f]
    have g := h A Unit f x
    rw [e] at g
    simpa [p,push,f] using (congrFun g ()).symm
  have p0 : p 0 = 0 := by
    have g := h Unit Unit (fun _ => none) (fun _ => 0)
    rw [show push (fun _ => none : Unit → Option Unit) (fun _ => (0:M)) = (fun _ => 0) by funext i; simp [push]] at g
    simpa [push,p] using congrFun g ()
  have pa (m n : M) : p (m+n) = p m + p n := by
    let x := fun b : Bool => if b then m else n
    have g := congrFun (h Bool Unit (fun _ => some ()) x) ()
    rw [ev] at g
    simpa [push,Fintype.sum_bool,ev,x,add_comm] using g
  let k : M →+ N := ⟨⟨p,p0⟩,pa⟩
  refine ⟨k,ev,?_⟩
  intro k' hk'
  exact AddMonoidHom.ext fun m => (hk' Unit (fun _ => m) ()).symm

theorem OMA.solution : type_of% @OMA.S_mo_402044_c2.main := by
  intro M _
  refine ⟨?_,?_,?_,?_⟩
  · intro A B C _ _ _ _ _ f g x
    refine ⟨by funext a; simp [push],?_⟩
    funext c
    unfold push
    simp_rw [ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rcases Option.eq_none_or_eq_some (f a) with h | ⟨b,h⟩
    · simp [h]
    · rw [sum_eq_single b]
      · simp [h]
      · intro d _ hd
        simp [h,Ne.symm hd]
      · simp
  · intro A B C _ _ _ _ _ _ f u v
    rw [wedge]
    constructor
    · rintro ⟨h,k⟩
      refine ⟨fun a => u (.inl a),⟨?_,h⟩,?_⟩
      · funext i
        cases i with
        | inl a => exact restrictInc _ a
        | inr c => simp [push,inc,k]
      · intro x hx
        funext a
        exact (restrictInc x a).symm.trans (congrFun hx.1 (.inl a))
    · rintro ⟨x,⟨rfl,rfl⟩,_⟩
      exact ⟨by simp only [restrictInc],fun c => by simp [push,inc]⟩
  · intro ht he
    obtain ⟨m,n,mn⟩ := exists_pair_ne M
    have hz (x : Unit → M) : push (fun _ => none : Unit → Option Empty) x = 0 :=
      Subsingleton.elim _ _
    exact mn (congrFun (he.unique ⟨hz (fun _ => m),hz _⟩ ⟨hz (fun _ => n),hz _⟩) ())
  · intro N _ T
    refine ⟨naturalLabels T,?_⟩
    rintro ⟨k,h,_⟩ A B _ _ _ _ f x
    funext b
    rw [h]
    simp [push,map_sum,h,apply_ite k]
