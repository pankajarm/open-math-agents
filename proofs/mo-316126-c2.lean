import OMAStatements.S_mo_316126_c2
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_316126_c2

set_option maxHeartbeats 1300000 in
theorem OMA.solution : type_of% @OMA.S_mo_316126_c2.main := by
  intro Q R unit idem
  have append (x : Q) (p q : Path Q) : run R x (p++q) = run R (run R x p) q :=
    List.foldl_append
  have sound (x : Q) (p q : Path Q) (h : Hom R unit x p q) :
      run R x p = run R x q := by
    induction h with
    | refl => rfl
    | sym _ ih => exact ih.symm
    | trans _ _ ih ij => exact ih.trans ij
    | h1 a s ha =>
      have hh : R.back a a = a := by simpa [idem ha a] using R.left a a
      cases s <;> simp [run,hh,idem ha a]
    | h2 a b s => cases s <;> simp [run,R.left,R.right]
    | h3 a b c => simpa [run] using R.dist a b c
    | comp _ _ ih ij => rw [append,append,← ih,ij]
  have criterion (x : Q) (p q r : Path Q) :
      triangle R unit x p q r ↔ Hom R unit x (p++q) r := by
    constructor
    · rintro ⟨t,rfl,rfl,rfl,rfl⟩
      exact t.tri 0 1 2 (by decide) (by decide)
    · intro h
      let v : Fin 3 → Q := fun i =>
        if i = 0 then x else if i = 1 then run R x p else run R x r
      let e : Fin 3 → Fin 3 → Path Q := fun i j =>
        if i = j then [] else if i = 0 then (if j = 1 then p else r) else q
      have loop (i : Fin 3) : e i i = [] := by simp [e]
      have reach (i j : Fin 3) (hij : i ≤ j) : run R (v i) (e i j) = v j := by
        by_cases h0 : i = j
        · subst j; rw [loop]; rfl
        have h1 : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
        rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · rfl
        · exact (append x p q).symm.trans (sound _ _ _ h)
      have tri (i j k : Fin 3) (hij : i ≤ j) (hjk : j ≤ k) :
          Hom R unit (v i) (e i j ++ e j k) (e i k) := by
        by_cases h1 : i = j
        · subst j; rw [loop,List.nil_append]; exact Hom.refl _ _
        by_cases h2 : j = k
        · subst k; rw [loop,List.append_nil]; exact Hom.refl _ _
        obtain ⟨rfl,rfl,rfl⟩ : i=0 ∧ j=1 ∧ k=2 := by omega
        exact h
      exact ⟨⟨v,fun i j _ => e i j,loop,reach,tri⟩,rfl,rfl,rfl,rfl⟩
  have edgeEq (x : Q) (p q : Path Q) :
      triangle R unit x p [] q ↔ Hom R unit x p q := by
    rw [criterion,List.append_nil]
  refine ⟨sound,by intros; rfl,by intros; rfl,criterion,edgeEq,?_⟩
  intro x y
  refine ⟨[(y,true),(y,false)],by simp,?_,?_,rfl⟩
  · exact R.left x y
  · exact (edgeEq _ _ _).mpr (Hom.h2 x y true)
