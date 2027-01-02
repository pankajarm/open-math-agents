import OMAStatements.S_arxiv_2409_11131_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2409_11131_c2

private theorem wedge {K : Type} [Field K] (u v : Option K) :
    x u*y v-y u*x v = 0 ↔ u=v := by
  cases u <;> cases v <;> simp [x,y,sub_eq_zero,eq_comm]

private theorem grid {K : Type} [Field K] (u v : Option K × Option K) :
    polar u v ↔ u.1 = v.1 ∨ u.2 = v.2 := by
  have fact : (x u.1*x u.2 + x v.1*x v.2) * (y u.1*y u.2 + y v.1*y v.2) -
      (x u.1*y u.2 + x v.1*y v.2) * (y u.1*x u.2 + y v.1*x v.2) =
      (x u.1*y v.1-y u.1*x v.1)*(x u.2*y v.2-y u.2*x v.2) := by ring
  rw [polar,fact,mul_eq_zero,wedge,wedge]

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_11131_c2.main := by
  intro K P L _ _ _ _ hL I Q
  let axis := fun (l : L) i => Q.other (Q.pt l i) l
  have hit : ∀ l i, I (Q.pt l i) (axis l i) ∧ axis l i ≠ l := by
    intro l i
    have e := Q.second _ _ (Q.onLine l i)
    exact ⟨e.1,e.2.1⟩
  have cross : ∀ l i, meets I (axis l i) l :=
    fun l i => ⟨_,(hit l i).1,Q.onLine l i⟩
  have one : ∀ l p, ∃! i, I p (axis l i) := by
    intro l p
    by_cases hp : I p l
    · obtain ⟨i,rfl⟩ := Q.onto l p hp
      refine ⟨i,(hit l i).1,?_⟩
      intro j hj
      apply Q.inj l
      exact Q.common _ _ (hit l j).2 _ _ (hit l j).1 (Q.onLine l j) hj hp
    · obtain ⟨m,⟨hm,w,hwm,hwl⟩,hu⟩ := Q.connect p l hp
      obtain ⟨i,rfl⟩ := Q.onto l w hwl
      have he : m = axis l i :=
        ((Q.second _ _ hwl).2.2 m hwm).resolve_left (by rintro rfl; exact hp hm)
      refine ⟨i,by rw [he] at hm; exact hm,?_⟩
      intro j hj
      have eq := (hu _ ⟨hj,cross l j⟩).trans he
      apply Q.inj l
      exact Q.common _ _ (hit l i).2 _ _ (eq ▸ (hit l j).1) (Q.onLine l j)
        (hit l i).1 hwl
  obtain ⟨h⟩ := hL
  let o := Q.pt h none
  let v := axis h none
  have oh : I o h := Q.onLine _ _
  have ov : I o v := (hit h none).1
  have vh : v ≠ h := (hit h none).2
  let row := axis v
  let col := axis h
  have parallel : ∀ i, meets I (row i) h → row i = h := by
    intro i hh
    by_cases b : I (Q.pt v i) h
    · exact (((Q.second _ _ (Q.onLine v i)).2.2 _ b).resolve_left (Ne.symm vh)).symm
    · have hu := Q.connect _ _ b
      have er : row i = v := hu.unique ⟨(hit v i).1, hh⟩ ⟨Q.onLine v i,o,ov,oh⟩
      exact ((hit v i).2 er).elim
  have distinct : ∀ i j, row i ≠ col j := by
    intro i j e
    have hc : meets I (col j) h := cross _ _
    rw [← e] at hc
    exact (hit h j).2 (e.symm.trans (parallel i hc))
  have cell : ∀ i j, meets I (row i) (col j) := by
    intro i j
    have ph := Q.onLine h j
    by_cases hp : I (Q.pt h j) (row i)
    · exact ⟨_,hp,(hit h j).1⟩
    · obtain ⟨m,⟨hm,p,pm,pr⟩,_⟩ := Q.connect _ _ hp
      rcases (Q.second _ _ ph).2.2 _ hm with he | he
      · rw [he] at pm
        have eq := parallel i ⟨p,pr,pm⟩
        exact (hp (eq.symm ▸ ph)).elim
      · exact ⟨p, pr, by rw [he] at pm; exact pm⟩
  let f : Option K × Option K → P := fun u => Classical.choose (cell u.1 u.2)
  have inc : ∀ u, I (f u) (row u.1) ∧ I (f u) (col u.2) :=
    fun u => Classical.choose_spec (cell _ _)
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro u w e
    exact Prod.ext ((one v (f w)).unique (e ▸ (inc u).1) (inc w).1)
      ((one h (f w)).unique (e ▸ (inc u).2) (inc w).2)
  · intro p
    obtain ⟨i,hi,_⟩ := one v p
    obtain ⟨j,hj,_⟩ := one h p
    exact ⟨(i,j), Q.common _ _ (distinct i j) _ _
      (inc (i,j)).1 (inc (i,j)).2 hi hj⟩
  · intro u w
    rw [grid]
    constructor
    · rintro ⟨l,lu,lw⟩
      have hu := (Q.second _ _ (inc u).1).2.2
      have e := (hu _ (inc u).2).resolve_left (Ne.symm (distinct _ _))
      rcases hu l lu with he | he
      · rw [he] at lw
        exact Or.inl ((one v (f w)).unique lw (inc w).1)
      · rw [he,← e] at lw
        exact Or.inr ((one h (f w)).unique lw (inc w).2)
    · rintro (e|e)
      · exact ⟨row u.1,(inc u).1,by rw [e];exact (inc w).1⟩
      · exact ⟨col u.2,(inc u).2,by rw [e];exact (inc w).2⟩
