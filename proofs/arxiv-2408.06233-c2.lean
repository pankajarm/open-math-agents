import OMAStatements.S_arxiv_2408_06233_c2
import Mathlib.Data.DFinsupp.Module
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Field.Rat

open OMA.S_arxiv_2408_06233_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06233_c2.main := by
  classical
  intro d X R o T split
  constructor
  · intro hv
    constructor
    · intro n i h
      constructor
      intro a b
      apply (split n i).injective
      apply Prod.ext
      · exact (hv o n i (by omega)).elim _ _
      apply DFinsupp.ext
      intro x
      exact (hv x (n-1) (i-1) (by omega)).elim _ _
    · intro n i h
      unfold rigidDegree at h
      constructor
      · intro a b he
        apply (split n i).injective
        apply Prod.ext he
        apply DFinsupp.ext
        intro x
        exact (hv x (n-1) (i-1) (by omega)).elim _ _
      · intro a
        obtain ⟨b,hb⟩ := (split n i).surjective (a,0)
        exact ⟨b,congrArg Prod.fst hb⟩
  · rintro ⟨vt,rigid⟩ x n i hn
    have extract : ∀ p q : ℤ,
        Function.Injective (fun a => (split p q a).1) →
        Subsingleton ((R x).H (p-1) (q-1)) := by
      intro p q inj
      constructor
      intro u v
      obtain ⟨a,ha⟩ := (split p q).surjective (0,DFinsupp.single x u)
      obtain ⟨b,hb⟩ := (split p q).surjective (0,DFinsupp.single x v)
      have hab : a = b := inj (by simp only [ha,hb])
      have eq := ha.symm.trans ((congrArg (split p q) hab).trans hb)
      have e := congrArg (fun z => z.2 x) eq
      simpa only [DFinsupp.single_eq_same] using e
    have inj : Function.Injective (fun a => (split (n+1) (i+1) a).1) := by
      by_cases h : rigidDegree (n+1) (i+1)
      · exact (rigid _ _ h).1
      unfold rigidDegree at h
      exact fun _ _ _ => (vt (n+1) (i+1) (by omega)).elim _ _
    simpa using extract (n+1) (i+1) inj
