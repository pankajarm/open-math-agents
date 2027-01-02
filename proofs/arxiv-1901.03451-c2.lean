import OMAStatements.S_arxiv_1901_03451_c2
import Mathlib.Init

open OMA.S_arxiv_1901_03451_c2

private theorem shorten {V : Type} (E : V → V → Prop) (S : V → Prop)
    (ht : tournament E) (hc : cycle E S) : triangle E S := by
  obtain ⟨v,n,hn,supp,diff,path,back⟩ := hc
  apply Classical.byContradiction
  intro bad
  have all (i : Nat) (start : 0 < i) (stop : i ≤ n) : E (v 0) (v i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases iz : i = 0
      · subst i
        exact path 0 (by omega)
      have prev := ih (by omega) (by omega)
      apply (ht.2 _ _ (diff (i+1) (by omega) stop).symm).mpr
      intro rev
      exact bad ⟨v 0,v i,v (i+1),supp 0 (by omega),supp i (by omega),
        supp _ stop,prev,path i (by omega),rev⟩
  exact (ht.2 _ _ (diff n (by omega) (Nat.le_refl _))).mp back (all n (by omega) (Nat.le_refl _))

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451_c2.main := by
  intro L m lower threshold necessary
  constructor
  · intro drop
    obtain ⟨E,ht,hl⟩ := (threshold 11).mp (by omega)
    obtain ⟨S,hc,apart⟩ := necessary 11 E ht hl
    exact ⟨E,ht,hl,S,fun i => shorten E _ ht (hc i),apart⟩
  · rintro ⟨E,ht,hl,_⟩
    have upper := (threshold 11).mpr ⟨E,ht,hl⟩
    omega
