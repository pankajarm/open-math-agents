import OMAStatements.S_mo_403967_c2
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_403967_c2 Module

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ρ : G →* Module.End K V}

private lemma essential {T : Submodule K V} (hT : stable ρ T)
    (h : Disjoint T (soc ρ)) : T = ⊥ := by
  classical
  by_contra hn
  have e : ∃ n : ℕ, ∃ U ≤ T, stable ρ U ∧ U ≠ ⊥ ∧ finrank K U = n :=
    ⟨_,T,le_rfl,hT,hn,rfl⟩
  obtain ⟨U,hUT,hU,hu,dim⟩ := Nat.find_spec e
  have simpU : simplePiece ρ U := by
    refine ⟨hU,hu,fun S hSU hS hs => Submodule.eq_of_le_of_finrank_le hSU ?_⟩
    rw [dim]
    exact Nat.find_min' e ⟨S,hSU.trans hUT,hS,hs,rfl⟩
  have hs : U ≤ soc ρ := le_sSup (s := {U | simplePiece ρ U}) simpU
  exact hu (le_bot_iff.mp (h hUT hs))

omit [FiniteDimensional K V] in
private lemma conserved (ρ : G →* Module.End K V) : stable ρ (soc ρ) := by
  intro g
  change soc ρ ≤ (soc ρ).comap (ρ g)
  apply sSup_le
  intro U h x hx
  have hs : U ≤ soc ρ := le_sSup (s := {U | simplePiece ρ U}) h
  exact hs ((show simplePiece ρ U from h).1 g x hx)

theorem OMA.solution : type_of% @OMA.S_mo_403967_c2.main := by
  intro K G V _ _ _ _ _ ρ d W F φ hd vdim wdim sem frob poly
  have transport (U : Submodule K W) (hU : U ∈ F.invtSubmodule) :
      stable ρ (U.map W.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    obtain ⟨n,a,eq⟩ := poly g
    change ρ g x ∈ _
    rw [eq]
    refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ ?_)
    refine ⟨(F ^ i) x,?_,rfl⟩
    clear hi
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ']
      exact (F.mem_invtSubmodule_iff_forall_mem_of_mem.mp hU) _ ih
  have hW : stable ρ W := by
    have h := transport ⊤ (by rw [Module.End.mem_invtSubmodule]; simp)
    simpa using h
  let P := (soc ρ).comap W.subtype
  have hp : P ∈ F.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    change (F x : V) ∈ soc ρ
    rw [← frob]
    exact conserved ρ φ x hx
  obtain ⟨Q,hQ,hcomp⟩ := Module.End.isSemisimple_iff.mp sem P hp
  have empty : Q.map W.subtype = ⊥ := by
    apply essential (transport Q hQ)
    rw [Submodule.disjoint_def]
    rintro _ ⟨x,hx,rfl⟩ hs
    have hz : x = 0 := Submodule.disjoint_def.mp hcomp.disjoint x hs hx
    rw [hz,map_zero]
  have q0 : Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h : W.subtype x ∈ Q.map W.subtype := ⟨x,hx,rfl⟩
    rw [empty,Submodule.mem_bot] at h
    rw [Submodule.mem_bot]
    exact Subtype.ext h
  have pt : P = ⊤ := by simpa [q0] using hcomp.sup_eq_top
  have incl : W ≤ soc ρ := by
    intro x hx
    change (⟨x,hx⟩ : W) ∈ P
    rw [pt]
    exact Submodule.mem_top
  have bound : d ≤ finrank K (soc ρ) := wdim ▸ Submodule.finrank_mono incl
  refine ⟨incl,bound,?_⟩
  constructor
  · intro cool
    refine ⟨by omega,?_⟩
    rintro ⟨T,st,comp⟩
    have e : W = soc ρ := Submodule.eq_of_le_of_finrank_le incl (by omega)
    have z : T = ⊥ := essential st (e ▸ comp.disjoint.symm)
    have wt : W = ⊤ := by simpa [z] using comp.sup_eq_top
    rw [wt,finrank_top] at wdim
    omega
  · rintro ⟨one,ns⟩
    have rev : soc ρ ≤ W := by
      apply sSup_le
      intro U hu
      have us : simplePiece ρ U := hu
      by_contra hn
      apply ns
      refine ⟨U,us.1,?_,?_⟩
      · rw [disjoint_iff]
        by_contra h
        have st : stable ρ (W ⊓ U) := fun g x hx => ⟨hW g x hx.1,us.1 g x hx.2⟩
        have a := us.2.2 (W ⊓ U) inf_le_right st h
        exact hn (a ▸ (inf_le_left : W ⊓ U ≤ W))
      · rw [codisjoint_iff]
        have lt : W < W ⊔ U := lt_of_le_not_ge le_sup_left (fun h => hn (le_sup_right.trans h))
        have b := Submodule.finrank_lt_finrank_of_lt lt
        exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top]; omega)
    rw [le_antisymm rev incl,wdim,one]
