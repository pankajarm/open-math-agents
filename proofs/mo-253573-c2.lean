import OMAStatements.S_mo_253573_c2
import Mathlib.RingTheory.Polynomial.Quotient

open Polynomial OMA.S_mo_253573_c2

private lemma evalZeroOnGraph {B : Type} [CommRing B] (I : Ideal B[X]) (b : B)
    (base : ∀ y : B, C y ∈ I → y = 0)
    (sub : Ideal.span ({X - C b} : Set B[X]) ≤ I)
    (f : B[X]) (hf : f ∈ I) : f.eval b = 0 := by
  apply base
  have diff : f - C (f.eval b) ∈ Ideal.span ({X - C b} : Set B[X]) := by
    rw [← ker_evalRingHom, RingHom.mem_ker]
    change (f - C (f.eval b)).eval b = 0
    simp
  have h := I.sub_mem hf (sub diff)
  rw [sub_sub_cancel] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_253573_c2.main := by
  intro A _
  have mem (p : A[X][X][X]) (t : A × A × A) :
      p ∈ graph t ↔ p.eval (quad t) = 0 := by
    rw [graph, ← ker_evalRingHom, RingHom.mem_ker]
    rfl
  have unique : Function.Injective (quad (R := A)) := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    have h1 := congrArg (fun p : A[X][X] => (p.eval 0).eval 1) h
    have h2 := congrArg (fun p : A[X][X] => (p.eval 1).eval 0) h
    have h3 := congrArg (fun p : A[X][X] => (p.eval 1).eval 1) h
    simp [quad] at h1 h2 h3
    subst d
    subst f
    simp only [add_left_inj, add_right_inj] at h3
    rw [h3]
  constructor
  · intro I
    constructor
    · rintro ⟨base,t,h⟩
      have sub : graph t ≤ I := by
        rw [graph, Ideal.span_singleton_le_iff_mem]
        exact h
      have eq : I = graph t := by
        apply le_antisymm _ sub
        intro p hp
        rw [mem]
        exact evalZeroOnGraph I (quad t) base sub p hp
      refine ⟨t,eq,?_⟩
      intro u eu
      apply unique
      have hu : X - C (quad t) ∈ graph u := eu ▸ h
      rw [mem, eval_sub, eval_X, eval_C, sub_eq_zero] at hu
      exact hu
    · rintro ⟨t,rfl,_⟩
      refine ⟨?_, t, ?_⟩
      · intro f hf
        rwa [mem, eval_C] at hf
      · rw [mem]
        simp
  · intro t E
    refine ⟨⟨fun p => ⟨C p, eval_C⟩, ker_evalRingHom _⟩,?_⟩
    rw [Ideal.span_le]
    exact ⟨fun h p hp => (mem p t).mp (h hp),fun h p hp => (mem p t).mpr (h p hp)⟩
