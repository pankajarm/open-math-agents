import OMAStatements.S_mo_279122_c2
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Algebra.Subalgebra.Basic

open Set OMA.S_mo_279122_c2

theorem OMA.solution : type_of% @OMA.S_mo_279122_c2.main := by
  intro E _ _ _ M L R P Q reps S D hS vac span dense
  have transfer : ∀ ρ ∈ reps, ∀ σ ∈ reps, ∀ T : Op E,
      (∀ x ∈ D, ρ x * T = T * σ x) → ∀ x ∈ M, ρ x * T = T * σ x := by
    intro ρ hr σ hs T ht x hx
    let W : Matrix (Fin 2) (Fin 2) (Op E) := !![0,T;0,0]
    have hw : W ∈ centralizer (block ρ σ '' D) := by
      rintro _ ⟨y,hy,rfl⟩
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        simp [W,block,Matrix.mul_apply,Fin.sum_univ_two,ht y hy]
    have eq := (dense ρ hr σ hs x hx W hw).symm
    have off := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Op E) => A 0 1) eq
    simpa [W,block,Matrix.mul_apply,Fin.sum_univ_two] using off
  refine ⟨transfer,?_,?_⟩
  · intro sa u hu un
    refine ⟨id,vac,?_,fun _ _ => rfl⟩
    intro x hx
    have eq : u*x = x*u := (show x ∈ centralizer (centralizer S) from sa.symm ▸ hx) u hu
    rw [eq, mul_assoc, (Unitary.mem_iff.mp un).2, mul_one]
    rfl
  · intro extend
    apply Set.Subset.antisymm
    · rw [← M.centralizer_centralizer]
      exact centralizer_subset (centralizer_subset hS)
    intro x hx T hT
    have incl : Submodule.span ℂ (centralizer S ∩ (unitary (Op E) : Set (Op E))) ≤
        (Subalgebra.centralizer ℂ {x}).toSubmodule := by
      apply Submodule.span_le.mpr
      rintro u ⟨hu,un⟩
      obtain ⟨ρ,hr,hM,hD⟩ := extend u hu un
      have eq := transfer ρ hr id vac 1
        (fun y hy => by rw [hD y hy, mul_one, one_mul]; rfl) x hx
      rw [mul_one, one_mul, hM x hx] at eq
      have hu' := congrArg (fun a => a*u) eq
      change u*x*star u*u = x*u at hu'
      rw [mul_assoc, (Unitary.mem_iff.mp un).1, mul_one] at hu'
      change u ∈ Set.centralizer ({x} : Set (Op E))
      rintro _ rfl
      exact hu'.symm
    have ht : T ∈ Subalgebra.centralizer ℂ ({x} : Set (Op E)) := incl (span T hT)
    change T ∈ Set.centralizer ({x} : Set (Op E)) at ht
    exact (ht x rfl).symm
