import OMAStatements.S_mo_321551_c2
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Basic

open OMA.S_mo_321551_c2

private theorem sumParts {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (A B : Submodule R M) {x : M} (h : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a+b=x := by
  let S : Submodule R M := {
    carrier := {x | ∃ a ∈ A, ∃ b ∈ B, a+b=x}
    zero_mem' := ⟨0, A.zero_mem, 0, B.zero_mem, add_zero _⟩
    add_mem' := by
      rintro x y ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      exact ⟨a+c,A.add_mem ha hc,b+d,B.add_mem hb hd,add_add_add_comm _ _ _ _⟩
    smul_mem' := by
      rintro r x ⟨a,ha,b,hb,rfl⟩
      exact ⟨r • a,A.smul_mem r ha,r • b,B.smul_mem r hb,(smul_add r a b).symm⟩ }
  have hs : A ⊔ B ≤ S := sup_le
    (fun y hy => ⟨y,hy,0,B.zero_mem,add_zero _⟩)
    (fun y hy => ⟨0,A.zero_mem,y,hy,zero_add _⟩)
  exact hs h

private theorem modularLaw {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (A B Z : Submodule R M) (h : A ≤ Z) : A ⊔ (B ⊓ Z) = (A ⊔ B) ⊓ Z := by
  apply le_antisymm
  · exact le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := sumParts A B hx.1
    have hz : b ∈ Z := by
      simpa using Z.sub_mem hx.2 (h ha)
    exact Submodule.add_mem_sup ha ⟨hb,hz⟩

theorem OMA.solution : type_of% @OMA.S_mo_321551_c2.main := by
  intro R M r m mod A B
  refine ⟨modularLaw A B, ?_, ?_⟩
  · intro X h1 h2
    refine ⟨le_sup_left, sup_le_sup_left h2 _, ?_⟩
    rw [sup_comm, ← modularLaw X A B h2, sup_eq_left.mpr h1]
  · intro Y h1 h2
    refine ⟨inf_le_inf_right _ h1, inf_le_right, ?_⟩
    rw [inf_comm, modularLaw A B Y h1, inf_eq_right.mpr h2]
