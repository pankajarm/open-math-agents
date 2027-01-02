import OMAStatements.S_mo_177326_c2
import Mathlib.Data.Sigma.Order
import Mathlib.SetTheory.Cardinal.Arithmetic

open OMA.S_mo_177326_c2

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_177326_c2.main := by
  intro K I _ _ i0 hi L _ _ _ f dense
  classical
  have same : #(I × K) = #K := by
    apply le_antisymm
    · rw [Cardinal.mk_prod]
      simp only [Cardinal.lift_id]
      exact (mul_le_mul_left hi _).trans (Cardinal.mul_eq_self (aleph0_le_mk K)).le
    · exact ⟨⟨fun k => (Classical.choice i0,k),fun _ _ e => congrArg Prod.snd e⟩⟩
  obtain ⟨e⟩ := Cardinal.eq.mp same
  let g : I × K → (Σₗ i, L i) := fun p => ⟨p.1,f p.1 p.2⟩
  have inj : Function.Injective g := by
    rintro ⟨i,k⟩ ⟨j,h⟩ eq
    change (Sigma.mk i (f i k) : Sigma L) = Sigma.mk j (f j h) at eq
    obtain rfl : i = j := congrArg Sigma.fst eq
    have he : f i k = f i h := eq_of_heq (Sigma.mk.inj eq).2
    rw [(f i).injective he]
  let h : K ↪ (Σₗ i, L i) := ⟨g ∘ e.symm, inj.comp e.symm.injective⟩
  have witness : D K #(Σₗ i, L i) := by
    refine ⟨(Σₗ i, L i),inferInstance,inferInstance,inferInstance,rfl,h,?_⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ lt
    rcases Sigma.Lex.lt_def.mp lt with hij | ⟨eq,lt⟩
    · obtain ⟨z,hz⟩ := exists_gt x
      obtain ⟨k,l,_⟩ := dense i x z hz
      refine ⟨e (i,k),?_⟩
      change _ < g (e.symm (e (i,k))) ∧ g (e.symm (e (i,k))) < _
      rw [e.symm_apply_apply]
      exact ⟨Sigma.Lex.right _ _ l, Sigma.Lex.left _ _ hij⟩
    · change i = j at eq
      subst j
      obtain ⟨k,l,r⟩ := dense i x y lt
      refine ⟨e (i,k),?_⟩
      change _ < g (e.symm (e (i,k))) ∧ g (e.symm (e (i,k))) < _
      rw [e.symm_apply_apply]
      exact ⟨Sigma.Lex.right _ _ l, Sigma.Lex.right _ _ r⟩
  refine ⟨witness,fun cofinal => ⟨witness,?_⟩⟩
  intro μ hμ
  obtain ⟨i,hi⟩ := cofinal μ hμ
  apply hi.trans
  exact ⟨⟨fun x => ⟨i,x⟩,fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2⟩⟩
