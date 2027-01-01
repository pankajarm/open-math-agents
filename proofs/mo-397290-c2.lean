import OMAStatements.S_mo_397290_c2
import Mathlib.Order.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_397290_c2

theorem OMA.solution : type_of% @OMA.S_mo_397290_c2.main := by
  classical
  intro X I _ hx _ U cov down peaks
  let g := fun T => if h : face U T then Classical.choose (peaks T h) else Classical.choice hx
  have hg (T : I → Prop) (h : face U T) : peak U T (g T) := by
    unfold g
    rw [dif_pos h]
    exact Classical.choose_spec (peaks T h)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro x
    have h : face U (carrier U x) := ⟨cov x,x,fun _ hi => hi⟩
    exact ⟨h,(hg _ h).2 x (fun _ hi => hi)⟩
  · intro x y hxy i hi
    exact down i x y hxy hi
  · intro T h i hi
    exact (hg _ h).1 i hi
  · intro T S ht hs hts
    exact (hg _ ht).2 _ (fun i hi => (hg _ hs).1 i (hts i hi))
  · intro σ τ ho hu
    refine ⟨fun x i => hu i x,?_⟩
    intro T ht
    let S := fun i => T (τ.symm i)
    have hin (i : I) (hi : S i) : U i (σ (g T)) := by
      have h := (hu (τ.symm i) (g T)).mpr ((hg _ ht).1 _ hi)
      simpa using h
    have hs : face U S := by
      obtain ⟨i,hi⟩ := ht.1
      exact ⟨⟨τ i,by simpa [S] using hi⟩,σ (g T),hin⟩
    apply le_antisymm _ ((hg _ hs).2 _ hin)
    have hle : σ.symm (g S) ≤ g T := by
      apply (hg _ ht).2
      intro i hi
      apply (hu i _).mp
      rw [Equiv.apply_symm_apply]
      exact (hg _ hs).1 _ (by simpa [S] using hi)
    simpa [S] using (ho _ _).mpr hle
