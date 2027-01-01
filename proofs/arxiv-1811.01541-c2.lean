import OMAStatements.S_arxiv_1811_01541_c2
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.DFinsupp.Ext
import Mathlib.Logic.ExistsUnique

open OMA.S_arxiv_1811_01541_c2

open DFinsupp

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_01541_c2.main := by
  classical
  intro I _ A _ B M N _ _ _ e r p a b surj invol push
  have onOne (i : I) (u : A i) : push (single i u) = p i (b i (a i u)) := by
    unfold push
    rw [sumAddHom_single]
    rfl
  have criterion (T : M →+ N) : fits e r p a b T ↔ T.comp e = r.comp push := by
    constructor
    · intro ht
      apply DFinsupp.addHom_ext
      intro i u
      change T (e (single i u)) = r (push (single i u))
      rw [onOne,← ht,invol i u]
    · intro ht i u
      have h := DFunLike.congr_fun ht (single i (a i u))
      simp only [AddMonoidHom.comp_apply,onOne,invol i u] at h
      exact h
  constructor
  · constructor
    · rintro ⟨T,ht,_⟩ z hz
      have h := DFunLike.congr_fun ((criterion T).mp ht) z
      simpa [hz] using h.symm
    · intro kill
      let lift := fun t => Classical.choose (surj t)
      have hl : ∀ t, e (lift t) = t := fun t => Classical.choose_spec (surj t)
      let g := r.comp push
      have eq : ∀ z w, e z = e w → g z = g w := by
        intro z w hw
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact kill _ (by rw [map_sub,hw,sub_self])
      let T : M →+ N := {
        toFun := fun t => g (lift t)
        map_zero' := (eq (lift 0) 0 (by rw [hl,map_zero])).trans (map_zero g)
        map_add' := fun t u =>
          (eq (lift (t+u)) (lift t + lift u) (by rw [map_add,hl,hl,hl])).trans (map_add g _ _) }
      have ht : T.comp e = r.comp push :=
        AddMonoidHom.ext (fun z => eq _ z (hl _))
      refine ⟨T,(criterion T).mpr ht,?_⟩
      intro U hu
      apply AddMonoidHom.ext
      intro x
      obtain ⟨z,rfl⟩ := surj x
      exact DFunLike.congr_fun (((criterion U).mp hu).trans ht.symm) z
  · intro C _ D L P _ _ _ f s q c d T U h j α β ht hu he hr hp ha hb x
    have comm : (β.comp T).comp e = (U.comp α).comp e := by
      apply DFinsupp.addHom_ext
      intro i u
      change β (T (e (single i u))) = U (α (e (single i u)))
      have h₁ := ht i (a i u)
      rw [invol i u] at h₁
      have h₂ := hu i (h i (a i u))
      rw [← ha,invol i u] at h₂
      rw [h₁,hr,hp,hb,he,h₂]
    obtain ⟨z,rfl⟩ := surj x
    exact DFunLike.congr_fun comm z
