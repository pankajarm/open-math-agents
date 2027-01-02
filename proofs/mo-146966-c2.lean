import OMAStatements.S_mo_146966_c2
import Mathlib.Init

open OMA.S_mo_146966_c2

theorem OMA.solution : type_of% @OMA.S_mo_146966_c2.main := by
  rintro I K lt W ⟨pick,both,up,neg⟩ complete
  have collapse (F : I → Family K) : W (fun i => F i = avg W F) := by
    let D (P : K → Prop) (i : I) := F i P ↔ avg W F P
    have hd : ∀ P, W (D P) := by
      intro P
      by_cases hp : W (fun i => F i P)
      · exact up _ _ hp (fun i h => Iff.intro (fun _ => hp) (fun _ => h))
      · apply up _ _ (neg _ hp)
        intro i hi
        exact Iff.intro (fun h => False.elim (hi h)) (fun h => False.elim (hp h))
    apply up _ _ (complete D hd)
    intro i hi
    exact funext (fun P => propext (hi P))
  refine ⟨fun F => ⟨collapse F,pick _ (collapse F)⟩,?_,?_⟩
  · intro F
    constructor
    · intro h
      exact up _ _ (collapse F) (fun i hi => hi.symm ▸ h)
    · intro h
      obtain ⟨i,he,hn⟩ := pick _ (both _ _ (collapse F) h)
      exact he ▸ hn
  · intro f
    let F : I → Family K := fun i P => P (f i)
    obtain ⟨i,hi⟩ := pick _ (collapse F)
    have member : W (fun j => f j = f i) := by
      change avg W F (fun x => x = f i)
      rw [← hi]
    exact ⟨⟨f i, member⟩,fun h => h.2.1 (f i) member⟩
