import OMAStatements.S_mo_233747
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_233747.main := by
  intro A _ B _ E M U V hA hB
  refine ⟨?_, ?_⟩
  · intro X Y f
    obtain ⟨Z1, e1, m1, he1, hm1, hf1⟩ := hA.1 f.1
    obtain ⟨Z2, e2, m2, he2, hm2, hf2⟩ := hB.1 f.2
    refine ⟨(Z1, Z2), ((e1, e2) : X ⟶ (Z1, Z2)), ((m1, m2) : (Z1, Z2) ⟶ Y),
      ⟨he1, he2⟩, ⟨hm1, hm2⟩, ?_⟩
    exact Prod.ext hf1 hf2
  · intro X Y Z W e m u v he hm hsq
    have hsq1 : e.1 ≫ v.1 = u.1 ≫ m.1 := congrArg Prod.fst hsq
    have hsq2 : e.2 ≫ v.2 = u.2 ≫ m.2 := congrArg Prod.snd hsq
    obtain ⟨d1, ⟨hd1a, hd1b⟩, hu1⟩ := hA.2 e.1 m.1 u.1 v.1 he.1 hm.1 hsq1
    obtain ⟨d2, ⟨hd2a, hd2b⟩, hu2⟩ := hB.2 e.2 m.2 u.2 v.2 he.2 hm.2 hsq2
    refine ⟨((d1, d2) : Y ⟶ Z), ⟨Prod.ext hd1a hd2a, Prod.ext hd1b hd2b⟩, ?_⟩
    rintro d ⟨hda, hdb⟩
    have a1 : e.1 ≫ d.1 = u.1 := congrArg Prod.fst hda
    have a2 : e.2 ≫ d.2 = u.2 := congrArg Prod.snd hda
    have b1 : d.1 ≫ m.1 = v.1 := congrArg Prod.fst hdb
    have b2 : d.2 ≫ m.2 = v.2 := congrArg Prod.snd hdb
    exact Prod.ext (hu1 d.1 ⟨a1, b1⟩) (hu2 d.2 ⟨a2, b2⟩)
