import OMAStatements.S_mo_515423_c2
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Bases

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_515423_c2.main := by
  intro A B C D _ _ _ _ _ q φ g h hq hh sep inj agree lift
  obtain ⟨s,hs,qs⟩ := lift
  let fst := StarAlgHom.fst ℂ B C
  let snd := StarAlgHom.snd ℂ B C
  let P : StarSubalgebra ℂ (B × C) :=
    StarAlgHom.equalizer (R := ℂ) (q.comp fst) (h.comp snd)
  have mem (x : B × C) : x ∈ P ↔ q x.1 = h x.2 := Iff.rfl
  have cl : IsClosed (P : Set (B × C)) :=
    isClosed_eq (hq.comp continuous_fst) (hh.comp continuous_snd)
  let add : {x : B // q x = 0} × C → ↥P := fun x =>
    ⟨(x.1.val + s x.2,x.2), (mem _).mpr (by
      change q (x.1.val + s x.2) = h x.2
      rw [map_add,x.1.property,zero_add,qs])⟩
  have ca : Continuous add :=
    (((continuous_subtype_val.comp continuous_fst).add
      (hs.comp continuous_snd)).prodMk continuous_snd).subtype_mk _
  have sa : Function.Surjective add := by
    rintro ⟨⟨b,c⟩,bc⟩
    change q b = h c at bc
    refine ⟨(⟨b - s c, by rw [map_sub,bc,qs,sub_self]⟩,c),Subtype.ext ?_⟩
    exact Prod.ext (sub_add_cancel _ _) rfl
  let r := fst.comp P.subtype
  let p := snd.comp P.subtype
  refine ⟨P,cl,sa.denseRange.separableSpace ca,r,p,?_,?_,?_⟩
  · intro c
    exact ⟨⟨(s c,c),qs c⟩,rfl⟩
  · refine ⟨?_,?_,?_⟩
    · intro z hz
      change p z = 0 at hz
      change q (r z) = 0
      have t : q (r z) = h (p z) := z.property
      rw [t,hz,map_zero]
    · intro z hz w hw eq
      exact Subtype.ext (Prod.ext eq ((show p z = 0 from hz).trans
        (show p w = 0 from hw).symm))
    · intro b hb
      change q b = 0 at hb
      exact ⟨⟨(b,0),hb.trans (map_zero h).symm⟩,rfl,rfl⟩
  · let f := (φ.prod g).codRestrict P agree
    refine ⟨f,⟨?_,rfl,rfl⟩,?_⟩
    · intro a b eq
      exact inj (congrArg r eq)
    · rintro l ⟨_,hl,hl'⟩
      apply DFunLike.ext
      intro a
      exact Subtype.ext (Prod.ext (DFunLike.congr_fun hl a) (DFunLike.congr_fun hl' a))
