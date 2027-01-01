import OMAStatements.S_mo_455041_c2

open CategoryTheory Opposite OMA.S_mo_455041_c2

namespace HypercoverTest

variable (F : CompHaus.{0}ᵒᵖ ⥤ Type)

private lemma pull {X U T : CompHaus.{0}} (p : U ⟶ X) (f : T ⟶ U)
    (a : F.obj (op X)) : F.map f.op (F.map p.op a) = F.map (f ≫ p).op a := by
  rw [op_comp,F.map_comp]
  rfl

private lemma separated (h : descends F) {X U : CompHaus.{0}} (p : U ⟶ X)
    (hp : Function.Surjective p) : Function.Injective (F.map p.op) := by
  intro a b hab
  have glue := h p hp (F.map p.op a) (by
    intro T f g hg
    rw [pull,pull,hg])
  exact glue.unique rfl hab.symm

end HypercoverTest

open HypercoverTest

theorem OMA.solution : type_of% @OMA.S_mo_455041_c2.main := by
  intro F h X U V p d₀ d₁ hp hd surj a
  constructor
  · intro matchV
    apply h p hp
    intro T f g fg
    let D : Set (T × V) := {w | (f w.1, g w.1) = (d₀ w.2, d₁ w.2)}
    have cl : IsClosed D :=
      isClosed_eq ((f.hom.hom.continuous.prodMk g.hom.hom.continuous).comp continuous_fst)
        ((d₀.hom.hom.continuous.prodMk d₁.hom.hom.continuous).comp continuous_snd)
    let : CompactSpace D := isCompact_iff_compactSpace.mp cl.isCompact
    let W := CompHaus.of D
    let s : W ⟶ T := CompHausLike.ofHom _
      ⟨fun w : D => w.val.1, continuous_subtype_val.fst⟩
    let t : W ⟶ V := CompHausLike.ofHom _
      ⟨fun w : D => w.val.2, continuous_subtype_val.snd⟩
    have hs : Function.Surjective s := by
      intro x
      have he : p (f x) = p (g x) := congrArg (fun r : T ⟶ X => r x) fg
      obtain ⟨v,hv,hv'⟩ := surj _ _ he
      exact ⟨⟨(x,v), Prod.ext hv.symm hv'.symm⟩,rfl⟩
    have h₀ : s ≫ f = t ≫ d₀ := by
      ext w
      exact congrArg Prod.fst (show (f w.val.1,g w.val.1) = (d₀ w.val.2,d₁ w.val.2) from w.property)
    have h₁ : s ≫ g = t ≫ d₁ := by
      ext w
      exact congrArg Prod.snd (show (f w.val.1,g w.val.1) = (d₀ w.val.2,d₁ w.val.2) from w.property)
    apply separated F h s hs
    rw [pull,pull,h₀,h₁,← pull,← pull,matchV]
  · rintro ⟨b,rfl,_⟩
    rw [pull,pull,hd]
