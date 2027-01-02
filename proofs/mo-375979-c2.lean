import OMAStatements.S_mo_375979_c2

open unitInterval ContinuousMap OMA.S_mo_375979_c2
namespace CellLift

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma choose (h : Cells X) (R : X → Z → Prop)
    (lift : ∀ n (d : C(Disk n,X)) (f : C(Rim n,Z)), (∀ z, R (d z.val) (f z)) →
      ∃ g : C(Disk n,Z), (∀ z : Rim n, g z.val = f z) ∧ ∀ v, R (d v) (g v)) :
    ∃ F : C(X,Z), ∀ x, R x (F x) := by
  induction h with
  | empty X =>
    exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun x => isEmptyElim x⟩
  | attach n i d a edge cover glue _ ih =>
    obtain ⟨f,hf⟩ := ih (fun u z => R (i u) z) (fun m e g hg => lift m (i.comp e) g hg)
    obtain ⟨g,hg,hg'⟩ := lift n d (f.comp a) (fun z => by rw [← edge]; exact hf (a z))
    obtain ⟨F,hi,hd⟩ := glue Z f g (fun z => (hg z).symm)
    refine ⟨F, fun x => ?_⟩
    rcases cover x with ⟨u,rfl⟩|⟨v,rfl⟩
    · rw [hi]
      exact hf u
    · rw [hd]
      exact hg' v

private lemma deform (h : Cells X) (p : C(X,Y)) (hp : PrismLifts p)
    (f : C(X,X)) (hf : ∀ x, p (f x) = p x) : f.Homotopic (ContinuousMap.id X) := by
  let R := fun (x : X) (v : C(I,X)) => v 0 = f x ∧ v 1 = x ∧ ∀ t, p (v t) = p x
  obtain ⟨F,hF⟩ := choose h R
    (fun n d u hu => hp n (f.comp d) d (fun x => hf (d x)) u hu)
  exact ⟨⟨F.uncurry.comp ContinuousMap.prodSwap, fun x => (hF x).1, fun x => (hF x).2.1⟩⟩

end CellLift

theorem OMA.solution : type_of% @OMA.S_mo_375979_c2.main := by
  constructor
  · intro X inst inhabitedX h hp
    obtain ⟨x⟩ := inhabitedX
    refine (contractible_iff_id_nullhomotopic X).mpr ⟨x, ?_⟩
    exact (CellLift.deform h _ hp (ContinuousMap.const X x) (fun _ => rfl)).symm
  · intro X Y instX instY p hx hy hd hp
    obtain ⟨s,hs⟩ := CellLift.choose hy (fun y x => p x = y) hd
    have hps : p.comp s = ContinuousMap.id Y := ContinuousMap.ext hs
    have hsp := CellLift.deform hx p hp (s.comp p) (fun x => hs (p x))
    exact ⟨⟨p,s,hsp, by rw [hps]⟩, rfl, hs⟩
