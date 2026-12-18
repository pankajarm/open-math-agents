import OMAStatements.S_mo_362269

namespace OMA.S_mo_362269

private lemma galoisHom_ext {G : GroupData} {M N : GaloisRep G} {f g : GaloisHom M N}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  subst hfun
  rfl

private lemma part1 (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) (X : S.Obj) : E.map i (S.i0 X) = E.map i (S.i1 X) := by
  rcases E.proj_iso i X with ⟨e, he⟩
  have h0 : GaloisHom.comp (E.map i (S.i0 X)) e.toHom = GaloisHom.id (E.H i X) := by
    rw [he, ← E.map_comp, S.proj_i0, E.map_id]
  have h1 : GaloisHom.comp (E.map i (S.i1 X)) e.toHom = GaloisHom.id (E.H i X) := by
    rw [he, ← E.map_comp, S.proj_i1, E.map_id]
  apply galoisHom_ext
  intro w
  have hw := e.right_inv w
  have hi0 : (E.map i (S.i0 X)).toFun w = e.invHom.toFun w := by
    have h0' := congrArg (fun f => f.toFun (e.invHom.toFun w)) h0
    dsimp [GaloisHom.comp, GaloisHom.id] at h0'
    rw [hw] at h0'
    exact h0'
  have hi1 : (E.map i (S.i1 X)).toFun w = e.invHom.toFun w := by
    have h1' := congrArg (fun f => f.toFun (e.invHom.toFun w)) h1
    dsimp [GaloisHom.comp, GaloisHom.id] at h1'
    rw [hw] at h1'
    exact h1'
  rw [hi0, hi1]

private lemma part2 (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) {X Y : S.Obj} (f g : S.Hom X Y) (h : A1Homotopic S f g) :
    E.map i f = E.map i g := by
  rcases h with ⟨H, rfl, rfl⟩
  rw [E.map_comp, E.map_comp, part1 S G E i X]

private lemma part3 (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) {X Y : S.Obj} (f g : S.Hom X Y) (h : A1HomotopyRel S f g) :
    E.map i f = E.map i g := by
  induction h with
  | refl _ => rfl
  | step hstep => exact part2 S G E i _ _ hstep
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end OMA.S_mo_362269

theorem OMA.solution : type_of% @OMA.S_mo_362269.main := by
  open OMA.S_mo_362269 in
  refine ⟨part1, fun S G E i _ _ f g h => part2 S G E i f g h,
    fun S G E i _ _ f g h => part3 S G E i f g h, ?_⟩
  intro S G E i X Y eqv
  have hleft : OMA.S_mo_362269.GaloisHom.comp (E.map i eqv.toMor) (E.map i eqv.invMor) =
      OMA.S_mo_362269.GaloisHom.id (E.H i X) := by
    rw [← E.map_comp, OMA.S_mo_362269.part3 S G E i _ _ eqv.left_hom, E.map_id]
  have hright : OMA.S_mo_362269.GaloisHom.comp (E.map i eqv.invMor) (E.map i eqv.toMor) =
      OMA.S_mo_362269.GaloisHom.id (E.H i Y) := by
    rw [← E.map_comp, OMA.S_mo_362269.part3 S G E i _ _ eqv.right_hom, E.map_id]
  refine ⟨{ toHom := E.map i eqv.toMor
            invHom := E.map i eqv.invMor
            left_inv := fun v => congrArg (fun f => f.toFun v) hright
            right_inv := fun w => congrArg (fun f => f.toFun w) hleft }, rfl, rfl⟩
