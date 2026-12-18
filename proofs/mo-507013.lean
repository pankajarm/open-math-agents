import OMAStatements.S_mo_507013

open OMA.S_mo_507013

namespace OMA.P_mo_507013

/-! ### General Helpers -/

private theorem quot_eq_iff {α : Type} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} : Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    let P : Quot r → Prop := Quot.lift (fun x => r a x)
      (fun _ _ hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
    exact (congrArg P h).mp (hr.refl a)
  · exact Quot.sound

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem isAbIso_of_bijective {A B : AbGroup} (f : AbHom A B)
    (hinj : ∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → a₁ = a₂)
    (hsurj : ∀ b, ∃ a, f.toFun a = b) : IsAbIso f := by
  let gFun : B.Carrier → A.Carrier := fun b => Classical.choose (hsurj b)
  have hfg : ∀ b, f.toFun (gFun b) = b := fun b => Classical.choose_spec (hsurj b)
  have hgf : ∀ a, gFun (f.toFun a) = a := fun a => hinj _ _ (hfg (f.toFun a))
  let g : AbHom B A := {
    toFun := gFun
    map_zero := hinj _ _ (by rw [hfg, f.map_zero])
    map_add := fun b₁ b₂ => hinj _ _ (by rw [hfg, f.map_add, hfg, hfg])
    map_neg := fun b => hinj _ _ (by rw [hfg, f.map_neg, hfg])
  }
  exact ⟨g, (abHom_ext hgf).down, (abHom_ext hfg).down⟩

private theorem isAbIso_symm {A B : AbGroup} {f : AbHom A B} (hf : IsAbIso f) :
    ∃ g : AbHom B A, IsAbIso g ∧ AbHom.comp g f = AbHom.id A ∧ AbHom.comp f g = AbHom.id B := by
  rcases hf with ⟨g, hgf, hfg⟩
  exact ⟨g, ⟨f, hfg, hgf⟩, hgf, hfg⟩

private theorem isAbIso_comp {A B C : AbGroup} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbIso g) (hf : IsAbIso f) : IsAbIso (AbHom.comp g f) := by
  rcases hg with ⟨g', hg'g, hgg'⟩
  rcases hf with ⟨f', hf'f, hff'⟩
  refine ⟨AbHom.comp f' g', (abHom_ext fun a => ?_).down, (abHom_ext fun c => ?_).down⟩
  · change f'.toFun (g'.toFun (g.toFun (f.toFun a))) = a
    have h1 := congrArg (fun m => m.toFun (f.toFun a)) hg'g
    have h2 := congrArg (fun m => m.toFun a) hf'f
    exact (congrArg f'.toFun h1).trans h2
  · change g.toFun (f.toFun (f'.toFun (g'.toFun c))) = c
    have h1 := congrArg (fun m => m.toFun (g'.toFun c)) hff'
    have h2 := congrArg (fun m => m.toFun c) hgg'
    exact (congrArg g.toFun h1).trans h2

private theorem isAbIso_of_comp_eq {A B C D : AbGroup}
    (f : AbHom A B) (u : AbHom A C) (v : AbHom B D) (h : AbHom C D)
    (hu : IsAbIso u) (hv : IsAbIso v) (hh : IsAbIso h)
    (hcomm : ∀ a, v.toFun (f.toFun a) = h.toFun (u.toFun a)) : IsAbIso f := by
  rcases hv with ⟨v', hv'v, hvv'⟩
  have hf_eq : f = AbHom.comp v' (AbHom.comp h u) := (abHom_ext fun a => by
    change f.toFun a = v'.toFun (h.toFun (u.toFun a))
    rw [← hcomm a]
    exact (congrArg (fun m => m.toFun (f.toFun a)) hv'v).symm).down
  rw [hf_eq]
  exact isAbIso_comp ⟨v, hvv', hv'v⟩ (isAbIso_comp hh hu)

private theorem abIso_trans {A B C : AbGroup} (h1 : AbIso A B) (h2 : AbIso B C) : AbIso A C := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨AbHom.comp g f, isAbIso_comp hg hf⟩

private theorem abIso_symm {A B : AbGroup} (h : AbIso A B) : AbIso B A := by
  rcases h with ⟨f, g, hgf, hfg⟩
  exact ⟨g, f, hfg, hgf⟩

private theorem equiv_ColimRel (D : DirSystem) : Equivalence (ColimRel D) where
  refl p := ⟨p.1, D.le_refl p.1, D.le_refl p.1, rfl⟩
  symm := fun ⟨k, h1, h2, h⟩ => ⟨k, h2, h1, h.symm⟩
  trans := fun {p q r} ⟨k1, hp, hq1, h1⟩ ⟨k2, hq2, hr, h2⟩ => by
    let m := D.join k1 k2
    refine ⟨m, D.le_trans hp (D.le_join_left k1 k2), D.le_trans hr (D.le_join_right k1 k2), ?_⟩
    rw [D.map_comp hp (D.le_join_left k1 k2), D.map_comp hr (D.le_join_right k1 k2),
      h1, ← h2, ← D.map_comp, ← D.map_comp]

private theorem colimIn_eq_iff (D : DirSystem) (i j : D.Idx) (a : (D.obj i).Carrier) (b : (D.obj j).Carrier) :
    (colimIn D i).toFun a = (colimIn D j).toFun b ↔
      ∃ (k : D.Idx) (h1 : D.le i k) (h2 : D.le j k), (D.map h1).toFun a = (D.map h2).toFun b :=
  quot_eq_iff (equiv_ColimRel D)

/-! ### Part 1: Sheafification & Stalks, plus the Stalkwise-Iso Bonus Lemma -/

private theorem part1_isSheaf {X : TopSpace} (P : PSh X) : IsSheaf (sheafify P) := by
  intro U ι V hVU hcov
  constructor
  · intro s₁ s₂ heq
    apply Subtype.ext
    funext x hx
    rcases hcov x hx with ⟨i, hxV⟩
    have hi := congrArg (fun (s : SheafifySec P (V i)) => s.1 x hxV) (heq i)
    exact hi
  · intro fam hcompat
    let chooseIdx : ∀ (x : X.Pt), X.mem x U → ι := fun x hx => Classical.choose (hcov x hx)
    have hchoose : ∀ (x : X.Pt) (hx : X.mem x U), X.mem x (V (chooseIdx x hx)) :=
      fun x hx => Classical.choose_spec (hcov x hx)
    have hcompat_pt : ∀ (i j : ι) (x : X.Pt) (hxi : X.mem x (V i)) (hxj : X.mem x (V j)),
        (fam i).1 x hxi = (fam j).1 x hxj := by
      intro i j x hxi hxj
      have hxij : X.mem x (X.inter (V i) (V j)) := (X.mem_inter x (V i) (V j)).2 ⟨hxi, hxj⟩
      exact congrArg (fun (s : SheafifySec P (X.inter (V i) (V j))) => s.1 x hxij) (hcompat i j)
    let s : SheafifySec P U :=
      ⟨fun x hx => (fam (chooseIdx x hx)).1 x (hchoose x hx), fun x hx => by
        let i := chooseIdx x hx
        have hxi : X.mem x (V i) := hchoose x hx
        rcases (fam i).2 x hxi with ⟨W, hWV, hxW, t, ht⟩
        refine ⟨W, fun y hy => hVU i y (hWV y hy), hxW, t, fun y hyW => ?_⟩
        have hyU : X.mem y U := hVU i y (hWV y hyW)
        exact (hcompat_pt (chooseIdx y hyU) i y (hchoose y hyU) (hWV y hyW)).trans (ht y hyW)⟩
    refine ⟨s, fun i => Subtype.ext (funext fun x => funext fun hxi => ?_)⟩
    exact hcompat_pt (chooseIdx x (hVU i x hxi)) i x (hchoose x (hVU i x hxi)) hxi

private theorem part1_stalkUnit_iso {X : TopSpace} (P : PSh X) (x : X.Pt) :
    IsAbIso (stalkMap (sheafifyUnit P) x) := by
  let inv : AbHom (stalk (sheafify P) x) (stalk P x) := {
    toFun := Quot.lift (fun p => p.2.1 x p.1.2) (by
      intro p q ⟨W, h1, h2, h⟩
      have h' := congrArg (fun (s : SheafifySec P W.1) => s.1 x W.2) h
      exact h')
    map_zero := rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q => rfl
    map_neg := fun a => by
      induction a using Quot.ind with | _ p => rfl
  }
  refine ⟨inv, (abHom_ext fun a => ?_).down, (abHom_ext fun b => ?_).down⟩
  · induction a using Quot.ind with | _ p => rfl
  · induction b using Quot.ind with | _ p =>
    rcases p with ⟨⟨U, hxU⟩, s⟩
    rcases s.2 x hxU with ⟨V, hVU, hxV, t, ht⟩
    change (stalkMap (sheafifyUnit P) x).toFun (s.1 x hxU) = (stalkIn (sheafify P) x U hxU).toFun s
    rw [ht x hxV]
    apply Quot.sound
    refine ⟨⟨V, hxV⟩, fun _ h => h, hVU, ?_⟩
    apply Subtype.ext
    funext y hyV
    exact (ht y hyV).symm

private theorem isPShIso_sheafifyMap_of_stalkIso {X : TopSpace} {P Q : PSh X} (f : PShHom P Q)
    (hstalk : ∀ x : X.Pt, IsAbIso (stalkMap f x)) : IsPShIso (sheafifyMap f) := by
  intro U
  apply isAbIso_of_bijective
  · intro s₁ s₂ heq
    apply Subtype.ext
    funext x hx
    rcases hstalk x with ⟨g, hgf, _⟩
    have h1 := congrArg (fun (s : SheafifySec Q U) => g.toFun (s.1 x hx)) heq
    have hg1 := congrArg (fun m => m.toFun (s₁.1 x hx)) hgf
    have hg2 := congrArg (fun m => m.toFun (s₂.1 x hx)) hgf
    exact hg1.symm.trans (h1.trans hg2)
  · intro t
    let invAt (x : X.Pt) : AbHom (stalk Q x) (stalk P x) := Classical.choose (hstalk x)
    have hinv_left (x : X.Pt) : AbHom.comp (invAt x) (stalkMap f x) = AbHom.id (stalk P x) :=
      (Classical.choose_spec (hstalk x)).1
    have hinv_right (x : X.Pt) : AbHom.comp (stalkMap f x) (invAt x) = AbHom.id (stalk Q x) :=
      (Classical.choose_spec (hstalk x)).2
    let s : SheafifySec P U :=
      ⟨fun x hx => (invAt x).toFun (t.1 x hx), fun x hx => by
        rcases t.2 x hx with ⟨V, hVU, hxV, q, hq⟩
        -- Represent `invAt x (t.1 x hx)` by some `p ∈ P(W)`
        have hrep : ∃ (W : X.Open) (hxW : X.mem x W) (p : (P.sec W).Carrier),
            (invAt x).toFun (t.1 x hx) = (stalkIn P x W hxW).toFun p := by
          induction (invAt x).toFun (t.1 x hx) using Quot.ind with | _ a =>
          exact ⟨a.1.1, a.1.2, a.2, rfl⟩
        rcases hrep with ⟨W, hxW, p, hp⟩
        let VW := X.inter V W
        have hVW_V : X.le VW V := fun y hy => ((X.mem_inter y V W).1 hy).1
        have hVW_W : X.le VW W := fun y hy => ((X.mem_inter y V W).1 hy).2
        have hxVW : X.mem x VW := (X.mem_inter x V W).2 ⟨hxV, hxW⟩
        have hEqStalk : (stalkIn Q x VW hxVW).toFun ((f.app VW).toFun ((P.res hVW_W).toFun p)) =
            (stalkIn Q x VW hxVW).toFun ((Q.res hVW_V).toFun q) := by
          have h1 : (stalkIn Q x VW hxVW).toFun ((f.app VW).toFun ((P.res hVW_W).toFun p)) =
              (stalkMap f x).toFun ((stalkIn P x W hxW).toFun p) := by
            rw [← f.nat hVW_W p]
            exact (stalkIn_res Q hVW_W x hxVW ((f.app W).toFun p)).down.symm
          rw [h1, ← hp]
          have h2 := congrArg (fun m => m.toFun (t.1 x hx)) (hinv_right x)
          exact h2.trans ((hq x hxV).trans (stalkIn_res Q hVW_V x hxVW q).down)
        rcases (colimIn_eq_iff (nbhdDirSystem Q x) ⟨VW, hxVW⟩ ⟨VW, hxVW⟩ _ _).1 hEqStalk with
          ⟨⟨Z, hxZ⟩, hZ1, hZ2, hZeq⟩
        have hZV : X.le Z V := fun y hy => hVW_V y (hZ2 y hy)
        have hZW : X.le Z W := fun y hy => hVW_W y (hZ1 y hy)
        have hZU : X.le Z U := fun y hy => hVU y (hZV y hy)
        refine ⟨Z, hZU, hxZ, (P.res hZW).toFun p, fun y hyZ => ?_⟩
        have hf_eq : (f.app Z).toFun ((P.res hZW).toFun p) = (Q.res hZV).toFun q := by
          dsimp only [nbhdDirSystem] at hZeq
          rw [f.nat hZ1, ← P.res_comp hVW_W hZ1] at hZeq
          rw [← Q.res_comp hVW_V hZ2] at hZeq
          exact hZeq
        have hst : (stalkMap f y).toFun ((stalkIn P y Z hyZ).toFun ((P.res hZW).toFun p)) =
            t.1 y (hZU y hyZ) := by
          change (stalkIn Q y Z hyZ).toFun ((f.app Z).toFun ((P.res hZW).toFun p)) = _
          rw [hf_eq]
          exact (stalkIn_res Q hZV y hyZ q).down.symm.trans (hq y (hZV y hyZ)).symm
        have h3 := congrArg (invAt y).toFun hst
        have h4 := congrArg (fun m => m.toFun ((stalkIn P y Z hyZ).toFun ((P.res hZW).toFun p))) (hinv_left y)
        exact h3.symm.trans h4⟩
    refine ⟨s, Subtype.ext (funext fun x => funext fun hx => ?_)⟩
    exact congrArg (fun m => m.toFun (t.1 x hx)) (hinv_right x)

/-! ### Part 2: Commutation `a ∘ G^pre ≅ G^sh ∘ a` -/

private theorem part2_stalk_shExt (G : AbFunctor) (hG : PreservesFilteredColims G)
    (X : TopSpace) (P : PSh X) (x : X.Pt) :
    AbIso (stalk (shExt G P) x) (G.obj (stalk P x)) := by
  have h1 : AbIso (stalk (preExt G P) x) (stalk (shExt G P) x) :=
    ⟨stalkMap (sheafifyUnit (preExt G P)) x, part1_stalkUnit_iso (preExt G P) x⟩
  have h2 : AbIso (stalk (preExt G P) x) (G.obj (stalk P x)) :=
    ⟨colimComp G (nbhdDirSystem P x), hG (nbhdDirSystem P x)⟩
  exact abIso_trans (abIso_symm h1) h2

private theorem stalkMap_preExtMap_unit_iso (G : AbFunctor) (hG : PreservesFilteredColims G)
    {X : TopSpace} (P : PSh X) (x : X.Pt) :
    IsAbIso (stalkMap (preExtMap G (sheafifyUnit P)) x) := by
  have hunit := part1_stalkUnit_iso P x
  have hGunit : IsAbIso (G.map (stalkMap (sheafifyUnit P) x)) := by
    rcases hunit with ⟨g, hgf, hfg⟩
    refine ⟨G.map g, (abHom_ext fun a => ?_).down, (abHom_ext fun b => ?_).down⟩
    · change (G.map g).toFun ((G.map (stalkMap (sheafifyUnit P) x)).toFun a) = a
      rw [← G.map_comp, hgf, G.map_id]
    · change (G.map (stalkMap (sheafifyUnit P) x)).toFun ((G.map g).toFun b) = b
      rw [← G.map_comp, hfg, G.map_id]
  refine isAbIso_of_comp_eq
    (stalkMap (preExtMap G (sheafifyUnit P)) x)
    (colimComp G (nbhdDirSystem P x))
    (colimComp G (nbhdDirSystem (sheafify P) x))
    (G.map (stalkMap (sheafifyUnit P) x))
    (hG (nbhdDirSystem P x)) (hG (nbhdDirSystem (sheafify P) x)) hGunit ?_
  intro a
  induction a using Quot.ind with | _ p =>
  rcases p with ⟨⟨U, hxU⟩, s⟩
  let s' : (G.obj (P.sec U)).Carrier := s
  have hcomp : AbHom.comp (stalkIn (sheafify P) x U hxU) ((sheafifyUnit P).app U) =
      AbHom.comp (stalkMap (sheafifyUnit P) x) (stalkIn P x U hxU) :=
    (abHom_ext fun _ => rfl).down
  exact (G.map_comp _ _ s').symm.trans ((congrArg (fun k => (G.map k).toFun s') hcomp).trans (G.map_comp _ _ s'))

private theorem part2_sheafifyComp_iso (G : AbFunctor) (hG : PreservesFilteredColims G)
    (X : TopSpace) (P : PSh X) : IsPShIso (sheafifyComp G P) :=
  isPShIso_sheafifyMap_of_stalkIso _ (stalkMap_preExtMap_unit_iso G hG P)

/-! ### Part 3: Connective Derived Commutation (Homology Commutes with Stalks & Isos) -/

private theorem homology_iso_of_cxIso {C D : ChainCx}
    (f : ∀ n, AbHom (C.obj n) (D.obj n))
    (hf : ∀ n, IsAbIso (f n))
    (hcomm : ∀ n x, (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x))
    (n : Nat) : AbIso (Homology C n) (Homology D n) := by
  let g (m : Nat) : AbHom (D.obj m) (C.obj m) := Classical.choose (hf m)
  have hgf (m : Nat) : AbHom.comp (g m) (f m) = AbHom.id (C.obj m) := (Classical.choose_spec (hf m)).1
  have hfg (m : Nat) : AbHom.comp (f m) (g m) = AbHom.id (D.obj m) := (Classical.choose_spec (hf m)).2
  have hcomm_g : ∀ m y, (C.d m).toFun ((g (m + 1)).toFun y) = (g m).toFun ((D.d m).toFun y) := by
    intro m y
    have h1 := congrArg (g m).toFun (hcomm m ((g (m + 1)).toFun y))
    have h2 : (f (m + 1)).toFun ((g (m + 1)).toFun y) = y := congrArg (fun k => k.toFun y) (hfg (m + 1))
    have h3 : (g m).toFun ((f m).toFun ((C.d m).toFun ((g (m + 1)).toFun y))) =
        (C.d m).toFun ((g (m + 1)).toFun y) :=
      congrArg (fun k => k.toFun ((C.d m).toFun ((g (m + 1)).toFun y))) (hgf m)
    rw [h2] at h1
    exact h3.symm.trans h1.symm
  cases n with
  | zero =>
    let F : AbHom (Homology C 0) (Homology D 0) :=
      abQuotLift (AbHom.comp (abQuotMk _ _) (f 0)) (fun z₁ z₂ ⟨w, hw⟩ => by
        apply Quot.sound; apply AbCong.rel
        refine ⟨(f 1).toFun w, ?_⟩
        exact ((congrArg (f 0).toFun hw).trans ((f 0).map_add _ _)).trans
          (congrArg ((D.obj 0).add _) (hcomm 0 w).symm))
    let G : AbHom (Homology D 0) (Homology C 0) :=
      abQuotLift (AbHom.comp (abQuotMk _ _) (g 0)) (fun z₁ z₂ ⟨w, hw⟩ => by
        apply Quot.sound; apply AbCong.rel
        refine ⟨(g 1).toFun w, ?_⟩
        exact ((congrArg (g 0).toFun hw).trans ((g 0).map_add _ _)).trans
          (congrArg ((C.obj 0).add _) (hcomm_g 0 w).symm))
    refine ⟨F, G, (abHom_ext fun a => ?_).down, (abHom_ext fun b => ?_).down⟩
    · induction a using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (congrArg (fun k => k.toFun z) (hgf 0))
    · induction b using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (congrArg (fun k => k.toFun z) (hfg 0))
  | succ k =>
    let fZ : AbHom (Cycles C (k + 1)) (Cycles D (k + 1)) := {
      toFun := fun z => ⟨(f (k + 1)).toFun z.1, by rw [hcomm k z.1, z.2, (f k).map_zero]⟩
      map_zero := Subtype.ext (f (k + 1)).map_zero
      map_add := fun a b => Subtype.ext ((f (k + 1)).map_add a.1 b.1)
      map_neg := fun a => Subtype.ext ((f (k + 1)).map_neg a.1)
    }
    let gZ : AbHom (Cycles D (k + 1)) (Cycles C (k + 1)) := {
      toFun := fun z => ⟨(g (k + 1)).toFun z.1, by rw [hcomm_g k z.1, z.2, (g k).map_zero]⟩
      map_zero := Subtype.ext (g (k + 1)).map_zero
      map_add := fun a b => Subtype.ext ((g (k + 1)).map_add a.1 b.1)
      map_neg := fun a => Subtype.ext ((g (k + 1)).map_neg a.1)
    }
    let F : AbHom (Homology C (k + 1)) (Homology D (k + 1)) :=
      abQuotLift (AbHom.comp (abQuotMk _ _) fZ) (fun z₁ z₂ ⟨w, hw⟩ => by
        apply Quot.sound; apply AbCong.rel
        refine ⟨(f (k + 2)).toFun w, ?_⟩
        change (f (k + 1)).toFun z₁.1 =
          (D.obj (k + 1)).add ((f (k + 1)).toFun z₂.1) ((D.d (k + 1)).toFun ((f (k + 2)).toFun w))
        rw [hcomm (k + 1) w, ← (f (k + 1)).map_add]
        exact congrArg (f (k + 1)).toFun hw)
    let G : AbHom (Homology D (k + 1)) (Homology C (k + 1)) :=
      abQuotLift (AbHom.comp (abQuotMk _ _) gZ) (fun z₁ z₂ ⟨w, hw⟩ => by
        apply Quot.sound; apply AbCong.rel
        refine ⟨(g (k + 2)).toFun w, ?_⟩
        change (g (k + 1)).toFun z₁.1 =
          (C.obj (k + 1)).add ((g (k + 1)).toFun z₂.1) ((C.d (k + 1)).toFun ((g (k + 2)).toFun w))
        rw [hcomm_g (k + 1) w, ← (g (k + 1)).map_add]
        exact congrArg (g (k + 1)).toFun hw)
    refine ⟨F, G, (abHom_ext fun a => ?_).down, (abHom_ext fun b => ?_).down⟩
    · induction a using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (Subtype.ext (congrArg (fun m => m.toFun z.1) (hgf (k + 1))))
    · induction b using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (Subtype.ext (congrArg (fun m => m.toFun z.1) (hfg (k + 1))))

private theorem equiv_BoundaryRel (C : ChainCx) (n : Nat) :
    Equivalence (BoundaryRel C n) where
  refl z := ⟨(C.obj (n + 1)).zero, by rw [(C.d n).map_zero, (C.obj n).add_zero]⟩
  symm := fun ⟨w, hw⟩ => ⟨(C.obj (n + 1)).neg w, by
    rw [hw, (C.d n).map_neg, (C.obj n).add_assoc, ab_add_right_neg, (C.obj n).add_zero]⟩
  trans := fun ⟨w1, hw1⟩ ⟨w2, hw2⟩ => ⟨(C.obj (n + 1)).add w2 w1, by
    rw [hw1, hw2, (C.d n).map_add, (C.obj n).add_assoc]⟩

private theorem abCong_boundaryRel_imp (C : ChainCx) (n : Nat) {x y : (Cycles C n).Carrier}
    (h : AbCong (Cycles C n) (BoundaryRel C n) x y) : BoundaryRel C n x y := by
  induction h with
  | rel hr => exact hr
  | refl a => exact (equiv_BoundaryRel C n).refl a
  | symm _ ih => exact (equiv_BoundaryRel C n).symm ih
  | trans _ _ ih1 ih2 => exact (equiv_BoundaryRel C n).trans ih1 ih2
  | add_congr _ _ ih1 ih2 =>
    rcases ih1 with ⟨wa, hwa⟩
    rcases ih2 with ⟨wb, hwb⟩
    refine ⟨(C.obj (n + 1)).add wa wb, ?_⟩
    rw [(cycleIncl C n).map_add, (cycleIncl C n).map_add, hwa, hwb, (C.d n).map_add,
      (C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.d n).toFun wa),
      (C.obj n).add_comm ((C.d n).toFun wa) ((cycleIncl C n).toFun _),
      (C.obj n).add_assoc ((cycleIncl C n).toFun _), ← (C.obj n).add_assoc]
  | neg_congr _ ih =>
    rcases ih with ⟨w, hw⟩
    refine ⟨(C.obj (n + 1)).neg w, ?_⟩
    rw [(cycleIncl C n).map_neg, (cycleIncl C n).map_neg, hw, (C.d n).map_neg]
    have hneg_add : ∀ (A : AbGroup) (u v : A.Carrier), A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
      intro A u v
      apply ab_add_left_cancel A (a := A.add u v)
      rw [ab_add_right_neg, A.add_assoc, ← A.add_assoc v, A.add_comm v (A.neg u),
        A.add_assoc (A.neg u), ab_add_right_neg, A.add_zero, ab_add_right_neg]
    exact hneg_add (C.obj n) _ _

private theorem homology_eq_iff (C : ChainCx) (n : Nat) (z₁ z₂ : (Cycles C n).Carrier) :
    (abQuotMk (Cycles C n) (BoundaryRel C n)).toFun z₁ =
      (abQuotMk (Cycles C n) (BoundaryRel C n)).toFun z₂ ↔
    BoundaryRel C n z₁ z₂ := by
  constructor
  · intro h
    let P : (Homology C n).Carrier → Prop := Quot.lift (fun x => BoundaryRel C n z₁ x) (fun _ _ hxy =>
      let hr := abCong_boundaryRel_imp C n hxy
      propext ⟨fun h1 => (equiv_BoundaryRel C n).trans h1 hr,
        fun h2 => (equiv_BoundaryRel C n).trans h2 ((equiv_BoundaryRel C n).symm hr)⟩)
    exact (congrArg P h).mp ((equiv_BoundaryRel C n).refl z₁)
  · intro h; exact Quot.sound (AbCong.rel h)

private theorem stalk_homologyPSh_iso {X : TopSpace} (C : PShChainCx X) (n : Nat) (x : X.Pt) :
    AbIso (stalk (homologyPSh C n) x) (Homology (stalkCx C x) n) := by
  -- Define `f : stalk (homologyPSh C n) x → Homology (stalkCx C x) n`
  let fAt (U : { U : X.Open // X.mem x U }) :
      AbHom (Homology (C.eval U.1) n) (Homology (stalkCx C x) n) :=
    match n with
    | 0 =>
      abQuotLift (AbHom.comp (abQuotMk _ _) (stalkIn (C.obj 0) x U.1 U.2)) (fun z₁ z₂ ⟨w, hw⟩ => by
        apply Quot.sound; apply AbCong.rel
        refine ⟨(stalkIn (C.obj 1) x U.1 U.2).toFun w, ?_⟩
        exact (congrArg (stalkIn (C.obj 0) x U.1 U.2).toFun hw).trans
          ((stalkIn (C.obj 0) x U.1 U.2).map_add _ _))
    | k + 1 =>
      abQuotLift (AbHom.comp (abQuotMk _ _)
        { toFun := fun z => ⟨(stalkIn (C.obj (k + 1)) x U.1 U.2).toFun z.1,
            (congrArg (stalkIn (C.obj k) x U.1 U.2).toFun z.2).trans
              (stalkIn (C.obj k) x U.1 U.2).map_zero⟩
          map_zero := Subtype.ext (stalkIn (C.obj (k + 1)) x U.1 U.2).map_zero
          map_add := fun a b => Subtype.ext ((stalkIn (C.obj (k + 1)) x U.1 U.2).map_add a.1 b.1)
          map_neg := fun a => Subtype.ext ((stalkIn (C.obj (k + 1)) x U.1 U.2).map_neg a.1) })
        (fun z₁ z₂ ⟨w, hw⟩ => by
          apply Quot.sound; apply AbCong.rel
          refine ⟨(stalkIn (C.obj (k + 2)) x U.1 U.2).toFun w, ?_⟩
          exact (congrArg (stalkIn (C.obj (k + 1)) x U.1 U.2).toFun hw).trans
            ((stalkIn (C.obj (k + 1)) x U.1 U.2).map_add _ _))
  have hfAt_res : ∀ {U V : { U : X.Open // X.mem x U }} (hVU : X.le V.1 U.1)
      (a : (Homology (C.eval U.1) n).Carrier),
      (fAt U).toFun a = (fAt V).toFun (((homologyPSh C n).res hVU).toFun a) := by
    intro U V hVU a
    cases n with
    | zero =>
      induction a using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (stalkIn_res (C.obj 0) hVU x V.2 z).down
    | succ k =>
      induction a using Quot.ind with | _ z =>
      exact congrArg (Quot.mk _) (Subtype.ext (stalkIn_res (C.obj (k + 1)) hVU x V.2 z.1).down)
  let f : AbHom (stalk (homologyPSh C n) x) (Homology (stalkCx C x) n) := {
    toFun := Quot.lift (fun p => (fAt p.1).toFun p.2) (fun p q ⟨W, h1, h2, h⟩ =>
      (hfAt_res h1 p.2).trans ((congrArg (fAt W).toFun h).trans (hfAt_res h2 q.2).symm))
    map_zero := (fAt ⟨X.top, X.mem_top x⟩).map_zero
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      let W : { U : X.Open // X.mem x U } :=
        ⟨X.inter p.1.1 q.1.1, (X.mem_inter x p.1.1 q.1.1).2 ⟨p.1.2, q.1.2⟩⟩
      have h1 : X.le W.1 p.1.1 := fun y hy => ((X.mem_inter y p.1.1 q.1.1).1 hy).1
      have h2 : X.le W.1 q.1.1 := fun y hy => ((X.mem_inter y p.1.1 q.1.1).1 hy).2
      exact ((fAt W).map_add (((homologyPSh C n).res h1).toFun p.2) (((homologyPSh C n).res h2).toFun q.2)).trans
        ((hfAt_res h1 p.2).symm ▸ (hfAt_res h2 q.2).symm ▸ rfl)
    map_neg := fun a => by
      induction a using Quot.ind with | _ p =>
      exact (fAt p.1).map_neg p.2
  }
  refine ⟨f, isAbIso_of_bijective f ?_ ?_⟩
  · -- Injective
    intro a₁ a₂ heq
    induction a₁ using Quot.ind with | _ p₁ =>
    induction a₂ using Quot.ind with | _ p₂ =>
    rcases p₁ with ⟨U₁, c₁⟩
    rcases p₂ with ⟨U₂, c₂⟩
    induction c₁ using Quot.ind with | _ z₁ =>
    induction c₂ using Quot.ind with | _ z₂ =>
    have hbd : ∃ w : ((stalkCx C x).obj (n + 1)).Carrier,
        (stalkIn (C.obj n) x U₁.1 U₁.2).toFun ((cycleIncl (C.eval U₁.1) n).toFun z₁) =
        (stalk (C.obj n) x).add
          ((stalkIn (C.obj n) x U₂.1 U₂.2).toFun ((cycleIncl (C.eval U₂.1) n).toFun z₂))
          (((stalkCx C x).d n).toFun w) := by
      cases n with
      | zero => exact (homology_eq_iff (stalkCx C x) 0 _ _).1 heq
      | succ k => exact (homology_eq_iff (stalkCx C x) (k + 1) _ _).1 heq
    rcases hbd with ⟨w, hw⟩
    induction w using Quot.ind with | _ pw =>
    rcases pw with ⟨Uw, sw⟩
    let W12 : { U : X.Open // X.mem x U } :=
      ⟨X.inter U₁.1 U₂.1, (X.mem_inter x U₁.1 U₂.1).2 ⟨U₁.2, U₂.2⟩⟩
    let W : { U : X.Open // X.mem x U } :=
      ⟨X.inter W12.1 Uw.1, (X.mem_inter x W12.1 Uw.1).2 ⟨W12.2, Uw.2⟩⟩
    have hW1 : X.le W.1 U₁.1 := fun y hy =>
      ((X.mem_inter y U₁.1 U₂.1).1 ((X.mem_inter y W12.1 Uw.1).1 hy).1).1
    have hW2 : X.le W.1 U₂.1 := fun y hy =>
      ((X.mem_inter y U₁.1 U₂.1).1 ((X.mem_inter y W12.1 Uw.1).1 hy).1).2
    have hWw : X.le W.1 Uw.1 := fun y hy => ((X.mem_inter y W12.1 Uw.1).1 hy).2
    have hstalk_eq : (stalkIn (C.obj n) x W.1 W.2).toFun (((C.obj n).res hW1).toFun ((cycleIncl (C.eval U₁.1) n).toFun z₁)) =
        (stalkIn (C.obj n) x W.1 W.2).toFun ((C.obj n |>.sec W.1).add
          (((C.obj n).res hW2).toFun ((cycleIncl (C.eval U₂.1) n).toFun z₂))
          (((C.d n).app W.1).toFun (((C.obj (n + 1)).res hWw).toFun sw))) := by
      have e1 := (stalkIn_res (C.obj n) hW1 x W.2 ((cycleIncl (C.eval U₁.1) n).toFun z₁)).down.symm
      have e2 := (stalkIn_res (C.obj n) hW2 x W.2 ((cycleIncl (C.eval U₂.1) n).toFun z₂)).down
      have e3 := (stalkIn_res (C.obj n) hWw x W.2 (((C.d n).app Uw.1).toFun sw)).down
      have e4 : (stalkIn (C.obj n) x W.1 W.2).toFun (((C.obj n).res hWw).toFun (((C.d n).app Uw.1).toFun sw)) =
          (stalkIn (C.obj n) x W.1 W.2).toFun (((C.d n).app W.1).toFun (((C.obj (n + 1)).res hWw).toFun sw)) :=
        congrArg (stalkIn (C.obj n) x W.1 W.2).toFun ((C.d n).nat hWw sw)
      exact e1.trans (hw.trans ((e2 ▸ (e3.trans e4) ▸ rfl :
        (stalk (C.obj n) x).add _ _ = (stalk (C.obj n) x).add _ _).trans
        ((stalkIn (C.obj n) x W.1 W.2).map_add _ _).symm))
    rcases (colimIn_eq_iff (nbhdDirSystem (C.obj n) x) W W _ _).1 hstalk_eq with
      ⟨Z, hZ1, hZ2, hZeq⟩
    have hZU1 : X.le Z.1 U₁.1 := fun y hy => hW1 y (hZ1 y hy)
    have hZU2 : X.le Z.1 U₂.1 := fun y hy => hW2 y (hZ2 y hy)
    have hZUw : X.le Z.1 Uw.1 := fun y hy => hWw y (hZ2 y hy)
    have hZeq' : ((C.obj n).res hZU1).toFun ((cycleIncl (C.eval U₁.1) n).toFun z₁) =
        ((C.obj n).sec Z.1).add
          (((C.obj n).res hZU2).toFun ((cycleIncl (C.eval U₂.1) n).toFun z₂))
          (((C.d n).app Z.1).toFun (((C.obj (n + 1)).res hZUw).toFun sw)) := by
      have e1 := (C.obj n).res_comp hW1 hZ1 ((cycleIncl (C.eval U₁.1) n).toFun z₁)
      have e2 := (C.obj n).res_comp hW2 hZ2 ((cycleIncl (C.eval U₂.1) n).toFun z₂)
      have e3 := (C.obj (n + 1)).res_comp hWw hZ2 sw
      have e4 := ((C.obj n).res hZ2).map_add
        (((C.obj n).res hW2).toFun ((cycleIncl (C.eval U₂.1) n).toFun z₂))
        (((C.d n).app W.1).toFun (((C.obj (n + 1)).res hWw).toFun sw))
      have e5 := (C.d n).nat hZ2 (((C.obj (n + 1)).res hWw).toFun sw)
      exact e1.trans (hZeq.trans (e4.trans (e2.symm ▸ (e5.trans (congrArg ((C.d n).app Z.1).toFun e3.symm)) ▸ rfl)))
    apply Quot.sound
    refine ⟨Z, hZU1, hZU2, ?_⟩
    cases n with
    | zero =>
      apply Quot.sound; apply AbCong.rel
      exact ⟨((C.obj 1).res hZUw).toFun sw, hZeq'⟩
    | succ k =>
      apply Quot.sound; apply AbCong.rel
      exact ⟨((C.obj (k + 2)).res hZUw).toFun sw, hZeq'⟩
  · -- Surjective
    intro b
    induction b using Quot.ind with | _ z =>
    cases n with
    | zero =>
      induction z using Quot.ind with | _ p =>
      exact ⟨(stalkIn (homologyPSh C 0) x p.1.1 p.1.2).toFun (abQuotMk _ _ |>.toFun p.2), rfl⟩
    | succ k =>
      rcases z with ⟨zval, hz⟩
      induction zval using Quot.ind with | _ p =>
      rcases p with ⟨U, s⟩
      have h0 : (stalkIn (C.obj k) x U.1 U.2).toFun (((C.d k).app U.1).toFun s) =
          (stalkIn (C.obj k) x U.1 U.2).toFun ((C.obj k).sec U.1).zero := by
        rw [(stalkIn (C.obj k) x U.1 U.2).map_zero]
        exact hz
      rcases (colimIn_eq_iff (nbhdDirSystem (C.obj k) x) U U _ _).1 h0 with
        ⟨V, hVU, _, hVeq⟩
      have hVeq' : ((C.d k).app V.1).toFun (((C.obj (k + 1)).res hVU).toFun s) =
          ((C.obj k).sec V.1).zero :=
        ((C.d k).nat hVU s).symm.trans (hVeq.trans ((C.obj k).res _).map_zero)
      let zV : (Cycles (C.eval V.1) (k + 1)).Carrier := ⟨((C.obj (k + 1)).res hVU).toFun s, hVeq'⟩
      refine ⟨(stalkIn (homologyPSh C (k + 1)) x V.1 V.2).toFun (abQuotMk _ _ |>.toFun zV), ?_⟩
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      exact (stalkIn_res (C.obj (k + 1)) hVU x V.2 s).down.symm

private theorem part3_homology_stalk_iso (G : AbFunctor) (hG : PreservesFilteredColims G)
    (X : TopSpace) (P : PSh X) (n : Nat) (x : X.Pt) :
    AbIso (stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x)
          (Homology (G.mapCx (stalkCx (preFreeRes P) x)) n) := by
  have h1 : AbIso (stalk (sheafify (homologyPSh (preExtCx G (preFreeRes P)) n)) x)
      (stalk (homologyPSh (preExtCx G (preFreeRes P)) n) x) :=
    abIso_symm ⟨stalkMap (sheafifyUnit _) x, part1_stalkUnit_iso _ x⟩
  have h2 : AbIso (stalk (homologyPSh (preExtCx G (preFreeRes P)) n) x)
      (Homology (stalkCx (preExtCx G (preFreeRes P)) x) n) :=
    stalk_homologyPSh_iso (preExtCx G (preFreeRes P)) n x
  have h3 : AbIso (Homology (stalkCx (preExtCx G (preFreeRes P)) x) n)
      (Homology (G.mapCx (stalkCx (preFreeRes P) x)) n) := by
    refine homology_iso_of_cxIso
      (fun m => colimComp G (nbhdDirSystem ((preFreeRes P).obj m) x))
      (fun m => hG (nbhdDirSystem ((preFreeRes P).obj m) x)) ?_ n
    intro m a
    induction a using Quot.ind with | _ p =>
    rcases p with ⟨⟨U, hxU⟩, s⟩
    let s' : (G.obj (((preFreeRes P).obj (m + 1)).sec U)).Carrier := s
    have hc : AbHom.comp (stalkMap ((preFreeRes P).d m) x) (stalkIn ((preFreeRes P).obj (m + 1)) x U hxU) =
        AbHom.comp (stalkIn ((preFreeRes P).obj m) x U hxU) (((preFreeRes P).d m).app U) :=
      (abHom_ext fun _ => rfl).down
    exact (G.map_comp _ _ s').symm.trans ((congrArg (fun k => (G.map k).toFun s') hc).trans (G.map_comp _ _ s'))
  exact abIso_trans h1 (abIso_trans h2 h3)

/-! ### Part 4: Unbounded Derived Tensor Agreement & Global Dimension 1 -/

private theorem part4_tensor_preserves (M : AbGroup) :
    PreservesFilteredColims (tensorFunctor M) := by
  intro D
  let invFun : M.Carrier × (Colim D).Carrier → (Colim ((tensorFunctor M).mapDirSystem D)).Carrier :=
    fun p => Quot.lift (fun q => (colimIn ((tensorFunctor M).mapDirSystem D) q.1).toFun (tensorPure p.1 q.2))
      (fun q₁ q₂ ⟨k, h1, h2, hq⟩ => Quot.sound ⟨k, h1, h2, congrArg (tensorPure p.1) hq⟩) p.2
  let inv : AbHom (TensorAb M (Colim D)) (Colim ((tensorFunctor M).mapDirSystem D)) :=
    abQuotLift (freeAbLift invFun) (by
      intro x y h
      cases h with
      | add_left m₁ m₂ a =>
        induction a using Quot.ind with | _ q =>
        exact (congrArg (colimIn ((tensorFunctor M).mapDirSystem D) q.1).toFun
          (Quot.sound (.rel (.add_left m₁ m₂ q.2)))).trans
          ((colimIn ((tensorFunctor M).mapDirSystem D) q.1).map_add (tensorPure m₁ q.2) (tensorPure m₂ q.2))
      | add_right m a₁ a₂ =>
        induction a₁ using Quot.ind with | _ q₁ =>
        induction a₂ using Quot.ind with | _ q₂ =>
        let k := D.join q₁.1 q₂.1
        change (colimIn ((tensorFunctor M).mapDirSystem D) k).toFun
            (tensorPure m ((D.obj k).add ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2)
              ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2))) = _
        have hr : tensorPure m ((D.obj k).add ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2)
              ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)) =
            (TensorAb M (D.obj k)).add
              (tensorPure m ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2))
              (tensorPure m ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)) :=
          Quot.sound (.rel (.add_right m _ _))
        rw [hr]
        rfl)
  refine ⟨inv, (abHom_ext fun a => ?_).down, (abHom_ext fun b => ?_).down⟩
  · induction a using Quot.ind with | _ p =>
    rcases p with ⟨i, t⟩
    exact (abHom_eq_of_tensor
      (AbHom.comp inv (AbHom.comp (colimComp (tensorFunctor M) D) (colimIn ((tensorFunctor M).mapDirSystem D) i)))
      (colimIn ((tensorFunctor M).mapDirSystem D) i)
      (fun _ _ => rfl)).down t
  · exact (abHom_eq_of_tensor (AbHom.comp (colimComp (tensorFunctor M) D) inv) (AbHom.id _)
      (fun m a => by
        induction a using Quot.ind with | _ p => rfl)).down b

private theorem part4_sheafifyLTensorComp_iso {X : TopSpace} (R : TwoTermFreeRes)
    (C : ZPShChainCx X) (n : Int) : IsPShIso (sheafifyLTensorComp R C n) := by
  apply isPShIso_sheafifyMap_of_stalkIso
  intro x
  let P1 : PSh X := preExt (tensorFunctor (FreeAb R.I0)) (C.obj n)
  let P2 : PSh X := preExt (tensorFunctor (FreeAb R.I1)) (C.obj (n - 1))
  let Q1 : PSh X := preExt (tensorFunctor (FreeAb R.I0)) (sheafify (C.obj n))
  let Q2 : PSh X := preExt (tensorFunctor (FreeAb R.I1)) (sheafify (C.obj (n - 1)))
  let splitP : AbHom (stalk ((preLTensorZCx R C).obj n) x) (ProdAb (stalk P1 x) (stalk P2 x)) := {
    toFun := Quot.lift (fun p => ((stalkIn P1 x p.1.1 p.1.2).toFun p.2.1,
        (stalkIn P2 x p.1.1 p.1.2).toFun p.2.2))
      (fun p q ⟨W, h1, h2, h⟩ => Prod.ext
        (Quot.sound ⟨W, h1, h2, congrArg Prod.fst h⟩)
        (Quot.sound ⟨W, h1, h2, congrArg Prod.snd h⟩))
    map_zero := rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q => rfl
    map_neg := fun a => by
      induction a using Quot.ind with | _ p => rfl
  }
  let splitQ : AbHom (stalk ((preLTensorZCx R (sheafifyZCx C)).obj n) x)
      (ProdAb (stalk Q1 x) (stalk Q2 x)) := {
    toFun := Quot.lift (fun p => ((stalkIn Q1 x p.1.1 p.1.2).toFun p.2.1,
        (stalkIn Q2 x p.1.1 p.1.2).toFun p.2.2))
      (fun p q ⟨W, h1, h2, h⟩ => Prod.ext
        (Quot.sound ⟨W, h1, h2, congrArg Prod.fst h⟩)
        (Quot.sound ⟨W, h1, h2, congrArg Prod.snd h⟩))
    map_zero := rfl
    map_add := fun a b => by
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q => rfl
    map_neg := fun a => by
      induction a using Quot.ind with | _ p => rfl
  }
  have hsplit_iso : ∀ (D : ZPShChainCx X),
      IsAbIso (show AbHom (stalk ((preLTensorZCx R D).obj n) x)
        (ProdAb (stalk (preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)) x)
                (stalk (preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))) x)) from {
          toFun := Quot.lift (fun p => ((stalkIn _ x p.1.1 p.1.2).toFun p.2.1,
              (stalkIn _ x p.1.1 p.1.2).toFun p.2.2))
            (fun p q ⟨W, h1, h2, h⟩ => Prod.ext
              (Quot.sound ⟨W, h1, h2, congrArg Prod.fst h⟩)
              (Quot.sound ⟨W, h1, h2, congrArg Prod.snd h⟩))
          map_zero := rfl
          map_add := fun a b => by
            induction a using Quot.ind with | _ p =>
            induction b using Quot.ind with | _ q => rfl
          map_neg := fun a => by
            induction a using Quot.ind with | _ p => rfl }) := by
    intro D
    apply isAbIso_of_bijective
    · intro a₁ a₂ heq
      induction a₁ using Quot.ind with | _ p₁ =>
      induction a₂ using Quot.ind with | _ p₂ =>
      have h1 := (colimIn_eq_iff (nbhdDirSystem (preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)) x)
        p₁.1 p₂.1 p₁.2.1 p₂.2.1).1 (congrArg Prod.fst heq)
      have h2 := (colimIn_eq_iff (nbhdDirSystem (preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))) x)
        p₁.1 p₂.1 p₁.2.2 p₂.2.2).1 (congrArg Prod.snd heq)
      rcases h1 with ⟨W1, h1a, h1b, eq1⟩
      rcases h2 with ⟨W2, h2a, h2b, eq2⟩
      let W : { U : X.Open // X.mem x U } :=
        ⟨X.inter W1.1 W2.1, (X.mem_inter x W1.1 W2.1).2 ⟨W1.2, W2.2⟩⟩
      have hWW1 : X.le W.1 W1.1 := fun y hy => ((X.mem_inter y W1.1 W2.1).1 hy).1
      have hWW2 : X.le W.1 W2.1 := fun y hy => ((X.mem_inter y W1.1 W2.1).1 hy).2
      apply Quot.sound
      refine ⟨W, fun y hy => h1a y (hWW1 y hy), fun y hy => h1b y (hWW1 y hy), Prod.ext ?_ ?_⟩
      · have e1 := congrArg ((preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)).res hWW1).toFun eq1
        exact ((preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)).res_comp h1a hWW1 p₁.2.1).trans
          (e1.trans ((preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)).res_comp h1b hWW1 p₂.2.1).symm)
      · have e2 := congrArg ((preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))).res hWW2).toFun eq2
        exact ((preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))).res_comp h2a hWW2 p₁.2.2).trans
          (e2.trans ((preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))).res_comp h2b hWW2 p₂.2.2).symm)
    · rintro ⟨b1, b2⟩
      induction b1 using Quot.ind with | _ p1 =>
      induction b2 using Quot.ind with | _ p2 =>
      let W : { U : X.Open // X.mem x U } :=
        ⟨X.inter p1.1.1 p2.1.1, (X.mem_inter x p1.1.1 p2.1.1).2 ⟨p1.1.2, p2.1.2⟩⟩
      have hW1 : X.le W.1 p1.1.1 := fun y hy => ((X.mem_inter y p1.1.1 p2.1.1).1 hy).1
      have hW2 : X.le W.1 p2.1.1 := fun y hy => ((X.mem_inter y p1.1.1 p2.1.1).1 hy).2
      refine ⟨(stalkIn ((preLTensorZCx R D).obj n) x W.1 W.2).toFun
        (((preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)).res hW1).toFun p1.2,
         ((preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))).res hW2).toFun p2.2),
        Prod.ext
          (stalkIn_res (preExt (tensorFunctor (FreeAb R.I0)) (D.obj n)) hW1 x W.2 p1.2).down.symm
          (stalkIn_res (preExt (tensorFunctor (FreeAb R.I1)) (D.obj (n - 1))) hW2 x W.2 p2.2).down.symm⟩
  have h1 : IsAbIso (stalkMap (preExtMap (tensorFunctor (FreeAb R.I0)) (sheafifyUnit (C.obj n))) x) :=
    stalkMap_preExtMap_unit_iso (tensorFunctor (FreeAb R.I0)) (part4_tensor_preserves _) (C.obj n) x
  have h2 : IsAbIso (stalkMap (preExtMap (tensorFunctor (FreeAb R.I1)) (sheafifyUnit (C.obj (n - 1)))) x) :=
    stalkMap_preExtMap_unit_iso (tensorFunctor (FreeAb R.I1)) (part4_tensor_preserves _) (C.obj (n - 1)) x
  let prodMap : AbHom (ProdAb (stalk P1 x) (stalk P2 x)) (ProdAb (stalk Q1 x) (stalk Q2 x)) := {
    toFun := fun p =>
      ((stalkMap (preExtMap (tensorFunctor (FreeAb R.I0)) (sheafifyUnit (C.obj n))) x).toFun p.1,
       (stalkMap (preExtMap (tensorFunctor (FreeAb R.I1)) (sheafifyUnit (C.obj (n - 1)))) x).toFun p.2)
    map_zero := Prod.ext (stalkMap _ x).map_zero (stalkMap _ x).map_zero
    map_add := fun a b => Prod.ext ((stalkMap _ x).map_add a.1 b.1) ((stalkMap _ x).map_add a.2 b.2)
    map_neg := fun a => Prod.ext ((stalkMap _ x).map_neg a.1) ((stalkMap _ x).map_neg a.2)
  }
  have hprod_iso : IsAbIso prodMap := by
    rcases h1 with ⟨g1, hg1f, hf1g⟩
    rcases h2 with ⟨g2, hg2f, hf2g⟩
    refine ⟨{
      toFun := fun q => (g1.toFun q.1, g2.toFun q.2)
      map_zero := Prod.ext g1.map_zero g2.map_zero
      map_add := fun a b => Prod.ext (g1.map_add a.1 b.1) (g2.map_add a.2 b.2)
      map_neg := fun a => Prod.ext (g1.map_neg a.1) (g2.map_neg a.2)
    }, (abHom_ext fun p => Prod.ext (congrArg (fun m => m.toFun p.1) hg1f)
          (congrArg (fun m => m.toFun p.2) hg2f)).down,
       (abHom_ext fun q => Prod.ext (congrArg (fun m => m.toFun q.1) hf1g)
          (congrArg (fun m => m.toFun q.2) hf2g)).down⟩
  refine isAbIso_of_comp_eq _ splitP splitQ prodMap (hsplit_iso C) (hsplit_iso (sheafifyZCx C)) hprod_iso ?_
  intro a
  induction a using Quot.ind with | _ p => rfl

private theorem part4_gldim1 (R : TwoTermFreeRes) (A : AbGroup) (n : Int) (hn : 2 ≤ n) :
    IsZeroAb (ZHomology (LTensorZCx R (ZCxOfAb A)) n) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hzero_tensor : ∀ (M B : AbGroup), IsZeroAb B → IsZeroAb (TensorAb M B) := fun M B hB t =>
    (abHom_eq_of_tensor (AbHom.id (TensorAb M B)) (AbHom.zero _ _)
      (fun m b => by rw [hB b]; exact (tensorPure_zero_right m).down)).down t
  have hzero_obj : ∀ (k : Int), k ≠ 0 → IsZeroAb ((ZCxOfAb A).obj k) := by
    intro k hk
    dsimp only [IsZeroAb, ZCxOfAb]
    rw [if_neg hk]
    intro b; cases b; rfl
  intro h
  induction h using Quot.ind with | _ z =>
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  exact Prod.ext (hzero_tensor _ _ (hzero_obj n hn0) z.1.1)
    (hzero_tensor _ _ (hzero_obj (n - 1) hn1) z.1.2)

/-! ### Part 5: Non-Additive Witness (`Sym²`) -/

private def ZMod2Ab : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide

private def ZMod2CubeAb : AbGroup :=
  ProdAb ZMod2Ab (ProdAb ZMod2Ab ZMod2Ab)

private def IntAb : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private theorem part5_sym2_not_additive : ¬ IsAdditiveFunctor sym2Functor := by
  intro hadd
  rcases hadd IntAb IntAb with ⟨f, g, hgf, hfg⟩
  -- Define surjective hom `φ : Sym2Ab (ProdAb IntAb IntAb) → ZMod2CubeAb`
  let parity : Int → Bool := fun k => decide (k % 2 ≠ 0)
  have hpar_add : ∀ a b : Int, parity (a + b) = xor (parity a) (parity b) := by
    intro a b; dsimp only [parity]
    have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
    rw [h]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  have hpar_mul : ∀ a b : Int, parity (a * b) = (parity a && parity b) := by
    intro a b; dsimp only [parity]
    have h : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    rw [h]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  let φ : AbHom (Sym2Ab (ProdAb IntAb IntAb)) ZMod2CubeAb :=
    abQuotLift (freeAbLift (fun (p : (Int × Int) × (Int × Int)) =>
      (parity (p.1.1 * p.2.1),
       (parity (p.1.1 * p.2.2 + p.1.2 * p.2.1),
        parity (p.1.2 * p.2.2))))) (by
      intro x y h
      cases h with
      | add_left a₁ a₂ b =>
        let x1 : Int := a₁.1; let y1 : Int := a₁.2
        let x2 : Int := a₂.1; let y2 : Int := a₂.2
        let xb : Int := b.1; let yb : Int := b.2
        apply Prod.ext
        · change parity (Int.add x1 x2 * xb) = xor (parity (x1 * xb)) (parity (x2 * xb))
          exact (congrArg parity (Int.add_mul x1 x2 xb)).trans (hpar_add _ _)
        · apply Prod.ext
          · change parity (Int.add x1 x2 * yb + Int.add y1 y2 * xb) =
              xor (parity (x1 * yb + y1 * xb)) (parity (x2 * yb + y2 * xb))
            have heq : Int.add x1 x2 * yb + Int.add y1 y2 * xb =
                (x1 * yb + y1 * xb) + (x2 * yb + y2 * xb) := by
              change (x1 + x2) * yb + (y1 + y2) * xb = _
              rw [Int.add_mul, Int.add_mul, Int.add_assoc, ← Int.add_assoc (x2 * yb),
                Int.add_comm (x2 * yb) (y1 * xb), Int.add_assoc (y1 * xb), ← Int.add_assoc]
            rw [heq, hpar_add]
          · change parity (Int.add y1 y2 * yb) = xor (parity (y1 * yb)) (parity (y2 * yb))
            exact (congrArg parity (Int.add_mul y1 y2 yb)).trans (hpar_add _ _)
      | add_right a b₁ b₂ =>
        let xa : Int := a.1; let ya : Int := a.2
        let x1 : Int := b₁.1; let y1 : Int := b₁.2
        let x2 : Int := b₂.1; let y2 : Int := b₂.2
        apply Prod.ext
        · change parity (xa * Int.add x1 x2) = xor (parity (xa * x1)) (parity (xa * x2))
          exact (congrArg parity (Int.mul_add xa x1 x2)).trans (hpar_add _ _)
        · apply Prod.ext
          · change parity (xa * Int.add y1 y2 + ya * Int.add x1 x2) =
              xor (parity (xa * y1 + ya * x1)) (parity (xa * y2 + ya * x2))
            have heq : xa * Int.add y1 y2 + ya * Int.add x1 x2 =
                (xa * y1 + ya * x1) + (xa * y2 + ya * x2) := by
              change xa * (y1 + y2) + ya * (x1 + x2) = _
              rw [Int.mul_add, Int.mul_add, Int.add_assoc, ← Int.add_assoc (xa * y2),
                Int.add_comm (xa * y2) (ya * x1), Int.add_assoc (ya * x1), ← Int.add_assoc]
            rw [heq, hpar_add]
          · change parity (ya * Int.add y1 y2) = xor (parity (ya * y1)) (parity (ya * y2))
            exact (congrArg parity (Int.mul_add ya y1 y2)).trans (hpar_add _ _)
      | swap a b =>
        let xa : Int := a.1; let ya : Int := a.2
        let xb : Int := b.1; let yb : Int := b.2
        apply Prod.ext
        · change parity (xa * xb) = parity (xb * xa); rw [Int.mul_comm]
        · apply Prod.ext
          · change parity (xa * yb + ya * xb) = parity (xb * ya + yb * xa)
            rw [Int.add_comm, Int.mul_comm xb ya, Int.mul_comm yb xa]
          · change parity (ya * yb) = parity (yb * ya); rw [Int.mul_comm])
  -- `ψ := φ ∘ g : ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb) → ZMod2CubeAb` is surjective!
  let ψ : AbHom (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)) ZMod2CubeAb := AbHom.comp φ g
  have hψ_surj : ∀ c : ZMod2CubeAb.Carrier, ∃ p, ψ.toFun p = c := by
    intro c
    -- First show `φ` is surjective
    have hφ_surj : ∀ (b1 b2 b3 : Bool), ∃ s, φ.toFun s = (b1, b2, b3) := by
      intro b1 b2 b3
      let s1 : (Sym2Ab (ProdAb IntAb IntAb)).Carrier :=
        if b1 then sym2Pure ((1 : Int), (0 : Int)) ((1 : Int), (0 : Int)) else (Sym2Ab _).zero
      let s2 : (Sym2Ab (ProdAb IntAb IntAb)).Carrier :=
        if b2 then sym2Pure ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int)) else (Sym2Ab _).zero
      let s3 : (Sym2Ab (ProdAb IntAb IntAb)).Carrier :=
        if b3 then sym2Pure ((0 : Int), (1 : Int)) ((0 : Int), (1 : Int)) else (Sym2Ab _).zero
      refine ⟨(Sym2Ab _).add s1 ((Sym2Ab _).add s2 s3), ?_⟩
      rw [φ.map_add, φ.map_add]
      cases b1 <;> cases b2 <;> cases b3 <;> rfl
    rcases hφ_surj c.1 c.2.1 c.2.2 with ⟨s, hs⟩
    refine ⟨f.toFun s, ?_⟩
    exact (congrArg φ.toFun (congrArg (fun m => m.toFun s) hgf)).trans hs
  -- On the other hand, every element of `Sym2Ab IntAb` maps under any hom to `ZMod2CubeAb` into `{0, e}`!
  have hsym2Int_img : ∀ (h : AbHom (Sym2Ab IntAb) ZMod2CubeAb) (x : (Sym2Ab IntAb).Carrier),
      h.toFun x = ZMod2CubeAb.zero ∨ h.toFun x = h.toFun (sym2Pure (1 : Int) (1 : Int)) := by
    intro h x
    let e := h.toFun (sym2Pure (1 : Int) (1 : Int))
    have h2e : ZMod2CubeAb.add e e = ZMod2CubeAb.zero := by
      rcases e with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    have hneg_id : ∀ u : ZMod2CubeAb.Carrier, ZMod2CubeAb.neg u = u := fun _ => rfl
    have hmul : ∀ a b : Int, h.toFun (sym2Pure a b) =
        if parity (a * b) then e else ZMod2CubeAb.zero := by
      -- First prove `h (sym2Pure a 1) = if parity a then e else 0`
      have h1 : ∀ a : Int, h.toFun (sym2Pure a (1 : Int)) =
          if parity a then e else ZMod2CubeAb.zero := by
        have hnat : ∀ n : Nat, h.toFun (sym2Pure (n : Int) (1 : Int)) =
            if parity (n : Int) then e else ZMod2CubeAb.zero := by
          intro n
          induction n with
          | zero =>
            have hz : sym2Pure (A := IntAb) (0 : Int) (1 : Int) = (Sym2Ab IntAb).zero := by
              have h0 : sym2Pure (A := IntAb) (0 : Int) (1 : Int) =
                  (Sym2Ab IntAb).add (sym2Pure (A := IntAb) (0 : Int) (1 : Int))
                    (sym2Pure (A := IntAb) (0 : Int) (1 : Int)) :=
                Quot.sound (.rel (Sym2Rel.add_left (A := IntAb) (0 : Int) (0 : Int) (1 : Int)))
              exact ab_add_left_cancel (Sym2Ab IntAb) (a := sym2Pure (A := IntAb) (0 : Int) (1 : Int))
                (h0.symm.trans ((Sym2Ab IntAb).add_zero _).symm)
            exact (congrArg h.toFun hz).trans h.map_zero
          | succ k ih =>
            have hs : sym2Pure (A := IntAb) ((k + 1 : Nat) : Int) (1 : Int) =
                (Sym2Ab IntAb).add (sym2Pure (A := IntAb) (k : Int) (1 : Int))
                  (sym2Pure (A := IntAb) (1 : Int) (1 : Int)) :=
              Quot.sound (.rel (Sym2Rel.add_left (A := IntAb) (k : Int) (1 : Int) (1 : Int)))
            rw [hs, h.map_add, ih]
            have hp : parity ((k + 1 : Nat) : Int) = xor (parity (k : Int)) true := by
              have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
              rw [hk1, hpar_add]; rfl
            rw [hp]
            cases parity (k : Int)
            · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ZMod2CubeAb.zero_add]; rfl
            · simp only [Bool.true_xor, ↓reduceIte]; exact h2e
        intro a
        cases a with
        | ofNat n => exact hnat n
        | negSucc n =>
          have hneg : sym2Pure (A := IntAb) (Int.negSucc n) (1 : Int) =
              (Sym2Ab IntAb).neg (sym2Pure (A := IntAb) ((n + 1 : Nat) : Int) (1 : Int)) := by
            apply ab_add_left_cancel (Sym2Ab IntAb) (a := sym2Pure (A := IntAb) ((n + 1 : Nat) : Int) (1 : Int))
            rw [ab_add_right_neg]
            have hsum : (Sym2Ab IntAb).add (sym2Pure (A := IntAb) ((n + 1 : Nat) : Int) (1 : Int))
                (sym2Pure (A := IntAb) (Int.negSucc n) (1 : Int)) = sym2Pure (A := IntAb) (0 : Int) (1 : Int) := by
              have h0 : ((n + 1 : Nat) : Int) + Int.negSucc n = 0 := by omega
              rw [← h0]
              exact (Quot.sound (.rel (Sym2Rel.add_left (A := IntAb) ((n + 1 : Nat) : Int) (Int.negSucc n) (1 : Int)))).symm
            rw [hsum]
            have hz : sym2Pure (A := IntAb) (0 : Int) (1 : Int) = (Sym2Ab IntAb).zero := by
              have h0 : sym2Pure (A := IntAb) (0 : Int) (1 : Int) =
                  (Sym2Ab IntAb).add (sym2Pure (A := IntAb) (0 : Int) (1 : Int))
                    (sym2Pure (A := IntAb) (0 : Int) (1 : Int)) :=
                Quot.sound (.rel (Sym2Rel.add_left (A := IntAb) (0 : Int) (0 : Int) (1 : Int)))
              exact ab_add_left_cancel (Sym2Ab IntAb) (a := sym2Pure (A := IntAb) (0 : Int) (1 : Int))
                (h0.symm.trans ((Sym2Ab IntAb).add_zero _).symm)
            exact hz
          rw [hneg, h.map_neg, hneg_id, hnat (n + 1)]
          have hp : parity (Int.negSucc n) = parity ((n + 1 : Nat) : Int) := by
            dsimp only [parity]; congr 1; apply propext; omega
          rw [hp]
      intro a b
      have hnat : ∀ n : Nat, h.toFun (sym2Pure a (n : Int)) =
          if parity (a * (n : Int)) then e else ZMod2CubeAb.zero := by
        intro n
        induction n with
        | zero =>
          have hz : sym2Pure (A := IntAb) a (0 : Int) = (Sym2Ab IntAb).zero := by
            have h0 : sym2Pure (A := IntAb) a (0 : Int) =
                (Sym2Ab IntAb).add (sym2Pure (A := IntAb) a (0 : Int)) (sym2Pure (A := IntAb) a (0 : Int)) :=
              Quot.sound (.rel (Sym2Rel.add_right (A := IntAb) a (0 : Int) (0 : Int)))
            exact ab_add_left_cancel (Sym2Ab IntAb) (a := sym2Pure (A := IntAb) a (0 : Int))
              (h0.symm.trans ((Sym2Ab IntAb).add_zero _).symm)
          have h0' : h.toFun (sym2Pure (A := IntAb) a (0 : Int)) = ZMod2CubeAb.zero :=
            (congrArg h.toFun hz).trans h.map_zero
          change h.toFun (sym2Pure (A := IntAb) a (0 : Int)) =
            if parity (a * (0 : Int)) = true then e else ZMod2CubeAb.zero
          rw [Int.mul_zero]
          exact h0'
        | succ k ih =>
          have hs : sym2Pure (A := IntAb) a ((k + 1 : Nat) : Int) =
              (Sym2Ab IntAb).add (sym2Pure (A := IntAb) a (k : Int)) (sym2Pure (A := IntAb) a (1 : Int)) :=
            Quot.sound (.rel (Sym2Rel.add_right (A := IntAb) a (k : Int) (1 : Int)))
          rw [hs, h.map_add, ih, h1 a]
          have hp : parity (a * ((k + 1 : Nat) : Int)) = xor (parity (a * (k : Int))) (parity a) := by
            have hk1 : a * ((k + 1 : Nat) : Int) = a * (k : Int) + a := by
              have h1' : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
              rw [h1', Int.mul_add, Int.mul_one]
            rw [hk1, hpar_add]
          rw [hp]
          cases parity (a * (k : Int)) <;> cases parity a
          · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ZMod2CubeAb.zero_add]
          · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ZMod2CubeAb.zero_add]
          · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ZMod2CubeAb.add_zero]
          · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h2e
      cases b with
      | ofNat n => exact hnat n
      | negSucc n =>
        have hneg : sym2Pure a (Int.negSucc n) =
            (Sym2Ab IntAb).neg (sym2Pure a ((n + 1 : Nat) : Int)) := by
          apply ab_add_left_cancel (Sym2Ab IntAb) (a := sym2Pure a ((n + 1 : Nat) : Int))
          rw [ab_add_right_neg]
          have hsum : (Sym2Ab IntAb).add (sym2Pure a ((n + 1 : Nat) : Int))
              (sym2Pure a (Int.negSucc n)) = sym2Pure a (0 : Int) := by
            have h0 : ((n + 1 : Nat) : Int) + Int.negSucc n = 0 := by omega
            rw [← h0]
            exact (Quot.sound (.rel (Sym2Rel.add_right (A := IntAb) a ((n + 1 : Nat) : Int) (Int.negSucc n)))).symm
          rw [hsum]
          have hz : sym2Pure (A := IntAb) a (0 : Int) = (Sym2Ab IntAb).zero := by
            have h0 : sym2Pure (A := IntAb) a (0 : Int) =
                (Sym2Ab IntAb).add (sym2Pure (A := IntAb) a (0 : Int)) (sym2Pure (A := IntAb) a (0 : Int)) :=
              Quot.sound (.rel (Sym2Rel.add_right (A := IntAb) a (0 : Int) (0 : Int)))
            exact ab_add_left_cancel (Sym2Ab IntAb) (a := sym2Pure (A := IntAb) a (0 : Int))
              (h0.symm.trans ((Sym2Ab IntAb).add_zero _).symm)
          exact hz
        rw [hneg, h.map_neg, hneg_id, hnat (n + 1)]
        have hp : parity (a * Int.negSucc n) = parity (a * ((n + 1 : Nat) : Int)) := by
          rw [hpar_mul, hpar_mul]
          have hp2 : parity (Int.negSucc n) = parity ((n + 1 : Nat) : Int) := by
            dsimp only [parity]; congr 1; apply propext; omega
          rw [hp2]
        rw [hp]
    induction x using Quot.ind with | _ w =>
    induction w using Quot.ind with | _ t =>
    induction t with
    | zero => left; exact h.map_zero
    | of p =>
      let p1 : Int := p.1
      let p2 : Int := p.2
      have hp := hmul p1 p2
      cases hpar : parity (p1 * p2)
      · rw [hpar] at hp; left; exact hp
      · rw [hpar] at hp; right; exact hp
    | add s₁ s₂ ih1 ih2 =>
      let x₁ : (Sym2Ab IntAb).Carrier := Quot.mk _ (Quot.mk _ s₁)
      let x₂ : (Sym2Ab IntAb).Carrier := Quot.mk _ (Quot.mk _ s₂)
      change h.toFun ((Sym2Ab IntAb).add x₁ x₂) = _ ∨ h.toFun ((Sym2Ab IntAb).add x₁ x₂) = _
      rw [h.map_add]
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2 <;> rw [h1, h2]
      · left; exact ZMod2CubeAb.zero_add _
      · right; exact ZMod2CubeAb.zero_add _
      · right; exact ZMod2CubeAb.add_zero _
      · left; exact h2e
    | neg s ih =>
      let x₁ : (Sym2Ab IntAb).Carrier := Quot.mk _ (Quot.mk _ s)
      have heq : h.toFun ((Sym2Ab IntAb).neg x₁) = h.toFun x₁ :=
        (h.map_neg x₁).trans (hneg_id _)
      change h.toFun ((Sym2Ab IntAb).neg x₁) = _ ∨ h.toFun ((Sym2Ab IntAb).neg x₁) = _
      rw [heq]
      exact ih
  let ψ1 : AbHom (Sym2Ab IntAb) ZMod2CubeAb := {
    toFun := fun x => ψ.toFun (x, (Sym2Ab IntAb).zero)
    map_zero := ψ.map_zero
    map_add := fun a b => by
      have h : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).add (a, (Sym2Ab IntAb).zero) (b, (Sym2Ab IntAb).zero) =
          ((Sym2Ab IntAb).add a b, (Sym2Ab IntAb).zero) := by
        dsimp only [ProdAb]; exact Prod.ext rfl ((Sym2Ab IntAb).zero_add (Sym2Ab IntAb).zero)
      exact (congrArg ψ.toFun h.symm).trans (ψ.map_add (a, (Sym2Ab IntAb).zero) (b, (Sym2Ab IntAb).zero))
    map_neg := fun a => by
      have hz := (Sym2Ab IntAb).add_left_neg (Sym2Ab IntAb).zero
      rw [(Sym2Ab IntAb).add_zero] at hz
      have h : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).neg (a, (Sym2Ab IntAb).zero) =
          ((Sym2Ab IntAb).neg a, (Sym2Ab IntAb).zero) := by
        dsimp only [ProdAb]; exact Prod.ext rfl hz
      exact (congrArg ψ.toFun h.symm).trans (ψ.map_neg (a, (Sym2Ab IntAb).zero))
  }
  let ψ2 : AbHom (Sym2Ab IntAb) ZMod2CubeAb := {
    toFun := fun y => ψ.toFun ((Sym2Ab IntAb).zero, y)
    map_zero := ψ.map_zero
    map_add := fun a b => by
      have h : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).add ((Sym2Ab IntAb).zero, a) ((Sym2Ab IntAb).zero, b) =
          ((Sym2Ab IntAb).zero, (Sym2Ab IntAb).add a b) := by
        dsimp only [ProdAb]; exact Prod.ext ((Sym2Ab IntAb).zero_add (Sym2Ab IntAb).zero) rfl
      exact (congrArg ψ.toFun h.symm).trans (ψ.map_add ((Sym2Ab IntAb).zero, a) ((Sym2Ab IntAb).zero, b))
    map_neg := fun a => by
      have hz := (Sym2Ab IntAb).add_left_neg (Sym2Ab IntAb).zero
      rw [(Sym2Ab IntAb).add_zero] at hz
      have h : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).neg ((Sym2Ab IntAb).zero, a) =
          ((Sym2Ab IntAb).zero, (Sym2Ab IntAb).neg a) := by
        dsimp only [ProdAb]; exact Prod.ext hz rfl
      exact (congrArg ψ.toFun h.symm).trans (ψ.map_neg ((Sym2Ab IntAb).zero, a))
  }
  let e1 := ψ1.toFun (sym2Pure (1 : Int) (1 : Int))
  let e2 := ψ2.toFun (sym2Pure (1 : Int) (1 : Int))
  have hall : ∀ c : ZMod2CubeAb.Carrier,
      c = ZMod2CubeAb.zero ∨ c = e1 ∨ c = e2 ∨ c = ZMod2CubeAb.add e1 e2 := by
    intro c
    rcases hψ_surj c with ⟨⟨x, y⟩, hxy⟩
    have hsplit : ((x, y) : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).Carrier) =
        (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).add
          ((x, (Sym2Ab IntAb).zero) : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).Carrier)
          (((Sym2Ab IntAb).zero, y) : (ProdAb (Sym2Ab IntAb) (Sym2Ab IntAb)).Carrier) :=
      Prod.ext ((Sym2Ab IntAb).add_zero x).symm ((Sym2Ab IntAb).zero_add y).symm
    have hxy' : ZMod2CubeAb.add (ψ1.toFun x) (ψ2.toFun y) = c :=
      (ψ.map_add (x, (Sym2Ab IntAb).zero) ((Sym2Ab IntAb).zero, y)).symm.trans
        ((congrArg ψ.toFun hsplit.symm).trans hxy)
    rcases hsym2Int_img ψ1 x with hx | hx <;> rcases hsym2Int_img ψ2 y with hy | hy
    · left; rw [← hxy', hx, hy, ZMod2CubeAb.zero_add]
    · right; right; left; rw [← hxy', hx, hy, ZMod2CubeAb.zero_add]
    · right; left; rw [← hxy', hx, hy, ZMod2CubeAb.add_zero]
    · right; right; right; rw [← hxy', hx, hy]
  -- 8 elements of `Bool × Bool × Bool` cannot all lie in `{0, e1, e2, e1 + e2}`!
  have hcontra : ∀ (u1 u2 u3 v1 v2 v3 : Bool),
      ¬ (∀ c1 c2 c3 : Bool, (c1, c2, c3) = (false, false, false) ∨
        (c1, c2, c3) = (u1, u2, u3) ∨ (c1, c2, c3) = (v1, v2, v3) ∨
        (c1, c2, c3) = (xor u1 v1, xor u2 v2, xor u3 v3)) := by decide
  exact hcontra e1.1 e1.2.1 e1.2.2 e2.1 e2.2.1 e2.2.2 (fun c1 c2 c3 => hall (c1, c2, c3))

private theorem part5_sym2_preserves : PreservesFilteredColims sym2Functor := by
  intro D
  let invFun : (Colim D).Carrier × (Colim D).Carrier → (Colim (sym2Functor.mapDirSystem D)).Carrier :=
    fun p => quotLift2
      (fun q₁ q₂ =>
        let k := D.join q₁.1 q₂.1
        (colimIn (sym2Functor.mapDirSystem D) k).toFun
          (sym2Pure ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2)
                    ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)))
      (fun q₁ q₂ q₂' ⟨k, h1, h2, hq⟩ => by
        apply Quot.sound
        let m := D.join (D.join q₁.1 q₂.1) (D.join (D.join q₁.1 q₂'.1) k)
        have hm1 : D.le (D.join q₁.1 q₂.1) m := D.le_join_left _ _
        have hm2 : D.le (D.join q₁.1 q₂'.1) m := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
        have hmk : D.le k m := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
        refine ⟨m, hm1, hm2, ?_⟩
        change sym2Pure ((D.map hm1).toFun ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2))
            ((D.map hm1).toFun ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)) =
          sym2Pure ((D.map hm2).toFun ((D.map (D.le_join_left q₁.1 q₂'.1)).toFun q₁.2))
            ((D.map hm2).toFun ((D.map (D.le_join_right q₁.1 q₂'.1)).toFun q₂'.2))
        rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
        congr 1
        have hq' := congrArg (D.map hmk).toFun hq
        rw [← D.map_comp, ← D.map_comp] at hq'
        exact hq')
      (fun q₁ q₁' q₂ ⟨k, h1, h2, hq⟩ => by
        apply Quot.sound
        let m := D.join (D.join q₁.1 q₂.1) (D.join (D.join q₁'.1 q₂.1) k)
        have hm1 : D.le (D.join q₁.1 q₂.1) m := D.le_join_left _ _
        have hm2 : D.le (D.join q₁'.1 q₂.1) m := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
        have hmk : D.le k m := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
        refine ⟨m, hm1, hm2, ?_⟩
        change sym2Pure ((D.map hm1).toFun ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2))
            ((D.map hm1).toFun ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)) =
          sym2Pure ((D.map hm2).toFun ((D.map (D.le_join_left q₁'.1 q₂.1)).toFun q₁'.2))
            ((D.map hm2).toFun ((D.map (D.le_join_right q₁'.1 q₂.1)).toFun q₂.2))
        rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hq' := congrArg (D.map hmk).toFun hq
        rw [← D.map_comp, ← D.map_comp] at hq'
        rw [hq'])
      p.1 p.2
  let inv : AbHom (Sym2Ab (Colim D)) (Colim (sym2Functor.mapDirSystem D)) :=
    abQuotLift (freeAbLift invFun) (by
      intro x y h
      cases h with
      | add_left a₁ a₂ b =>
        induction a₁ using Quot.ind with | _ q₁ =>
        induction a₂ using Quot.ind with | _ q₂ =>
        induction b using Quot.ind with | _ qb =>
        let k1 := D.join (D.join q₁.1 q₂.1) qb.1
        let k2 := D.join (D.join q₁.1 qb.1) (D.join q₂.1 qb.1)
        let m := D.join k1 k2
        apply Quot.sound
        refine ⟨m, D.le_join_left k1 k2, D.le_join_right k1 k2, ?_⟩
        change sym2Pure ((D.map _).toFun ((D.map _).toFun ((D.obj _).add _ _)))
            ((D.map _).toFun ((D.map _).toFun qb.2)) =
          (Sym2Ab (D.obj m)).add
            (sym2Pure ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun q₁.2)))
                      ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun qb.2))))
            (sym2Pure ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun q₂.2)))
                      ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun qb.2))))
        have hq1 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_left (D.join q₁.1 q₂.1) qb.1)).toFun
                ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2)) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_left (D.join q₁.1 qb.1) (D.join q₂.1 qb.1))).toFun
                ((D.map (D.le_join_left q₁.1 qb.1)).toFun q₁.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hq2 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_left (D.join q₁.1 q₂.1) qb.1)).toFun
                ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_right (D.join q₁.1 qb.1) (D.join q₂.1 qb.1))).toFun
                ((D.map (D.le_join_left q₂.1 qb.1)).toFun q₂.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hqb1 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_right (D.join q₁.1 q₂.1) qb.1)).toFun qb.2) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_left (D.join q₁.1 qb.1) (D.join q₂.1 qb.1))).toFun
                ((D.map (D.le_join_right q₁.1 qb.1)).toFun qb.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hqb2 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_right (D.join q₁.1 q₂.1) qb.1)).toFun qb.2) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_right (D.join q₁.1 qb.1) (D.join q₂.1 qb.1))).toFun
                ((D.map (D.le_join_right q₂.1 qb.1)).toFun qb.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp]
        simp only [AbHom.map_add]
        rw [hq1, hq2]
        exact (Quot.sound (.rel (.add_left _ _ _))).trans
          (hqb1 ▸ hqb2 ▸ rfl)
      | add_right a b₁ b₂ =>
        induction a using Quot.ind with | _ qa =>
        induction b₁ using Quot.ind with | _ q₁ =>
        induction b₂ using Quot.ind with | _ q₂ =>
        let k1 := D.join qa.1 (D.join q₁.1 q₂.1)
        let k2 := D.join (D.join qa.1 q₁.1) (D.join qa.1 q₂.1)
        let m := D.join k1 k2
        apply Quot.sound
        refine ⟨m, D.le_join_left k1 k2, D.le_join_right k1 k2, ?_⟩
        change sym2Pure ((D.map _).toFun ((D.map _).toFun qa.2))
            ((D.map _).toFun ((D.map _).toFun ((D.obj _).add _ _))) =
          (Sym2Ab (D.obj m)).add
            (sym2Pure ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun qa.2)))
                      ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun q₁.2))))
            (sym2Pure ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun qa.2)))
                      ((D.map _).toFun ((D.map _).toFun ((D.map _).toFun q₂.2))))
        have hq1 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_right qa.1 (D.join q₁.1 q₂.1))).toFun
                ((D.map (D.le_join_left q₁.1 q₂.1)).toFun q₁.2)) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_left (D.join qa.1 q₁.1) (D.join qa.1 q₂.1))).toFun
                ((D.map (D.le_join_right qa.1 q₁.1)).toFun q₁.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hq2 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_right qa.1 (D.join q₁.1 q₂.1))).toFun
                ((D.map (D.le_join_right q₁.1 q₂.1)).toFun q₂.2)) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_right (D.join qa.1 q₁.1) (D.join qa.1 q₂.1))).toFun
                ((D.map (D.le_join_right qa.1 q₂.1)).toFun q₂.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hqa1 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_left qa.1 (D.join q₁.1 q₂.1))).toFun qa.2) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_left (D.join qa.1 q₁.1) (D.join qa.1 q₂.1))).toFun
                ((D.map (D.le_join_left qa.1 q₁.1)).toFun qa.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp]
        have hqa2 : (D.map (D.le_join_left k1 k2)).toFun
              ((D.map (D.le_join_left qa.1 (D.join q₁.1 q₂.1))).toFun qa.2) =
            (D.map (D.le_join_right k1 k2)).toFun
              ((D.map (D.le_join_right (D.join qa.1 q₁.1) (D.join qa.1 q₂.1))).toFun
                ((D.map (D.le_join_left qa.1 q₂.1)).toFun qa.2)) := by
          rw [← D.map_comp, ← D.map_comp, ← D.map_comp]
        simp only [AbHom.map_add]
        rw [hq1, hq2]
        exact (Quot.sound (.rel (.add_right _ _ _))).trans
          (hqa1 ▸ hqa2 ▸ rfl)
      | swap a b =>
        induction a using Quot.ind with | _ q₁ =>
        induction b using Quot.ind with | _ q₂ =>
        let m := D.join (D.join q₁.1 q₂.1) (D.join q₂.1 q₁.1)
        apply Quot.sound
        refine ⟨m, D.le_join_left _ _, D.le_join_right _ _, ?_⟩
        change sym2Pure ((D.map _).toFun ((D.map _).toFun q₁.2)) ((D.map _).toFun ((D.map _).toFun q₂.2)) =
          sym2Pure ((D.map _).toFun ((D.map _).toFun q₂.2)) ((D.map _).toFun ((D.map _).toFun q₁.2))
        simp only [← D.map_comp]
        exact Quot.sound (.rel (.swap _ _)))
  refine ⟨inv, (abHom_ext fun a => ?_).down, (abHom_ext fun b => ?_).down⟩
  · induction a using Quot.ind with | _ p =>
    rcases p with ⟨i, t⟩
    exact (abHom_eq_of_sym2
      (AbHom.comp inv (AbHom.comp (colimComp sym2Functor D) (colimIn (sym2Functor.mapDirSystem D) i)))
      (colimIn (sym2Functor.mapDirSystem D) i)
      (fun x y => Quot.sound ⟨D.join i i, D.le_refl _, D.le_join_left i i, by
        change (sym2Map (D.map (D.le_refl _))).toFun (sym2Pure _ _) =
          (sym2Map (D.map (D.le_join_left i i))).toFun (sym2Pure x y)
        change sym2Pure ((D.map _).toFun _) ((D.map _).toFun _) = sym2Pure _ _
        rw [D.map_id, D.map_id]⟩)).down t
  · exact (abHom_eq_of_sym2 (AbHom.comp (colimComp sym2Functor D) inv) (AbHom.id _)
      (fun a b => by
        induction a using Quot.ind with | _ p =>
        induction b using Quot.ind with | _ q =>
        change sym2Pure ((colimIn D _).toFun ((D.map (D.le_join_left p.1 q.1)).toFun p.2))
            ((colimIn D _).toFun ((D.map (D.le_join_right p.1 q.1)).toFun q.2)) =
          sym2Pure ((colimIn D p.1).toFun p.2) ((colimIn D q.1).toFun q.2)
        have h1 : (colimIn D (D.join p.1 q.1)).toFun ((D.map (D.le_join_left p.1 q.1)).toFun p.2) =
            (colimIn D p.1).toFun p.2 :=
          Quot.sound ⟨D.join p.1 q.1, D.le_refl _, D.le_join_left p.1 q.1, D.map_id _ _⟩
        have h2 : (colimIn D (D.join p.1 q.1)).toFun ((D.map (D.le_join_right p.1 q.1)).toFun q.2) =
            (colimIn D q.1).toFun q.2 :=
          Quot.sound ⟨D.join p.1 q.1, D.le_refl _, D.le_join_right p.1 q.1, D.map_id _ _⟩
        rw [h1, h2])).down b

/-! ### Part 6: Sharpness Counterexample (`CountableProd`) -/

private theorem part6_exact : IsExactFunctor countableProdFunctor := by
  intro A B C f g ⟨hinj, ⟨hgf, hex⟩, hsurj⟩
  refine ⟨fun s₁ s₂ h => funext fun n => hinj _ _ (congrFun h n),
    ⟨fun s => funext fun n => hgf (s n), fun s hs => ?_⟩,
    fun t => ⟨fun n => Classical.choose (hsurj (t n)),
      funext fun n => Classical.choose_spec (hsurj (t n))⟩⟩
  refine ⟨fun n => Classical.choose (hex (s n) (congrFun hs n)),
    funext fun n => Classical.choose_spec (hex (s n) (congrFun hs n))⟩

private theorem part6_additive : IsAdditiveFunctor countableProdFunctor := by
  intro A B
  refine ⟨{
    toFun := fun s => (fun n => (s n).1, fun n => (s n).2)
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_neg := fun _ => rfl
  }, {
    toFun := fun p n => (p.1 n, p.2 n)
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_neg := fun _ => rfl
  }, (abHom_ext fun _ => rfl).down, (abHom_ext fun _ => rfl).down⟩

private def finSuppDirSystem : DirSystem where
  Idx := Nat
  i0 := 0
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  join := max
  le_join_left := Nat.le_max_left
  le_join_right := Nat.le_max_right
  obj := fun k => {
    Carrier := { f : Nat → Int // ∀ m, k ≤ m → f m = 0 }
    zero := ⟨fun _ => 0, fun _ _ => rfl⟩
    add := fun a b => ⟨fun m => a.1 m + b.1 m, fun m hm => by dsimp only; rw [a.2 m hm, b.2 m hm]; rfl⟩
    neg := fun a => ⟨fun m => -a.1 m, fun m hm => by dsimp only; rw [a.2 m hm]; rfl⟩
    add_assoc := fun a b c => Subtype.ext (funext fun m => Int.add_assoc (a.1 m) (b.1 m) (c.1 m))
    zero_add := fun a => Subtype.ext (funext fun m => Int.zero_add (a.1 m))
    add_zero := fun a => Subtype.ext (funext fun m => Int.add_zero (a.1 m))
    add_left_neg := fun a => Subtype.ext (funext fun m => Int.add_left_neg (a.1 m))
    add_comm := fun a b => Subtype.ext (funext fun m => Int.add_comm (a.1 m) (b.1 m))
  }
  map := fun {i j} hij => {
    toFun := fun a => ⟨a.1, fun m hm => a.2 m (Nat.le_trans hij hm)⟩
    map_zero := Subtype.ext rfl
    map_add := fun _ _ => Subtype.ext rfl
    map_neg := fun _ => Subtype.ext rfl
  }
  map_id := fun _ _ => Subtype.ext rfl
  map_comp := fun _ _ _ => Subtype.ext rfl

private theorem part6_not_preserves : ¬ PreservesFilteredColims countableProdFunctor := by
  intro hpres
  rcases hpres finSuppDirSystem with ⟨g, _, hfg⟩
  let δ (n : Nat) : (finSuppDirSystem.obj (n + 1)).Carrier :=
    ⟨fun m => if m = n then 1 else 0, fun m hm => if_neg (by omega)⟩
  let s : (CountableProdAb (Colim finSuppDirSystem)).Carrier :=
    fun n => (colimIn finSuppDirSystem (n + 1)).toFun (δ n)
  have hs := congrArg (fun m => m.toFun s) hfg
  have hrep : ∃ (k : Nat) (fam : (CountableProdAb (finSuppDirSystem.obj k)).Carrier),
      g.toFun s = Quot.mk (ColimRel (countableProdFunctor.mapDirSystem finSuppDirSystem)) ⟨k, fam⟩ := by
    induction g.toFun s using Quot.ind with | _ p =>
    exact ⟨p.1, p.2, rfl⟩
  rcases hrep with ⟨k, fam, hgs⟩
  have hk := congrFun hs k
  change ((colimComp countableProdFunctor finSuppDirSystem).toFun (g.toFun s)) k =
    (colimIn finSuppDirSystem (k + 1)).toFun (δ k) at hk
  rw [hgs] at hk
  change (colimIn finSuppDirSystem k).toFun (fam k) =
    (colimIn finSuppDirSystem (k + 1)).toFun (δ k) at hk
  rcases (colimIn_eq_iff finSuppDirSystem k (k + 1) (fam k) (δ k)).1 hk with ⟨m, _, _, hm⟩
  have hval := congrFun (congrArg Subtype.val hm) k
  change (fam k).1 k = if k = k then (1 : Int) else 0 at hval
  rw [(fam k).2 k (Nat.le_refl k), if_pos rfl] at hval
  exact absurd hval (by decide)

private theorem part6_not_sheafifyComp_iso :
    ¬ IsPShIso (sheafifyComp countableProdFunctor TailSumPSh) := by
  intro hiso
  rcases hiso NatInfSpace.top with ⟨g, _, hfg⟩
  -- For each `m : Nat`, build a section `σ m ∈ (sheafify TailSumPSh).sec top` supported at `some m`
  let singleOpen (m : Nat) : NatInfOpen := ⟨false, 0, fun k => decide (k = m)⟩
  let σ_sec (m : Nat) : (FinSuppInt (singleOpen m)).Carrier :=
    ⟨fun k => if k = m then 1 else 0,
      ⟨m + 1, fun k hk => if_neg (by omega)⟩,
      fun k hk => by
        dsimp only [singleOpen, NatInfOpen.memBool] at hk
        exact if_neg (by intro h; subst h; simp at hk),
      fun hi => Bool.noConfusion hi⟩
  let σ (m : Nat) : ((sheafify TailSumPSh).sec NatInfSpace.top).Carrier :=
    ⟨fun x _ => match x with
      | none => (stalk TailSumPSh none).zero
      | some k => if hkm : k = m then
          (stalkIn TailSumPSh (some m) (singleOpen m) (by simp [NatInfSpace, singleOpen, NatInfOpen.memBool])).toFun (σ_sec m)
          |> (hkm ▸ ·)
        else (stalk TailSumPSh (some k)).zero,
     fun x _ => by
       cases x with
       | none =>
         let V : NatInfOpen := ⟨true, m + 1, fun _ => false⟩
         refine ⟨V, fun _ _ => NatInfSpace.mem_top _, rfl, (FinSuppInt V).zero, fun y hy => ?_⟩
         cases y with
         | none => exact ((stalkIn TailSumPSh none V hy).map_zero).symm
         | some k =>
           have hkm : k ≠ m := by
             dsimp only [NatInfSpace, V, NatInfOpen.memBool] at hy
             intro heq; subst heq; simp at hy; omega
           dsimp only; rw [dif_neg hkm]
           exact ((stalkIn TailSumPSh (some k) V hy).map_zero).symm
       | some k =>
         by_cases hkm : k = m
         · subst hkm
           refine ⟨singleOpen k, fun _ _ => NatInfSpace.mem_top _,
             by simp [NatInfSpace, singleOpen, NatInfOpen.memBool], σ_sec k, fun y hy => ?_⟩
           cases y with
           | none => simp [NatInfSpace, singleOpen, NatInfOpen.memBool] at hy
           | some j =>
             have hjk : j = k := by
               dsimp only [NatInfSpace, singleOpen, NatInfOpen.memBool] at hy
               simpa using hy
             subst hjk; dsimp only; rw [dif_pos rfl]
         · refine ⟨singleOpen k, fun _ _ => NatInfSpace.mem_top _,
             by simp [NatInfSpace, singleOpen, NatInfOpen.memBool], (FinSuppInt (singleOpen k)).zero,
             fun y hy => ?_⟩
           cases y with
           | none => simp [NatInfSpace, singleOpen, NatInfOpen.memBool] at hy
           | some j =>
             have hjk : j = k := by
               dsimp only [NatInfSpace, singleOpen, NatInfOpen.memBool] at hy
               simpa using hy
             subst hjk; dsimp only; rw [dif_neg hkm]
             exact ((stalkIn TailSumPSh (some j) (singleOpen j) hy).map_zero).symm⟩
  -- Target section in `(shExt countableProdFunctor (sheafify TailSumPSh)).sec top`
  let target : ((shExt countableProdFunctor (sheafify TailSumPSh)).sec NatInfSpace.top).Carrier :=
    ((sheafifyUnit (preExt countableProdFunctor (sheafify TailSumPSh))).app NatInfSpace.top).toFun σ
  -- Pull back along `g` to `s ∈ (shExt countableProdFunctor TailSumPSh).sec top`
  let s := g.toFun target
  have hs_eq : ((sheafifyComp countableProdFunctor TailSumPSh).app NatInfSpace.top).toFun s = target :=
    congrArg (fun m => m.toFun target) hfg
  -- Evaluate at `x = none` (`∞`): `s.1 none _` is `0` because `TailSumPSh(V) = 0` for all `V ∋ none`!
  have hs_none_zero : s.1 none (NatInfSpace.mem_top none) =
      (stalk (preExt countableProdFunctor TailSumPSh) none).zero := by
    induction s.1 none (NatInfSpace.mem_top none) using Quot.ind with | _ p =>
    rcases p with ⟨⟨V, hV⟩, fam⟩
    have hfam0 : fam = (CountableProdAb (FinSuppInt V)).zero := funext fun m =>
      Subtype.ext (funext fun k => (fam m).2.2.2 hV k)
    rw [hfam0]
    exact (stalkIn (preExt countableProdFunctor TailSumPSh) none V hV).map_zero
  -- Therefore `target.1 none _ = 0`!
  have htarget_none_zero : target.1 none (NatInfSpace.mem_top none) =
      (stalk (preExt countableProdFunctor (sheafify TailSumPSh)) none).zero := by
    have h1 := congrArg (fun (sec : SheafifySec _ NatInfSpace.top) => sec.1 none (NatInfSpace.mem_top none)) hs_eq
    change (stalkMap (preExtMap countableProdFunctor (sheafifyUnit TailSumPSh)) none).toFun
      (s.1 none (NatInfSpace.mem_top none)) = target.1 none (NatInfSpace.mem_top none) at h1
    rw [hs_none_zero,
      (stalkMap (preExtMap countableProdFunctor (sheafifyUnit TailSumPSh)) (none : NatInfSpace.Pt)).map_zero] at h1
    exact h1.symm
  -- But `target.1 none _` is the germ of `σ` at `none`, so `σ|_V = 0` on some open `V ∋ none`!
  rcases (colimIn_eq_iff (nbhdDirSystem (preExt countableProdFunctor (sheafify TailSumPSh)) none)
    ⟨NatInfSpace.top, NatInfSpace.mem_top none⟩ ⟨NatInfSpace.top, NatInfSpace.mem_top none⟩
    σ (CountableProdAb _).zero).1 htarget_none_zero with ⟨⟨V, hVnone⟩, _, _, hVeq⟩
  let m := V.tailStart
  have hmV : NatInfSpace.mem (some m) V := by
    dsimp only [NatInfSpace, NatInfOpen.memBool, m] at hVnone ⊢
    rw [hVnone]
    simp
  have hm_eq := congrArg (fun (sec : SheafifySec TailSumPSh V) => sec.1 (some m) hmV) (congrFun hVeq m)
  dsimp only [nbhdDirSystem, preExt, countableProdFunctor, sheafify, sheafifyResFun,
    sheafifyZero, σ] at hm_eq
  rw [dif_pos rfl] at hm_eq
  -- So `(stalkIn TailSumPSh (some m) (singleOpen m) _).toFun (σ_sec m) = 0`!
  rcases (colimIn_eq_iff (nbhdDirSystem TailSumPSh (some m))
    ⟨singleOpen m, by simp [NatInfSpace, singleOpen, NatInfOpen.memBool]⟩
    ⟨NatInfSpace.top, NatInfSpace.mem_top (some m)⟩
    (σ_sec m) (FinSuppInt NatInfSpace.top).zero).1 hm_eq with ⟨⟨W, hWm⟩, hW1, _, hWeq⟩
  have hWinf : W.containsInf = false := by
    cases hWi : W.containsInf
    · rfl
    · have h1 := hW1 none hWi
      simp [NatInfSpace, singleOpen, NatInfOpen.memBool] at h1
  have hval := congrFun (congrArg Subtype.val hWeq) m
  dsimp only [nbhdDirSystem, TailSumPSh] at hval
  rw [hWinf, hWm] at hval
  change (if m = m then (1 : Int) else 0) = 0 at hval
  rw [if_pos rfl] at hval
  exact absurd hval (by decide)

end OMA.P_mo_507013

theorem OMA.solution : type_of% @OMA.S_mo_507013.main :=
  ⟨fun _ P => ⟨OMA.P_mo_507013.part1_isSheaf P, OMA.P_mo_507013.part1_stalkUnit_iso P⟩,
   fun G hG X P => ⟨OMA.P_mo_507013.part2_stalk_shExt G hG X P,
     OMA.P_mo_507013.part2_sheafifyComp_iso G hG X P⟩,
   fun G hG X P n => ⟨OMA.P_mo_507013.part2_sheafifyComp_iso G hG X ((preFreeRes P).obj n),
     OMA.P_mo_507013.part3_homology_stalk_iso G hG X P n⟩,
   ⟨OMA.P_mo_507013.part4_tensor_preserves,
    fun R _ C n => OMA.P_mo_507013.part4_sheafifyLTensorComp_iso R C n,
    OMA.P_mo_507013.part4_gldim1⟩,
   ⟨OMA.P_mo_507013.part5_sym2_not_additive, OMA.P_mo_507013.part5_sym2_preserves⟩,
   ⟨OMA.P_mo_507013.part6_exact, OMA.P_mo_507013.part6_additive,
    OMA.P_mo_507013.part6_not_preserves, OMA.P_mo_507013.part6_not_sheafifyComp_iso⟩⟩

