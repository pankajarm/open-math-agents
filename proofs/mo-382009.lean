import OMAStatements.S_mo_382009

namespace OMA.P_mo_382009

open OMA.S_mo_382009

private def isoRefl {L : RelLang} {X : Type} (M : StructIn L X) : Iso M M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel _ _ := Iff.rfl

private lemma act_inv_act {G X : Type} (A : GroupAct G X) (g : G) (x : X) :
    A.act (A.inv g) (A.act g x) = x := by
  rw [← A.act_mul, A.mul_left_inv, A.act_one]

private lemma act_act_inv {G X : Type} (A : GroupAct G X) (g : G) (x : X) :
    A.act g (A.act (A.inv g) x) = x := by
  rw [← A.act_mul, A.mul_right_inv, A.act_one]

-- ============================================================================
-- Part 1: Automatic Isomorphism-Definability
-- ============================================================================

private lemma part1 (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X) :
    IsDefUpToIso A M ∧ (IsDefStruct A M → HasDefCopy A M) := by
  constructor
  · intro g
    exact ⟨{
      toFun := fun x => ⟨A.act g x.val, by
        show M.Dom (A.act (A.inv g) (A.act g x.val))
        rw [act_inv_act]; exact x.property⟩
      invFun := fun y => ⟨A.act (A.inv g) y.val, y.property⟩
      left_inv := fun x => Subtype.ext (act_inv_act A g x.val)
      right_inv := fun y => Subtype.ext (act_act_inv A g y.val)
      map_rel := fun r v => by
        show M.interp r (fun i => A.act (A.inv g) (A.act g (v i).val)) ↔ M.interp r (fun i => (v i).val)
        have hfun : (fun i => A.act (A.inv g) (A.act g (v i).val)) = (fun i => (v i).val) := by
          funext i; exact act_inv_act A g (v i).val
        rw [hfun]
    }⟩
  · intro hdef
    exact ⟨M, ⟨isoRefl M⟩, hdef⟩

-- ============================================================================
-- Part 2: Equivariant Descent Characterization
-- ============================================================================

private lemma part2 (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X) :
    HasDefCopy A M ↔ HasEquivDescent A M := by
  constructor
  · rintro ⟨N, ⟨e⟩, hdef⟩
    refine ⟨N.Dom, fun g x => (hdef g).1 x, ?_⟩
    have hact_dom : ∀ g y, N.Dom y → N.Dom (A.act g y) := by
      intro g y hy
      have h := (hdef g).1 (A.act g y)
      rw [act_inv_act] at h
      exact h.mp hy
    let eBij : Bij { x : X // M.Dom x } { y : X // N.Dom y } :=
      { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv }
    let ρ : G → Iso M M := fun g =>
      { toFun := fun x => e.invFun ⟨A.act g (e.toFun x).val, hact_dom g _ (e.toFun x).property⟩
        invFun := fun x => e.invFun ⟨A.act (A.inv g) (e.toFun x).val, ((hdef g).1 _).mpr (e.toFun x).property⟩
        left_inv := fun x => by
          have h1 : (e.toFun (e.invFun ⟨A.act g (e.toFun x).val, hact_dom g _ (e.toFun x).property⟩)).val =
              A.act g (e.toFun x).val := congrArg Subtype.val (e.right_inv _)
          have h2 : (⟨A.act (A.inv g) (e.toFun (e.invFun ⟨A.act g (e.toFun x).val, hact_dom g _ (e.toFun x).property⟩)).val,
              ((hdef g).1 _).mpr (e.toFun _).property⟩ : { y : X // N.Dom y }) = e.toFun x := by
            apply Subtype.ext; dsimp only; rw [h1, act_inv_act]
          rw [h2, e.left_inv]
        right_inv := fun x => by
          have h1 : (e.toFun (e.invFun ⟨A.act (A.inv g) (e.toFun x).val, ((hdef g).1 _).mpr (e.toFun x).property⟩)).val =
              A.act (A.inv g) (e.toFun x).val := congrArg Subtype.val (e.right_inv _)
          have h2 : (⟨A.act g (e.toFun (e.invFun ⟨A.act (A.inv g) (e.toFun x).val, ((hdef g).1 _).mpr (e.toFun x).property⟩)).val,
              hact_dom g _ (e.toFun _).property⟩ : { y : X // N.Dom y }) = e.toFun x := by
            apply Subtype.ext; dsimp only; rw [h1, act_act_inv]
          rw [h2, e.left_inv]
        map_rel := fun r v => by
          have hto : ∀ i, (e.toFun (e.invFun ⟨A.act g (e.toFun (v i)).val, hact_dom g _ (e.toFun (v i)).property⟩)).val =
              A.act g (e.toFun (v i)).val := fun i => congrArg Subtype.val (e.right_inv _)
          have h1 := (e.map_rel r (fun i => e.invFun ⟨A.act g (e.toFun (v i)).val, hact_dom g _ (e.toFun (v i)).property⟩)).symm
          have hfun1 : (fun i => (e.toFun (e.invFun ⟨A.act g (e.toFun (v i)).val, hact_dom g _ (e.toFun (v i)).property⟩)).val) =
              (fun i => A.act g (e.toFun (v i)).val) := funext hto
          rw [hfun1] at h1
          have h2 := (hdef g).2 r (fun i => A.act g (e.toFun (v i)).val) (fun i => hact_dom g _ (e.toFun (v i)).property)
          have hfun2 : (fun i => A.act (A.inv g) (A.act g (e.toFun (v i)).val)) =
              (fun i => (e.toFun (v i)).val) := by funext i; exact act_inv_act A g _
          rw [hfun2] at h2
          exact h1.trans (h2.symm.trans (e.map_rel r v)) }
    refine ⟨eBij, ρ, fun g x => ?_⟩
    exact congrArg Subtype.val (e.right_inv ⟨A.act g (e.toFun x).val, hact_dom g _ (e.toFun x).property⟩)
  · rintro ⟨D', hinv, e, ρ, hinter⟩
    let N : StructIn L X :=
      { Dom := D'
        interp := fun r v =>
          ∃ w : Fin _ → { x : X // M.Dom x }, (∀ i, (e.toFun (w i)).val = v i) ∧ M.interp r (fun i => (w i).val) }
    have hIso : Iso M N :=
      { toFun := e.toFun
        invFun := e.invFun
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_rel := fun r v => by
          constructor
          · rintro ⟨w, hw, hrel⟩
            have hweq : w = v := by
              funext i
              have : e.toFun (w i) = e.toFun (v i) := Subtype.ext (hw i)
              have := congrArg e.invFun this
              rwa [e.left_inv, e.left_inv] at this
            rwa [← hweq]
          · intro hrel
            exact ⟨v, fun _ => rfl, hrel⟩ }
    have hDef : IsDefStruct A N := by
      intro g
      refine ⟨hinv g, fun r v hv => ?_⟩
      constructor
      · rintro ⟨w, hw, hrel⟩
        refine ⟨fun i => (ρ g).toFun (w i), ?_, ((ρ g).map_rel r w).mpr hrel⟩
        intro i
        rw [hinter g (w i), hw i, act_act_inv]
      · rintro ⟨w, hw, hrel⟩
        refine ⟨fun i => (ρ (A.inv g)).toFun (w i), ?_, ((ρ (A.inv g)).map_rel r w).mpr hrel⟩
        intro i
        rw [hinter (A.inv g) (w i), hw i]
    exact ⟨N, ⟨hIso⟩, hDef⟩

-- ============================================================================
-- Part 4: Positive Definable-Subuniverse Copy Theorem
-- ============================================================================

private lemma part4 (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X)
    (hemb : EmbedsInFixed A M) : HasDefCopy A M := by
  rcases hemb with ⟨D', hfix, ⟨e⟩⟩
  rw [part2]
  refine ⟨D', ?_, e, fun _ => isoRefl M, ?_⟩
  · intro g x
    constructor
    · intro hx
      have h1 := hfix _ hx g
      rw [act_act_inv] at h1
      rwa [h1]
    · intro hx
      rw [hfix x hx (A.inv g)]
      exact hx
  · intro g x
    exact (hfix _ (e.toFun x).property g).symm

-- ============================================================================
-- Part 3: Rigid Obstruction Theorem
-- ============================================================================

private lemma part3 (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X)
    (hrig : IsRigid M) : HasDefCopy A M ↔ EmbedsInFixed A M := by
  constructor
  · intro hcopy
    rw [part2] at hcopy
    rcases hcopy with ⟨D', _, e, ρ, hinter⟩
    refine ⟨D', ?_, ⟨e⟩⟩
    intro y hy g
    have h1 := hinter g (e.invFun ⟨y, hy⟩)
    rw [hrig (ρ g), e.right_inv] at h1
    exact h1.symm
  · exact part4 G X A L M

-- ============================================================================
-- Part 5: Trivial Symmetry
-- ============================================================================

private lemma part5 (G X : Type) (A : GroupAct G X) (L : RelLang)
    (htriv : ∀ g x, A.act g x = x) (M : StructIn L X) :
    IsDefStruct A M ∧ HasDefCopy A M := by
  have hdef : IsDefStruct A M := by
    intro g
    refine ⟨fun x => by rw [htriv], fun r v _ => ?_⟩
    have hfun : (fun i => A.act (A.inv g) (v i)) = v := by funext i; exact htriv _ _
    rw [hfun]
  exact ⟨hdef, (part1 G X A L M).2 hdef⟩

-- ============================================================================
-- Part 6: Finite Rigidity Counterexample
-- ============================================================================

private def boolAct : GroupAct Bool Bool where
  one := false
  mul := xor
  inv := id
  act := xor
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide
  act_one := by decide
  act_mul := by decide

private def langOneUnary : RelLang where
  Rel k := if k = 1 then Unit else Empty

private def rigidTwo : StructIn langOneUnary Bool where
  Dom _ := True
  interp {k} r v :=
    match k, r with
    | 1, _ => v ⟨0, by omega⟩ = true
    | 0, r => Empty.elim r
    | _ + 2, r => Empty.elim r

private lemma part6 :
    ∃ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      IsDefUpToIso A M ∧ IsRigid M ∧ ¬ HasDefCopy A M := by
  refine ⟨Bool, Bool, boolAct, langOneUnary, rigidTwo, (part1 _ _ _ _ _).1, ?_, ?_⟩
  · intro σ x
    have htrue : (σ.toFun ⟨true, trivial⟩).val = true := by
      have h := (σ.map_rel (k := 1) () (fun _ => ⟨true, trivial⟩)).mpr rfl
      exact h
    rcases x with ⟨b, hb⟩
    cases b
    · apply Subtype.ext
      cases hval : (σ.toFun ⟨false, trivial⟩).val
      · rfl
      · exfalso
        have heq : σ.toFun ⟨false, trivial⟩ = σ.toFun ⟨true, trivial⟩ := by
          apply Subtype.ext; rw [hval, htrue]
        have := congrArg σ.invFun heq
        rw [σ.left_inv, σ.left_inv] at this
        have hft : false = true := congrArg Subtype.val this
        exact Bool.noConfusion hft
    · exact Subtype.ext htrue
  · intro hcopy
    have hemb := (part3 _ _ boolAct langOneUnary rigidTwo (by
      intro σ x
      have htrue : (σ.toFun ⟨true, trivial⟩).val = true :=
        (σ.map_rel (k := 1) () (fun _ => ⟨true, trivial⟩)).mpr rfl
      rcases x with ⟨b, hb⟩
      cases b
      · apply Subtype.ext
        cases hval : (σ.toFun ⟨false, trivial⟩).val
        · rfl
        · exfalso
          have heq : σ.toFun ⟨false, trivial⟩ = σ.toFun ⟨true, trivial⟩ := by
            apply Subtype.ext; rw [hval, htrue]
          have := congrArg σ.invFun heq
          rw [σ.left_inv, σ.left_inv] at this
          exact Bool.noConfusion (congrArg Subtype.val this)
      · exact Subtype.ext htrue)).mp hcopy
    rcases hemb with ⟨D', hfix, ⟨e⟩⟩
    have hy := hfix _ (e.toFun ⟨true, trivial⟩).property true
    cases hb : (e.toFun ⟨true, trivial⟩).val <;> simp [boolAct, hb] at hy

-- ============================================================================
-- Part 7: Uncountable Cantor Separation over Infinite Countable Fix(G)
-- ============================================================================

private abbrev CantorX := Sum Nat (Bool × (Nat → Prop))

private def cantorAct : GroupAct Bool CantorX where
  one := false
  mul := xor
  inv := id
  act g x :=
    match x with
    | Sum.inl n => Sum.inl n
    | Sum.inr (b, f) => Sum.inr (xor g b, f)
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide
  act_one x := by cases x with | inl n => rfl | inr p => cases p; simp
  act_mul g h x := by
    cases x with
    | inl n => rfl
    | inr p =>
      rcases p with ⟨b, f⟩
      simp

private def langCantorRigid : RelLang where
  Rel k := if k = 1 then Bool × (Nat → Prop) else Empty

private def langEmpty : RelLang where
  Rel _ := Empty

private def cantorM1 : StructIn langCantorRigid CantorX where
  Dom x := match x with | Sum.inl _ => False | Sum.inr _ => True
  interp {k} r v :=
    match k, r with
    | 1, p => v ⟨0, by omega⟩ = Sum.inr p
    | 0, r => Empty.elim r
    | _ + 2, r => Empty.elim r

private def cantorM2 : StructIn langEmpty CantorX where
  Dom x := match x with | Sum.inl _ => False | Sum.inr _ => True
  interp r _ := Empty.elim r

private lemma cantorM1_rigid : IsRigid cantorM1 := by
  intro σ x
  rcases x with ⟨x, hx⟩
  cases x with
  | inl n => exact False.elim hx
  | inr p =>
    have h := (σ.map_rel (k := 1) p (fun _ => ⟨Sum.inr p, trivial⟩)).mpr rfl
    exact Subtype.ext h

private lemma part7 :
    ∃ (G X : Type) (A : GroupAct G X) (ι : Nat → X),
      (∀ n, IsFixed A (ι n)) ∧
      (∀ m n, ι m = ι n → m = n) ∧
      (∀ (L : RelLang) (M : StructIn L X) (P : Nat → Prop),
        Nonempty (Bij { x : X // M.Dom x } { n : Nat // P n }) → HasDefCopy A M) ∧
      (∃ (L₁ : RelLang) (M₁ : StructIn L₁ X) (L₂ : RelLang) (M₂ : StructIn L₂ X),
        (∀ x, M₁.Dom x ↔ M₂.Dom x) ∧
        IsDefUpToIso A M₁ ∧
        IsRigid M₁ ∧
        ¬ HasDefCopy A M₁ ∧
        HasDefCopy A M₂) := by
  refine ⟨Bool, CantorX, cantorAct, Sum.inl, ?_, ?_, ?_, ?_⟩
  · intro n g; rfl
  · intro m n h; injection h
  · intro L M P ⟨e⟩
    apply part4 Bool CantorX cantorAct L M
    let D' : CantorX → Prop := fun x => match x with | Sum.inl n => P n | Sum.inr _ => False
    refine ⟨D', ?_, ⟨{
      toFun := fun x => ⟨Sum.inl (e.toFun x).val, (e.toFun x).property⟩
      invFun := fun y =>
        match y with
        | ⟨Sum.inl n, hn⟩ => e.invFun ⟨n, hn⟩
        | ⟨Sum.inr _, h⟩ => False.elim h
      left_inv := fun x => by dsimp only; exact e.left_inv x
      right_inv := fun y => by
        rcases y with ⟨x, hx⟩
        cases x with
        | inl n =>
          dsimp only
          apply Subtype.ext
          exact congrArg Sum.inl (congrArg Subtype.val (e.right_inv ⟨n, hx⟩))
        | inr _ => exact False.elim hx
    }⟩⟩
    intro y hy g
    cases y with
    | inl n => rfl
    | inr _ => exact False.elim hy
  · refine ⟨langCantorRigid, cantorM1, langEmpty, cantorM2,
            fun _ => Iff.rfl, (part1 _ _ _ _ _).1, cantorM1_rigid, ?_, ?_⟩
    · intro hcopy
      have hemb := (part3 Bool CantorX cantorAct langCantorRigid cantorM1 cantorM1_rigid).mp hcopy
      rcases hemb with ⟨D', hfix, ⟨e⟩⟩
      -- Every element of D' must be of the form Sum.inl n
      have hinl : ∀ y : { y : CantorX // D' y }, ∃ n : Nat, y.val = Sum.inl n := by
        rintro ⟨y, hy⟩
        cases y with
        | inl n => exact ⟨n, rfl⟩
        | inr p =>
          exfalso
          rcases p with ⟨b, f⟩
          have h := hfix (Sum.inr (b, f)) hy true
          dsimp only [cantorAct] at h
          injection h with hp
          have hb : xor true b = b := congrArg Prod.fst hp
          cases b <;> exact Bool.noConfusion hb
      -- Extract an injection g : (Nat → Prop) → Nat and derive Cantor's contradiction
      let g : (Nat → Prop) → Nat := fun f =>
        match (e.toFun ⟨Sum.inr (false, f), trivial⟩).val with
        | Sum.inl n => n
        | Sum.inr _ => 0
      have hg_val : ∀ f : Nat → Prop, (e.toFun ⟨Sum.inr (false, f), trivial⟩).val = Sum.inl (g f) := by
        intro f
        rcases hinl (e.toFun ⟨Sum.inr (false, f), trivial⟩) with ⟨n, hn⟩
        dsimp only [g]
        rw [hn]
      have hginj : ∀ f1 f2 : Nat → Prop, g f1 = g f2 → f1 = f2 := by
        intro f1 f2 hgf
        have heq : e.toFun ⟨Sum.inr (false, f1), trivial⟩ = e.toFun ⟨Sum.inr (false, f2), trivial⟩ := by
          apply Subtype.ext
          rw [hg_val f1, hg_val f2, hgf]
        have := congrArg e.invFun heq
        rw [e.left_inv, e.left_inv] at this
        have hval := congrArg Subtype.val this
        injection hval with hp
        exact congrArg Prod.snd hp
      let diag : Nat → Prop := fun n => ∃ f : Nat → Prop, g f = n ∧ ¬ f n
      have hcontra : diag (g diag) ↔ ¬ diag (g diag) := by
        constructor
        · rintro ⟨f, hgf, hnf⟩
          rw [hginj f diag hgf] at hnf
          exact hnf
        · intro hnd
          exact ⟨diag, rfl, hnd⟩
      exact (fun h : ¬ diag (g diag) => h (hcontra.mpr h)) (fun h => hcontra.mp h h)
    · apply (part1 _ _ _ _ _).2
      intro g
      refine ⟨fun x => ?_, fun r _ _ => Empty.elim r⟩
      cases x with
      | inl _ => exact Iff.rfl
      | inr _ => exact Iff.rfl

end OMA.P_mo_382009

open OMA.P_mo_382009 in
theorem OMA.solution : type_of% @OMA.S_mo_382009.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩
