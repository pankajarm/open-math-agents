import OMAStatements.S_mo_432305

namespace OMA.S_mo_432305.Proof

open OMA.S_mo_432305

/-! ## Section 1: AbGroup and GmTorsor helpers -/

private theorem ab_add_zero (G : AbGroup) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGroup) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel (G : AbGroup) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_eq_of_add_eq_zero (G : AbGroup) {a b : G.carrier}
    (h : G.add a b = G.zero) : b = G.neg a := by
  apply ab_add_left_cancel G (a := a)
  rw [h, ab_add_right_neg]

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (ab_neg_eq_of_add_eq_zero G (G.zero_add G.zero)).symm

private theorem ab_neg_neg (G : AbGroup) (a : G.carrier) : G.neg (G.neg a) = a :=
  (ab_neg_eq_of_add_eq_zero G (G.add_left_neg a)).symm

private theorem ab_neg_add (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply ab_neg_eq_of_add_eq_zero G
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
      ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private theorem ab_hom_zero {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  apply ab_add_left_cancel H (a := f.toFun G.zero)
  rw [← f.map_add, G.zero_add, ab_add_zero]

private theorem ab_hom_neg {G H : AbGroup} (f : AbHom G H) (a : G.carrier) :
    f.toFun (G.neg a) = H.neg (f.toFun a) := by
  apply ab_neg_eq_of_add_eq_zero H
  rw [← f.map_add, ab_add_right_neg, ab_hom_zero]

private instance (G : AbGroup) : Std.Associative G.add := ⟨G.add_assoc⟩
private instance (G : AbGroup) : Std.Commutative G.add := ⟨G.add_comm⟩

private theorem torsor_diff_self {G : AbGroup} (T : GmTorsor G) (x : T.carrier) :
    T.diff x x = G.zero := by
  have h := T.diff_act G.zero x
  rw [T.act_zero] at h; exact h

private theorem torsor_diff_act_left {G : AbGroup} (T : GmTorsor G) (g : G.carrier) (x y : T.carrier) :
    T.diff (T.act g x) y = G.add g (T.diff x y) := by
  have h : T.act g x = T.act (G.add g (T.diff x y)) y := by rw [T.act_add, T.act_diff]
  rw [h, T.diff_act]

private theorem torsor_hom_ext {G : AbGroup} {T₁ T₂ : GmTorsor G} (f₁ f₂ : TorsorHom T₁ T₂)
    (x₀ : T₁.carrier) (h : f₁.toFun x₀ = f₂.toFun x₀) : f₁ = f₂ := by
  cases f₁ with | mk f₁ hf₁ =>
  cases f₂ with | mk f₂ hf₂ =>
  dsimp only at h
  have hfun : f₁ = f₂ := funext (fun x => by
    have hx : x = T₁.act (T₁.diff x x₀) x₀ := (T₁.act_diff x x₀).symm
    rw [hx, hf₁, hf₂, h])
  subst hfun; rfl

/-! ## Section 2: Part 1 — Weil–Barsotti equivalence -/

private theorem wb_picToExt_extToPic (G A : AbGroup) (E : AbExtension G A) :
    Nonempty (ExtCongruent (picToExt (extToPic E)) E) := by
  refine ⟨{
    toHom :=
      { toFun := fun x => x.2.1
        map_add := fun _ _ => rfl }
    invHom :=
      { toFun := fun e => ⟨E.proj.toFun e, ⟨e, rfl⟩⟩
        map_add := fun e₁ e₂ => by
          have hsig : ∀ {u v : A.carrier} {p : { e : E.E.carrier // E.proj.toFun e = u }}
              {q : { e : E.E.carrier // E.proj.toFun e = v }} (h : u = v),
              p.1 = q.1 → (⟨u, p⟩ : Σ a, { e : E.E.carrier // E.proj.toFun e = a }) = ⟨v, q⟩ := by
            intro u v p q h hpq; cases h; cases p; cases q; dsimp only at hpq; subst hpq; rfl
          exact hsig (E.proj.map_add e₁ e₂) rfl }
    left_inv := fun x => by
      cases x with | mk a y =>
      cases y with | mk e he =>
      dsimp only
      cases he; rfl
    right_inv := fun _ => rfl
    comm_incl := fun g => by
      dsimp only [picToExt, extToPic]
      exact ab_add_zero E.E (E.incl.toFun g)
    comm_proj := fun x => x.2.2 }⟩

private theorem wb_extToPic_picToExt (G A : AbGroup) (L : MultLineBundle G A) :
    Nonempty (MultLineBundleIso (extToPic (picToExt L)) L) := by
  have htr_act : ∀ (a b : A.carrier) (h : a = b) (g : G.carrier) (x : (L.fiber a).carrier),
      h ▸ ((L.fiber a).act g x) = (L.fiber b).act g (h ▸ x) := by
    intro a b h g x; cases h; rfl
  refine ⟨{
    fiberIso := fun a =>
      { toFun := fun x => x.2 ▸ x.1.2
        map_act := fun g x => by
          cases x with | mk y hy =>
          cases y with | mk b z =>
          dsimp only [extToPic, picToExt] at hy ⊢
          cases hy
          dsimp only
          rw [L.mul_act_left]
          exact (htr_act _ _ _ _ _).trans (congrArg ((L.fiber a).act g) (L.mul_unit_left a z)) }
    map_mul := fun a b x y => by
      cases x with | mk x' hx =>
      cases y with | mk y' hy =>
      cases x' with | mk a' xa =>
      cases y' with | mk b' yb =>
      dsimp only [extToPic, picToExt] at hx hy ⊢
      cases hx; cases hy; rfl
    map_unit := rfl }⟩

private theorem wb_baerSum_tensor (G A : AbGroup) (E₁ E₂ : AbExtension G A) :
    Nonempty (MultLineBundleIso (extToPic (BaerSum E₁ E₂))
      (TensorMult (extToPic E₁) (extToPic E₂))) := by
  let raw : BaerPullback E₁ E₂ → (a' : A.carrier) × ((TensorMult (extToPic E₁) (extToPic E₂)).fiber a').carrier :=
    fun p => ⟨E₁.proj.toFun p.1.1,
      Quot.mk (TensorRel ((extToPic E₁).fiber (E₁.proj.toFun p.1.1)) ((extToPic E₂).fiber (E₁.proj.toFun p.1.1)))
        (⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩)⟩
  have hgen : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
      (u : ((extToPic E₁).fiber a₁).carrier) (v : ((extToPic E₂).fiber a₁).carrier)
      (u' : ((extToPic E₁).fiber a₂).carrier) (v' : ((extToPic E₂).fiber a₂).carrier),
      u.1 = u'.1 → v.1 = v'.1 →
      (⟨a₁, Quot.mk (TensorRel ((extToPic E₁).fiber a₁) ((extToPic E₂).fiber a₁)) (u, v)⟩ :
        (a' : A.carrier) × ((TensorMult (extToPic E₁) (extToPic E₂)).fiber a').carrier) =
      ⟨a₂, Quot.mk (TensorRel ((extToPic E₁).fiber a₂) ((extToPic E₂).fiber a₂)) (u', v')⟩ := by
    intro a₁ a₂ h u v u' v' hu hv
    cases h
    have hu' : u = u' := Subtype.ext hu
    have hv' : v = v' := Subtype.ext hv
    rw [hu', hv']
  have htr : ∀ {a₁ a₂ : A.carrier} (h : a₁ = a₂)
      {x₁ : ((TensorMult (extToPic E₁) (extToPic E₂)).fiber a₁).carrier}
      {x₂ : ((TensorMult (extToPic E₁) (extToPic E₂)).fiber a₂).carrier},
      (⟨a₁, x₁⟩ : (a' : A.carrier) × ((TensorMult (extToPic E₁) (extToPic E₂)).fiber a').carrier) = ⟨a₂, x₂⟩ →
      h ▸ x₁ = x₂ := by
    intro a₁ a₂ h x₁ x₂ heq; cases h; cases heq; rfl
  have hraw : ∀ p₁ p₂, BaerRel E₁ E₂ p₁ p₂ → raw p₁ = raw p₂ := by
    intro p₁ p₂ hrel
    cases hrel with
    | step g p =>
      dsimp only [raw]
      have hpr : E₁.proj.toFun (E₁.E.add (E₁.incl.toFun g) p.1.1) = E₁.proj.toFun p.1.1 := by
        rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add]
      have hstep := Quot.sound (TensorRel.step
        (T₁ := (extToPic E₁).fiber (E₁.proj.toFun p.1.1))
        (T₂ := (extToPic E₂).fiber (E₁.proj.toFun p.1.1))
        g ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩)
      have h1 := hgen _ _ hpr
        ⟨E₁.E.add (E₁.incl.toFun g) p.1.1, rfl⟩ ⟨p.1.2, p.2.symm.trans hpr.symm⟩
        (((extToPic E₁).fiber (E₁.proj.toFun p.1.1)).act g ⟨p.1.1, rfl⟩) ⟨p.1.2, p.2.symm⟩
        rfl rfl
      have h2 := hgen _ _ (Eq.refl (E₁.proj.toFun p.1.1))
        ⟨p.1.1, rfl⟩ (((extToPic E₂).fiber (E₁.proj.toFun p.1.1)).act g ⟨p.1.2, p.2.symm⟩)
        ⟨p.1.1, rfl⟩ ⟨E₂.E.add (E₂.incl.toFun g) p.1.2, by rw [E₂.proj.map_add, E₂.proj_incl, A.zero_add, p.2]⟩
        rfl rfl
      exact h1.trans ((congrArg (Sigma.mk (E₁.proj.toFun p.1.1)) hstep).trans h2)
  let liftRaw : (BaerSum E₁ E₂).E.carrier → (a' : A.carrier) × ((TensorMult (extToPic E₁) (extToPic E₂)).fiber a').carrier :=
    Quot.lift raw hraw
  have hlift_fst : ∀ q, (liftRaw q).1 = (BaerSum E₁ E₂).proj.toFun q := fun q => by
    induction q using Quot.ind with | _ p => rfl
  refine ⟨{
    fiberIso := fun a =>
      { toFun := fun x => ((hlift_fst x.1).trans x.2) ▸ (liftRaw x.1).2
        map_act := fun g x => by
          cases x with | mk q hq =>
          induction q using Quot.ind with | _ p =>
          dsimp only [extToPic, BaerSum] at hq
          cases hq
          apply htr
          exact hgen _ _ (by dsimp only [extToPic, BaerSum, liftRaw, raw]; rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add]) _ _ _ _ rfl (E₂.E.zero_add p.1.2) }
    map_mul := fun a b x y => by
      cases x with | mk q₁ hq₁ =>
      cases y with | mk q₂ hq₂ =>
      induction q₁ using Quot.ind with | _ p₁ =>
      induction q₂ using Quot.ind with | _ p₂ =>
      dsimp only [extToPic, BaerSum] at hq₁ hq₂
      cases hq₁; cases hq₂
      apply htr
      exact hgen _ _ (E₁.proj.map_add p₁.1.1 p₂.1.1) _ _ _ _ rfl rfl
    map_unit := by
      apply htr
      exact hgen _ _ (ab_hom_zero E₁.proj) _ _ _ _ rfl rfl }⟩

private theorem wb_splits_iff_trivial (G A : AbGroup) (E : AbExtension G A) :
    ExtSplits E ↔ Nonempty (MultLineBundleIso (extToPic E) (TrivialMultLineBundle G A)) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨{
      fiberIso := fun a =>
        { toFun := fun x =>
            (E.kerLift (E.E.add x.1 (E.E.neg (s.toFun a))) (by
              rw [E.proj.map_add, ab_hom_neg, x.2, hs a, ab_add_right_neg])).1
          map_act := fun g x => by
            cases x with | mk xv hxv =>
            apply E.incl_inj
            have h1 := (E.kerLift (E.E.add (E.E.add (E.incl.toFun g) xv) (E.E.neg (s.toFun a))) (by
              rw [E.proj.map_add, E.proj.map_add, E.proj_incl, A.zero_add, ab_hom_neg, hxv, hs a, ab_add_right_neg])).2
            have h2 := (E.kerLift (E.E.add xv (E.E.neg (s.toFun a))) (by
              rw [E.proj.map_add, ab_hom_neg, hxv, hs a, ab_add_right_neg])).2
            exact h1.trans ((E.E.add_assoc _ _ _).trans ((congrArg (E.E.add (E.incl.toFun g)) h2.symm).trans (E.incl.map_add _ _).symm)) }
      map_mul := fun a b x y => by
        dsimp only [extToPic, TrivialMultLineBundle]
        apply E.incl_inj
        rw [(E.kerLift _ _).2, E.incl.map_add, (E.kerLift _ _).2, (E.kerLift _ _).2,
            s.map_add, ab_neg_add]
        ac_rfl
      map_unit := by
        dsimp only [extToPic, TrivialMultLineBundle]
        apply E.incl_inj
        rw [(E.kerLift _ _).2, ab_hom_zero, ab_hom_zero, ab_neg_zero, E.E.zero_add] }⟩
  · rintro ⟨iso⟩
    let sFun : A.carrier → E.E.carrier := fun a =>
      let b : ((extToPic E).fiber a).carrier := ⟨E.sec a, E.proj_sec a⟩
      let g : G.carrier := (iso.fiberIso a).toFun b
      E.E.add (E.incl.toFun (G.neg g)) (E.sec a)
    have hs_proj : ∀ a, E.proj.toFun (sFun a) = a := fun a => by
      dsimp only [sFun]
      rw [E.proj.map_add, E.proj_incl, A.zero_add, E.proj_sec]
    have hs_zero : ∀ a, (iso.fiberIso a).toFun ⟨sFun a, hs_proj a⟩ = G.zero := fun a => by
      let b : ((extToPic E).fiber a).carrier := ⟨E.sec a, E.proj_sec a⟩
      let g : G.carrier := (iso.fiberIso a).toFun b
      have hact : (⟨sFun a, hs_proj a⟩ : ((extToPic E).fiber a).carrier) =
          ((extToPic E).fiber a).act (G.neg g) b := Subtype.ext rfl
      rw [hact, (iso.fiberIso a).map_act]
      exact G.add_left_neg g
    refine ⟨{
      toFun := sFun
      map_add := fun a b => by
        let x : ((extToPic E).fiber (A.add a b)).carrier := ⟨sFun (A.add a b), hs_proj (A.add a b)⟩
        let y : ((extToPic E).fiber (A.add a b)).carrier :=
          (extToPic E).mul a b ⟨sFun a, hs_proj a⟩ ⟨sFun b, hs_proj b⟩
        have hxy : (iso.fiberIso (A.add a b)).toFun x = (iso.fiberIso (A.add a b)).toFun y := by
          dsimp only [x, y]
          exact (hs_zero (A.add a b)).trans ((G.zero_add G.zero).symm.trans (
            (congrArg (G.add · G.zero) (hs_zero a).symm).trans (
            (congrArg (G.add _) (hs_zero b).symm).trans
            (iso.map_mul a b ⟨sFun a, hs_proj a⟩ ⟨sFun b, hs_proj b⟩).symm)))
        have hdiff : ((extToPic E).fiber (A.add a b)).diff x y = G.zero := by
          have h1 : x = ((extToPic E).fiber (A.add a b)).act (((extToPic E).fiber (A.add a b)).diff x y) y :=
            (((extToPic E).fiber (A.add a b)).act_diff x y).symm
          have h2 := congrArg (iso.fiberIso (A.add a b)).toFun h1
          rw [(iso.fiberIso (A.add a b)).map_act, hxy] at h2
          let v : G.carrier := (iso.fiberIso (A.add a b)).toFun y
          change v = G.add (((extToPic E).fiber (A.add a b)).diff x y) v at h2
          apply ab_add_left_cancel G (a := v)
          rw [G.add_comm v (((extToPic E).fiber (A.add a b)).diff x y), ← h2, ab_add_zero]
        have hxeq : x = y := by
          rw [← ((extToPic E).fiber (A.add a b)).act_diff x y, hdiff, ((extToPic E).fiber (A.add a b)).act_zero]
        exact congrArg Subtype.val hxeq }, hs_proj⟩

/-! ## Section 3: Parts 2, 3, 4 — Gluing conjugation, Nodal Jacobian class, Splitting criterion -/

private theorem conjGluing_eq_self (D : SmoothCurveJacobianData) (p1 p2 : D.X) (a : D.JX.carrier)
    (u : D.Gm.carrier) (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) :
    conjGluing D p1 p2 a u α = α := by
  apply torsor_hom_ext _ _ ((D.P p2).fiber a).base
  dsimp only [conjGluing]
  rw [α.map_act, ← ((D.P p1).fiber a).act_add, ab_add_right_neg, ((D.P p1).fiber a).act_zero]

private theorem nodalJac_iso_tensor (D : SmoothCurveJacobianData) (p1 p2 : D.X) :
    Nonempty (MultLineBundleIso (extToPic (NodalJacExt D p1 p2))
      (TensorMult (D.P p1) (DualMult (D.P p2)))) := by
  have htr_hom : ∀ (a b : D.JX.carrier) (h : a = b)
      (f : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) (w : ((D.P p2).fiber a).carrier),
      (h ▸ f : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b)).toFun (h ▸ w) = h ▸ f.toFun w := by
    intro a b h f w; cases h; rfl
  have hpair_indep : ∀ (a : D.JX.carrier) (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
      (y₁ y₂ : ((D.P p2).fiber a).carrier),
      Quot.mk (TensorRel ((D.P p1).fiber a) ((DualMult (D.P p2)).fiber a)) (α.toFun y₁, y₁) =
      Quot.mk (TensorRel ((D.P p1).fiber a) ((DualMult (D.P p2)).fiber a)) (α.toFun y₂, y₂) := by
    intro a α y₁ y₂
    let g := ((D.P p2).fiber a).diff y₁ y₂
    have hy1 : y₁ = ((D.P p2).fiber a).act g y₂ := (((D.P p2).fiber a).act_diff y₁ y₂).symm
    have hdual : y₂ = ((DualMult (D.P p2)).fiber a).act g y₁ := by
      dsimp only [DualMult, DualTorsor]
      rw [hy1, ← ((D.P p2).fiber a).act_add, D.Gm.add_left_neg, ((D.P p2).fiber a).act_zero]
    have hstep := Quot.sound (TensorRel.step (T₁ := (D.P p1).fiber a) (T₂ := (DualMult (D.P p2)).fiber a) g (α.toFun y₂) y₁)
    rw [← hdual] at hstep
    calc Quot.mk (TensorRel ((D.P p1).fiber a) ((DualMult (D.P p2)).fiber a)) (α.toFun y₁, y₁)
        = Quot.mk (TensorRel ((D.P p1).fiber a) ((DualMult (D.P p2)).fiber a)) (((D.P p1).fiber a).act g (α.toFun y₂), y₁) := by
          rw [hy1, α.map_act]
      _ = Quot.mk (TensorRel ((D.P p1).fiber a) ((DualMult (D.P p2)).fiber a)) (α.toFun y₂, y₂) := hstep
  have happ : ∀ (a b : D.JX.carrier)
      (f : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
      (g : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b))
      (wa : ((D.P p2).fiber a).carrier) (wb : ((D.P p2).fiber b).carrier),
      (mulGluing D p1 p2 a b f g).toFun ((D.P p2).mul a b wa wb) =
        (D.P p1).mul a b (f.toFun wa) (g.toFun wb) := by
    intro a b f g wa wb
    dsimp only [mulGluing]
    let x₂ := ((D.P p2).fiber a).base
    let y₂ := ((D.P p2).fiber b).base
    have h1 : wa = ((D.P p2).fiber a).act (((D.P p2).fiber a).diff wa x₂) x₂ :=
      (((D.P p2).fiber a).act_diff wa x₂).symm
    have h2 : wb = ((D.P p2).fiber b).act (((D.P p2).fiber b).diff wb y₂) y₂ :=
      (((D.P p2).fiber b).act_diff wb y₂).symm
    rw [h1, h2, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
      ← ((D.P p2).fiber (D.JX.add a b)).act_add,
      ((D.P p2).fiber (D.JX.add a b)).diff_act,
      f.map_act, g.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
      ← ((D.P p1).fiber (D.JX.add a b)).act_add]
  refine ⟨{
    fiberIso := fun a =>
      { toFun := fun x =>
          let α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a) := x.2 ▸ x.1.2
          let y₂ := ((D.P p2).fiber a).base
          Quot.mk (TensorRel ((D.P p1).fiber a) ((DualMult (D.P p2)).fiber a)) (α.toFun y₂, y₂)
        map_act := fun u x => by
          cases x with | mk x' hx =>
          cases x' with | mk b α =>
          dsimp only [extToPic, NodalJacExt, NodalJacGroup] at hx ⊢
          cases hx
          dsimp only [TensorMult, TensorTorsor]
          have hL : (D.JX.zero_add a ▸ mulGluing D p1 p2 D.JX.zero a (unitGluing D p1 p2 u) α).toFun ((D.P p2).fiber a).base =
              ((D.P p1).fiber a).act u (α.toFun ((D.P p2).fiber a).base) := by
            rw [← (D.P p2).mul_unit_left a ((D.P p2).fiber a).base, htr_hom, happ]
            dsimp only [unitGluing]
            rw [torsor_diff_self, ab_add_zero, (D.P p1).mul_act_left]
            have hact : ∀ (a₁ a₂ : D.JX.carrier) (h : a₁ = a₂) (g : D.Gm.carrier) (w : ((D.P p1).fiber a₁).carrier),
                h ▸ (((D.P p1).fiber a₁).act g w) = ((D.P p1).fiber a₂).act g (h ▸ w) := by
              intro a₁ a₂ h g w; cases h; rfl
            rw [hact, (D.P p1).mul_unit_left, (D.P p2).mul_unit_left]
          rw [hL] }
    map_mul := fun a b x y => by
      cases x with | mk x' hx =>
      cases y with | mk y' hy =>
      cases x' with | mk a' α =>
      cases y' with | mk b' β =>
      dsimp only [extToPic, NodalJacExt, NodalJacGroup] at hx hy ⊢
      cases hx; cases hy
      dsimp only [TensorMult]
      rw [hpair_indep (D.JX.add a b) (mulGluing D p1 p2 a b α β)
            ((D.P p2).fiber (D.JX.add a b)).base
            ((D.P p2).mul a b ((D.P p2).fiber a).base ((D.P p2).fiber b).base),
          happ]; rfl
    map_unit := by
      dsimp only [extToPic, NodalJacExt, NodalJacGroup, TensorMult]
      rw [hpair_indep D.JX.zero (unitGluing D p1 p2 D.Gm.zero) ((D.P p2).fiber D.JX.zero).base (D.P p2).unit]
      dsimp only [unitGluing]
      rw [torsor_diff_self, D.Gm.zero_add, ((D.P p1).fiber D.JX.zero).act_zero]; rfl }⟩

private theorem nodalJac_ajDualMap (D : SmoothCurveJacobianData) (p1 p2 : D.X) :
    ajDualMap D (extToPic (NodalJacExt D p1 p2)) = D.JX.add (D.aj p1) (D.JX.neg (D.aj p2)) := by
  obtain ⟨iso⟩ := nodalJac_iso_tensor D p1 p2
  dsimp only [ajDualMap]
  rw [D.classX_iso (D.pullbackAJ_iso iso), D.pullbackAJ_tensor, D.pullbackAJ_dual,
      D.classX_iso (D.poincare_symmetry p1), D.classX_iso (D.poincare_symmetry p2),
      D.poincareSlice_class, D.poincareSlice_class]

private theorem basepoint_indep (D : SmoothCurveJacobianData) (p1 p2 p0' : D.X) :
    D.JX.add (D.JX.add (D.aj p1) (D.JX.neg (D.aj p0')))
      (D.JX.neg (D.JX.add (D.aj p2) (D.JX.neg (D.aj p0')))) =
    D.JX.add (D.aj p1) (D.JX.neg (D.aj p2)) := by
  rw [ab_neg_add, ab_neg_neg]
  calc D.JX.add (D.JX.add (D.aj p1) (D.JX.neg (D.aj p0'))) (D.JX.add (D.JX.neg (D.aj p2)) (D.aj p0'))
      = D.JX.add (D.JX.add (D.aj p1) (D.JX.neg (D.aj p2))) (D.JX.add (D.JX.neg (D.aj p0')) (D.aj p0')) := by ac_rfl
    _ = D.JX.add (D.aj p1) (D.JX.neg (D.aj p2)) := by rw [D.JX.add_left_neg, ab_add_zero]

private theorem nodalJac_splits_iff (D : SmoothCurveJacobianData) (p1 p2 : D.X) :
    ExtSplits (NodalJacExt D p1 p2) ↔ D.aj p1 = D.aj p2 := by
  rw [wb_splits_iff_trivial]
  constructor
  · rintro ⟨iso⟩
    have h := D.classX_iso (D.pullbackAJ_iso iso)
    rw [D.pullbackAJ_triv] at h
    have h2 : ajDualMap D (extToPic (NodalJacExt D p1 p2)) = D.JX.zero := h
    rw [nodalJac_ajDualMap] at h2
    have h3 := congrArg (fun w => D.JX.add w (D.aj p2)) h2
    rw [D.JX.zero_add, D.JX.add_assoc, D.JX.add_left_neg, ab_add_zero] at h3
    exact h3
  · intro heq
    apply D.pullbackAJ_inj
    change ajDualMap D (extToPic (NodalJacExt D p1 p2)) = D.classX (D.pullbackAJ (TrivialMultLineBundle D.Gm D.JX))
    rw [nodalJac_ajDualMap, heq, ab_add_right_neg, D.pullbackAJ_triv]

/-! ## Section 4: Concrete Witness over `Z/2Z` -/

private abbrev z2Group : AbGroup where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl

private def z2NonTrivBundle : MultLineBundle z2Group z2Group where
  fiber := fun _ =>
    { carrier := Bool
      act := xor
      diff := xor
      base := false
      act_zero := by intro x; cases x <;> rfl
      act_add := by intro g h x; cases g <;> cases h <;> cases x <;> rfl
      act_diff := by intro x y; cases x <;> cases y <;> rfl
      diff_act := by intro g x; cases g <;> cases x <;> rfl }
  mul := fun a b x y => xor (xor x y) (a && b)
  unit := false
  mul_act_left := by intro a b g x y; cases a <;> cases b <;> cases g <;> cases x <;> cases y <;> rfl
  mul_act_right := by intro a b g x y; cases a <;> cases b <;> cases g <;> cases x <;> cases y <;> rfl
  mul_assoc := fun a b c x y z => by
    have hc : ∀ {u v : Bool} (h : u = v) (w : Bool), @Eq.rec Bool u (fun _ _ => Bool) w v h = w := by
      intro u v h w; cases h; rfl
    rw [hc]
    cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl
  mul_comm := fun a b x y => by
    have hc : ∀ {u v : Bool} (h : u = v) (w : Bool), @Eq.rec Bool u (fun _ _ => Bool) w v h = w := by
      intro u v h w; cases h; rfl
    rw [hc]
    cases a <;> cases b <;> cases x <;> cases y <;> rfl
  mul_unit_left := fun a x => by
    have hc : ∀ {u v : Bool} (h : u = v) (w : Bool), @Eq.rec Bool u (fun _ _ => Bool) w v h = w := by
      intro u v h w; cases h; rfl
    rw [hc]
    cases a <;> cases x <;> rfl

/-- Complete isomorphism invariant of `MultLineBundle z2Group z2Group`:
    `inv(L) = diff (L.mul true true b b) L.unit`. -/
private def z2Inv (L : MultLineBundle z2Group z2Group) : Bool :=
  (L.fiber false).diff (L.mul true true (L.fiber true).base (L.fiber true).base) L.unit

private theorem z2Inv_indep (L : MultLineBundle z2Group z2Group) (x : (L.fiber true).carrier) :
    (L.fiber false).diff (L.mul true true x x) L.unit = z2Inv L := by
  dsimp only [z2Inv]
  let g := (L.fiber true).diff x (L.fiber true).base
  have hx : x = (L.fiber true).act g (L.fiber true).base := ((L.fiber true).act_diff x _).symm
  rw [hx, L.mul_act_left, L.mul_act_right, ← (L.fiber _).act_add]
  dsimp only [z2Group, xor]
  have hg : xor g g = false := by cases g <;> rfl
  change (L.fiber false).diff ((L.fiber false).act (xor g g) _) L.unit = _
  rw [hg, (L.fiber false).act_zero]

private theorem z2Inv_iso {L₁ L₂ : MultLineBundle z2Group z2Group} (iso : MultLineBundleIso L₁ L₂) :
    z2Inv L₁ = z2Inv L₂ := by
  rw [← z2Inv_indep L₂ ((iso.fiberIso true).toFun (L₁.fiber true).base)]
  dsimp only [z2Inv]
  have hmul := iso.map_mul true true (L₁.fiber true).base (L₁.fiber true).base
  have hunit := iso.map_unit
  change (L₁.fiber false).diff (L₁.mul true true (L₁.fiber true).base (L₁.fiber true).base) L₁.unit =
    (L₂.fiber false).diff (L₂.mul true true ((iso.fiberIso true).toFun (L₁.fiber true).base)
      ((iso.fiberIso true).toFun (L₁.fiber true).base)) L₂.unit
  rw [← hmul, ← hunit]
  let w := L₁.mul true true (L₁.fiber true).base (L₁.fiber true).base
  have hw : w = (L₁.fiber false).act ((L₁.fiber false).diff w L₁.unit) L₁.unit :=
    ((L₁.fiber false).act_diff w L₁.unit).symm
  have hrhs : (L₂.fiber false).diff ((iso.fiberIso false).toFun w) ((iso.fiberIso false).toFun L₁.unit) =
      (L₁.fiber false).diff w L₁.unit := by
    have h1 := congrArg (iso.fiberIso false).toFun hw
    rw [(iso.fiberIso false).map_act] at h1
    rw [h1, (L₂.fiber false).diff_act]
  exact hrhs.symm

private theorem z2Inv_inj {L₁ L₂ : MultLineBundle z2Group z2Group} (h : z2Inv L₁ = z2Inv L₂) :
    Nonempty (MultLineBundleIso L₁ L₂) := by
  refine ⟨{
    fiberIso := fun a =>
      match a with
      | false =>
        { toFun := fun x => (L₂.fiber false).act ((L₁.fiber false).diff x L₁.unit) L₂.unit
          map_act := fun g x => by rw [torsor_diff_act_left, (L₂.fiber false).act_add] }
      | true =>
        { toFun := fun x => (L₂.fiber true).act ((L₁.fiber true).diff x (L₁.fiber true).base) (L₂.fiber true).base
          map_act := fun g x => by rw [torsor_diff_act_left, (L₂.fiber true).act_add] }
    map_mul := fun a b x y => by
      cases a with
      | false =>
        cases b with
        | false =>
          change (L₂.fiber false).act ((L₁.fiber false).diff (L₁.mul false false x y) L₁.unit) L₂.unit =
            L₂.mul false false ((L₂.fiber false).act ((L₁.fiber false).diff x L₁.unit) L₂.unit)
              ((L₂.fiber false).act ((L₁.fiber false).diff y L₁.unit) L₂.unit)
          let gx := (L₁.fiber false).diff x L₁.unit
          let gy := (L₁.fiber false).diff y L₁.unit
          have hx : x = (L₁.fiber false).act gx L₁.unit := ((L₁.fiber false).act_diff x _).symm
          have hy : y = (L₁.fiber false).act gy L₁.unit := ((L₁.fiber false).act_diff y _).symm
          change (L₂.fiber false).act ((L₁.fiber false).diff (L₁.mul false false x y) L₁.unit) L₂.unit =
            L₂.mul false false ((L₂.fiber false).act gx L₂.unit) ((L₂.fiber false).act gy L₂.unit)
          rw [hx, hy, L₁.mul_act_left, L₁.mul_act_right, L₂.mul_act_left, L₂.mul_act_right]
          have hu1 : L₁.mul false false L₁.unit L₁.unit = L₁.unit := L₁.mul_unit_left false L₁.unit
          have hu2 : L₂.mul false false L₂.unit L₂.unit = L₂.unit := L₂.mul_unit_left false L₂.unit
          rw [hu1, hu2, ← (L₁.fiber _).act_add, ← (L₂.fiber _).act_add]
          change (L₂.fiber false).act ((L₁.fiber false).diff ((L₁.fiber false).act (xor gx gy) L₁.unit) L₁.unit) L₂.unit =
            (L₂.fiber false).act (xor gx gy) L₂.unit
          rw [(L₁.fiber false).diff_act]
        | true =>
          let gx := (L₁.fiber false).diff x L₁.unit
          let gy := (L₁.fiber true).diff y (L₁.fiber true).base
          have hx : x = (L₁.fiber false).act gx L₁.unit := ((L₁.fiber false).act_diff x _).symm
          have hy : y = (L₁.fiber true).act gy (L₁.fiber true).base := ((L₁.fiber true).act_diff y _).symm
          change (L₂.fiber true).act ((L₁.fiber true).diff (L₁.mul false true x y) (L₁.fiber true).base) (L₂.fiber true).base =
            L₂.mul false true ((L₂.fiber false).act gx L₂.unit) ((L₂.fiber true).act gy (L₂.fiber true).base)
          rw [hx, hy, L₁.mul_act_left, L₁.mul_act_right, L₂.mul_act_left, L₂.mul_act_right]
          have hu1 : L₁.mul false true L₁.unit (L₁.fiber true).base = (L₁.fiber true).base := L₁.mul_unit_left true (L₁.fiber true).base
          have hu2 : L₂.mul false true L₂.unit (L₂.fiber true).base = (L₂.fiber true).base := L₂.mul_unit_left true (L₂.fiber true).base
          rw [hu1, hu2, ← (L₁.fiber _).act_add, ← (L₂.fiber _).act_add]
          change (L₂.fiber true).act ((L₁.fiber true).diff ((L₁.fiber true).act (xor gx gy) (L₁.fiber true).base) (L₁.fiber true).base) (L₂.fiber true).base =
            (L₂.fiber true).act (xor gx gy) (L₂.fiber true).base
          rw [(L₁.fiber true).diff_act]
      | true =>
        cases b with
        | false =>
          let gx := (L₁.fiber true).diff x (L₁.fiber true).base
          let gy := (L₁.fiber false).diff y L₁.unit
          have hx : x = (L₁.fiber true).act gx (L₁.fiber true).base := ((L₁.fiber true).act_diff x _).symm
          have hy : y = (L₁.fiber false).act gy L₁.unit := ((L₁.fiber false).act_diff y _).symm
          change (L₂.fiber true).act ((L₁.fiber true).diff (L₁.mul true false x y) (L₁.fiber true).base) (L₂.fiber true).base =
            L₂.mul true false ((L₂.fiber true).act gx (L₂.fiber true).base) ((L₂.fiber false).act gy L₂.unit)
          rw [hx, hy, L₁.mul_act_left, L₁.mul_act_right, L₂.mul_act_left, L₂.mul_act_right]
          have h1 : L₁.mul true false (L₁.fiber true).base L₁.unit = (L₁.fiber true).base := by
            have hc := L₁.mul_comm true false (L₁.fiber true).base L₁.unit
            have hu := L₁.mul_unit_left true (L₁.fiber true).base
            exact hc.trans hu
          have h2 : L₂.mul true false (L₂.fiber true).base L₂.unit = (L₂.fiber true).base := by
            have hc := L₂.mul_comm true false (L₂.fiber true).base L₂.unit
            have hu := L₂.mul_unit_left true (L₂.fiber true).base
            exact hc.trans hu
          rw [h1, h2, ← (L₁.fiber _).act_add, ← (L₂.fiber _).act_add]
          change (L₂.fiber true).act ((L₁.fiber true).diff ((L₁.fiber true).act (xor gx gy) (L₁.fiber true).base) (L₁.fiber true).base) (L₂.fiber true).base =
            (L₂.fiber true).act (xor gx gy) (L₂.fiber true).base
          rw [(L₁.fiber true).diff_act]
        | true =>
          let gx := (L₁.fiber true).diff x (L₁.fiber true).base
          let gy := (L₁.fiber true).diff y (L₁.fiber true).base
          have hx : x = (L₁.fiber true).act gx (L₁.fiber true).base := ((L₁.fiber true).act_diff x _).symm
          have hy : y = (L₁.fiber true).act gy (L₁.fiber true).base := ((L₁.fiber true).act_diff y _).symm
          change (L₂.fiber false).act ((L₁.fiber false).diff (L₁.mul true true x y) L₁.unit) L₂.unit =
            L₂.mul true true ((L₂.fiber true).act gx (L₂.fiber true).base) ((L₂.fiber true).act gy (L₂.fiber true).base)
          rw [hx, hy, L₁.mul_act_left, L₁.mul_act_right, L₂.mul_act_left, L₂.mul_act_right,
              ← (L₁.fiber _).act_add, ← (L₂.fiber _).act_add]
          change (L₂.fiber false).act ((L₁.fiber false).diff ((L₁.fiber false).act (xor gx gy) (L₁.mul true true (L₁.fiber true).base (L₁.fiber true).base)) L₁.unit) L₂.unit =
            (L₂.fiber false).act (xor gx gy) (L₂.mul true true (L₂.fiber true).base (L₂.fiber true).base)
          rw [torsor_diff_act_left]
          have hm1 : (L₁.fiber false).diff (L₁.mul true true (L₁.fiber true).base (L₁.fiber true).base) L₁.unit = z2Inv L₁ := rfl
          have hm2 : L₂.mul true true (L₂.fiber true).base (L₂.fiber true).base = (L₂.fiber false).act (z2Inv L₂) L₂.unit :=
            ((L₂.fiber false).act_diff _ L₂.unit).symm
          rw [hm1, hm2, ← (L₂.fiber false).act_add, h]
    map_unit := by
      dsimp only
      rw [torsor_diff_self, (L₂.fiber false).act_zero] }⟩

private abbrev z2CurveData : SmoothCurveJacobianData where
  Gm := z2Group
  X := Bool
  p0 := false
  JX := z2Group
  aj := id
  aj_p0 := rfl
  P := fun b => if b then z2NonTrivBundle else TrivialMultLineBundle z2Group z2Group
  P_p0_triv :=
    { fiberIso := fun _ => { toFun := id, map_act := fun _ _ => rfl }
      map_mul := fun _ _ _ _ => rfl
      map_unit := rfl }
  LineBundleOnX := Bool
  IsoX := Eq
  classX := id
  classX_iso := id
  pullbackAJ := z2Inv
  pullbackAJ_iso := z2Inv_iso
  pullbackAJ_tensor := fun L₁ L₂ => by
    dsimp only [z2Inv, TensorMult, TensorTorsor]
    rfl
  pullbackAJ_dual := fun L => rfl
  pullbackAJ_triv := rfl
  pullbackAJ_inj := z2Inv_inj
  poincareSlice := id
  poincareSlice_class := fun _ => rfl
  poincare_symmetry := fun q => by cases q <;> rfl

private theorem witness_exists :
    ∃ (D : SmoothCurveJacobianData) (p1 p2 : D.X),
      D.aj p1 ≠ D.aj p2 ∧
      ¬ ExtSplits (NodalJacExt D p1 p2) ∧
      ExtSplits (NodalJacExt D p1 p1) := by
  refine ⟨z2CurveData, true, false, (by intro h; cases h), ?_, ?_⟩
  · rw [nodalJac_splits_iff z2CurveData true false]; intro h; cases h
  · exact (nodalJac_splits_iff z2CurveData true true).mpr rfl

end OMA.S_mo_432305.Proof

theorem OMA.solution : type_of% @OMA.S_mo_432305.main :=
  ⟨OMA.S_mo_432305.Proof.wb_picToExt_extToPic,
   OMA.S_mo_432305.Proof.wb_extToPic_picToExt,
   OMA.S_mo_432305.Proof.wb_baerSum_tensor,
   OMA.S_mo_432305.Proof.wb_splits_iff_trivial,
   OMA.S_mo_432305.Proof.conjGluing_eq_self,
   OMA.S_mo_432305.Proof.nodalJac_iso_tensor,
   OMA.S_mo_432305.Proof.nodalJac_ajDualMap,
   OMA.S_mo_432305.Proof.basepoint_indep,
   OMA.S_mo_432305.Proof.nodalJac_splits_iff,
   OMA.S_mo_432305.Proof.witness_exists⟩
