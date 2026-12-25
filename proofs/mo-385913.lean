import OMAStatements.S_mo_385913
import Mathlib

namespace OMA_H_S
open CategoryTheory Opposite OMA.S_mo_385913

variable {C : Type 1} [Category.{0} C] {K : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{1}}

lemma mc (F : Cᵒᵖ ⥤ Type 1) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (p : F.obj (op U)) :
    F.map g.op (F.map f.op p) = F.map (g ≫ f).op p := by
  rw [op_comp, F.map_comp]; rfl

lemma mi (F : Cᵒᵖ ⥤ Type 1) {U : C} (p : F.obj (op U)) : F.map (𝟙 U).op p = p := by
  rw [op_id, F.map_id]; rfl

lemma gc {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (p : G.obj (op U)) :
    G.map g.op (G.map f.op p) = G.map (g ≫ f).op p := by
  rw [op_comp, G.map_comp]; rfl

lemma gi {U : C} (p : G.obj (op U)) : G.map (𝟙 U).op p = p := by
  rw [op_id, G.map_id]; rfl

lemma ext' {P Q : Torsor K G} {T : C} (x y : IsoOver P Q T)
    (h : ∀ U (f : U ⟶ T) p, x.app U f p = y.app U f p) : x = y := by
  have : x.app = y.app := by
    funext U f p; exact h U f p
  cases x; cases y; cases this; rfl

lemma sep (P : Torsor K G) {U : C} (R : Sieve U) (hR : R ∈ K U) (a b : P.sec.obj (op U))
    (h : ∀ V (f : V ⟶ U), R f → P.sec.map f.op a = P.sec.map f.op b) : a = b :=
  (P.isSheaf R hR).isSeparatedFor.ext (fun V f hf => h V f hf)

lemma cancel (P : Torsor K G) {U : C} (g h : G.obj (op U)) (p : P.sec.obj (op U))
    (e : P.act g p = P.act h p) : g = h :=
  (P.simplyTransitive p (P.act h p)).unique e rfl

def cov (P : Torsor K G) (T : C) : Sieve T where
  arrows V _ := Nonempty (P.sec.obj (op V))
  downward_closed {_ _ _} h g := h.map (fun p => P.sec.map g.op p)

lemma cov_mem (P : Torsor K G) (T : C) : cov P T ∈ K T := by
  obtain ⟨R, hR, h⟩ := P.locallyNonempty T
  exact K.superset_covering (fun V f hf => h f hf) hR

lemma glue (P Q : Torsor K G) : Presieve.IsSheaf K (isom P Q) := by
  intro T S0 hS x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).1 hx
  have key : ∀ (V W : C) (f : V ⟶ T) (hf : S0 f) (l : W ⟶ V) (U : C) (k : U ⟶ W) p,
      (x (l ≫ f) (S0.downward_closed hf l)).app U k p = (x f hf).app U (k ≫ l) p := by
    intro V W f hf l U k p
    rw [hx' f l hf]; rfl
  have key2 : ∀ (W U : C) (f g : W ⟶ T) (hf : S0 f) (hg : S0 g) (e : f = g) (k : U ⟶ W) p,
      (x f hf).app U k p = (x g hg).app U k p := by
    intro W U f g hf hg e k p; subst e; rfl
  have loc : ∀ (U : C) (g : U ⟶ T) (p : P.sec.obj (op U)), ∃ q : Q.sec.obj (op U),
      ∀ (W : C) (h : W ⟶ U) (hh : S0 (h ≫ g)),
        Q.sec.map h.op q = (x (h ≫ g) hh).app W (𝟙 W) (P.sec.map h.op p) := by
    intro U g p
    have hc : S0.pullback g ∈ K U := K.pullback_stable g hS
    let y : Presieve.FamilyOfElements Q.sec (S0.pullback g).arrows :=
      fun W h hh => (x (h ≫ g) hh).app W (𝟙 W) (P.sec.map h.op p)
    have hy : y.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro W W' h l hh
      show (x ((l ≫ h) ≫ g) _).app W' (𝟙 W') (P.sec.map (l ≫ h).op p)
        = Q.sec.map l.op ((x (h ≫ g) hh).app W (𝟙 W) (P.sec.map h.op p))
      rw [(x (h ≫ g) hh).map_app, mc P.sec]
      refine (key2 W' W' ((l ≫ h) ≫ g) (l ≫ h ≫ g) (by rw [Category.assoc]; exact S0.downward_closed hh l)
        (S0.downward_closed hh l) (Category.assoc _ _ _) _ _).trans ?_
      rw [key W W' (h ≫ g) hh l]
      simp
    refine ⟨(Q.isSheaf _ hc).amalgamate y hy, fun W h hh => ?_⟩
    exact (Q.isSheaf _ hc).valid_glue hy h hh
  choose F hF using loc
  have hc : ∀ (U : C) (g : U ⟶ T), S0.pullback g ∈ K U := fun U g => K.pullback_stable g hS
  have mapapp : ∀ (U V : C) (h : V ⟶ U) (f : U ⟶ T) (p : P.sec.obj (op U)),
      Q.sec.map h.op (F U f p) = F V (h ≫ f) (P.sec.map h.op p) := by
    intro U V h f p
    refine sep Q _ (hc V (h ≫ f)) _ _ fun W l hl => ?_
    have hl' : S0 ((l ≫ h) ≫ f) := by rw [Category.assoc]; exact hl
    rw [mc Q.sec, hF U f p W (l ≫ h) hl', hF V (h ≫ f) _ W l hl, mc P.sec]
    exact key2 _ _ _ _ _ _ (Category.assoc _ _ _) _ _
  have inj : ∀ (U : C) (f : U ⟶ T), Function.Injective (F U f) := by
    intro U f p p' e
    refine sep P _ (hc U f) _ _ fun W l hl => ?_
    apply ((x (l ≫ f) hl).bijective W (𝟙 W)).1
    rw [← hF U f p W l hl, ← hF U f p' W l hl, e]
  have surj : ∀ (U : C) (f : U ⟶ T), Function.Surjective (F U f) := by
    intro U f q
    have ex : ∀ (W : C) (h : W ⟶ U), S0 (h ≫ f) →
        ∃ p : P.sec.obj (op W), F W (h ≫ f) p = Q.sec.map h.op q := by
      intro W h hh
      obtain ⟨p, hp⟩ := ((x (h ≫ f) hh).bijective W (𝟙 W)).2 (Q.sec.map h.op q)
      refine ⟨p, ?_⟩
      have := hF W (h ≫ f) p W (𝟙 W) (by rw [Category.id_comp]; exact hh)
      rw [mi Q.sec, mi P.sec] at this
      rw [this, ← hp]
      exact key2 _ _ _ _ _ _ (Category.id_comp _) _ _
    let y : Presieve.FamilyOfElements P.sec (S0.pullback f).arrows :=
      fun W h hh => (ex W h hh).choose
    have hy : y.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro W W' h l hh
      apply inj W' ((l ≫ h) ≫ f)
      show F W' ((l ≫ h) ≫ f) (ex W' (l ≫ h) ((Sieve.pullback f S0).downward_closed hh l)).choose
        = F W' ((l ≫ h) ≫ f) (P.sec.map l.op (ex W h hh).choose)
      rw [(ex W' (l ≫ h) ((Sieve.pullback f S0).downward_closed hh l)).choose_spec]
      have e2 : F W' ((l ≫ h) ≫ f) (P.sec.map l.op (ex W h hh).choose)
          = F W' (l ≫ h ≫ f) (P.sec.map l.op (ex W h hh).choose) := by
        rw [Category.assoc]
      rw [e2, ← mapapp, (ex W h hh).choose_spec, mc Q.sec]
    refine ⟨(P.isSheaf _ (hc U f)).amalgamate y hy, ?_⟩
    refine sep Q _ (hc U f) _ _ fun W l hl => ?_
    rw [mapapp, (P.isSheaf _ (hc U f)).valid_glue hy l hl]
    exact (ex W l hl).choose_spec
  have act' : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)),
      F U f (P.act g p) = Q.act g (F U f p) := by
    intro U f g p
    refine sep Q _ (hc U f) _ _ fun W l hl => ?_
    rw [hF U f _ W l hl, Q.map_act, hF U f p W l hl, P.map_act, (x (l ≫ f) hl).app_act]
  let φ : IsoOver P Q T :=
    { app := F
      bijective := fun U f => ⟨inj U f, surj U f⟩
      map_app := mapapp
      app_act := act' }
  refine ⟨φ, ?_, ?_⟩
  · intro V f hf
    refine ext' _ _ fun U k p => ?_
    show F U (k ≫ f) p = (x f hf).app U k p
    refine sep Q _ (hc U (k ≫ f)) _ _ fun W l hl => ?_
    rw [hF U (k ≫ f) p W l hl, (x f hf).map_app]
    refine (key2 W W (l ≫ k ≫ f) ((l ≫ k) ≫ f) hl (S0.downward_closed hf (l ≫ k))
      (Category.assoc _ _ _).symm _ _).trans ?_
    rw [key V W f hf (l ≫ k) W (𝟙 W), Category.id_comp]
  · intro ψ hψ
    change IsoOver P Q T at ψ
    refine ext' _ _ fun U g p => ?_
    show IsoOver.app ψ U g p = F U g p
    refine sep Q _ (hc U g) _ _ fun W l hl => ?_
    rw [hF U g p W l hl]
    refine (IsoOver.map_app (P := P) (Q := Q) ψ U W l g p).trans ?_
    have := congrArg (fun z : IsoOver P Q W => z.app W (𝟙 W) (P.sec.map l.op p)) (hψ (l ≫ g) hl)
    refine Eq.trans ?_ this
    show _ = IsoOver.app ψ W (𝟙 W ≫ l ≫ g) _
    rw [Category.id_comp]

def act_ (P Q : Torsor K G) {T : C} (g : G.obj (op T)) (φ : IsoOver P Q T) : IsoOver P Q T where
  app U f p := Q.act (G.map f.op g) (φ.app U f p)
  bijective U f := by
    constructor
    · intro p p' e
      apply (φ.bijective U f).1
      have := congrArg (Q.act (G.map f.op g)⁻¹) e
      rwa [← Q.mul_act, ← Q.mul_act, inv_mul_cancel, Q.one_act, Q.one_act] at this
    · intro q
      obtain ⟨p, hp⟩ := (φ.bijective U f).2 (Q.act (G.map f.op g)⁻¹ q)
      refine ⟨p, ?_⟩
      show Q.act _ (φ.app U f p) = q
      rw [hp, ← Q.mul_act, mul_inv_cancel, Q.one_act]
  map_app U V h f p := by
    rw [Q.map_act, φ.map_app, gc]
  app_act U f h p := by
    rw [φ.app_act, ← Q.mul_act, ← Q.mul_act, mul_comm]

def tor (hG : ∀ T : C, ∀ R ∈ K T, Presieve.IsSheafFor (G ⋙ forget CommGrpCat.{1}) R.arrows)
    (P Q : Torsor K G) : Torsor K G where
  sec := isom P Q
  isSheaf := glue P Q
  act g φ := act_ P Q g φ
  one_act φ := by
    refine ext' _ _ fun U f p => ?_
    show Q.act (G.map f.op 1) (φ.app U f p) = _
    rw [map_one, Q.one_act]
  mul_act g h φ := by
    refine ext' _ _ fun U f p => ?_
    show Q.act (G.map f.op (g * h)) (φ.app U f p)
      = Q.act (G.map f.op g) (Q.act (G.map f.op h) (φ.app U f p))
    rw [map_mul, Q.mul_act]
  map_act {U V} f g φ := by
    refine ext' _ _ fun W k p => ?_
    show Q.act (G.map (k ≫ f).op g) (φ.app W (k ≫ f) p)
      = Q.act (G.map k.op (G.map f.op g)) (φ.app W (k ≫ f) p)
    rw [gc]
  simplyTransitive {T} φ ψ := by
    have hR := cov_mem P T
    have diff : ∀ (V : C) (f : V ⟶ T), Nonempty (P.sec.obj (op V)) →
        ∃ g : G.obj (op V), ∀ p, Q.act g (φ.app V f p) = ψ.app V f p := by
      intro V f ⟨p0⟩
      obtain ⟨g, hg, _⟩ := Q.simplyTransitive (φ.app V f p0) (ψ.app V f p0)
      refine ⟨g, fun p => ?_⟩
      obtain ⟨h, hh, _⟩ := P.simplyTransitive p0 p
      rw [← hh, φ.app_act, ψ.app_act, ← hg, ← Q.mul_act, ← Q.mul_act, mul_comm]
    let y : Presieve.FamilyOfElements (G ⋙ forget CommGrpCat.{1}) (cov P T).arrows :=
      fun V f hf => (diff V f hf).choose
    have hy : y.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro V W f l hf
      have hW : Nonempty (P.sec.obj (op W)) := (cov P T).downward_closed hf l
      obtain ⟨p0⟩ := id hf
      apply cancel Q _ _ (φ.app W (l ≫ f) (P.sec.map l.op p0))
      refine ((diff W (l ≫ f) hW).choose_spec _).trans ?_
      show _ = Q.act (G.map l.op (diff V f hf).choose) _
      rw [← φ.map_app, ← Q.map_act, (diff V f hf).choose_spec, ψ.map_app]
    let g : G.obj (op T) := (hG T _ hR).amalgamate y hy
    have hg : ∀ (V : C) (f : V ⟶ T) (hf : Nonempty (P.sec.obj (op V))),
        G.map f.op g = (diff V f hf).choose :=
      fun V f hf => (hG T _ hR).valid_glue hy f hf
    have eq1 : act_ P Q g φ = ψ := by
      refine ext' _ _ fun U f p => ?_
      show Q.act (G.map f.op g) (φ.app U f p) = ψ.app U f p
      refine sep Q _ (K.pullback_stable f hR) _ _ fun W l hl => ?_
      have hl' : Nonempty (P.sec.obj (op W)) := hl
      rw [Q.map_act, φ.map_app, ψ.map_app, gc, hg W (l ≫ f) hl']
      exact (diff W (l ≫ f) hl').choose_spec _
    refine ⟨g, eq1, fun g' (e : act_ P Q g' φ = ψ) => ?_⟩
    have : ∀ V (f : V ⟶ T), Nonempty (P.sec.obj (op V)) → G.map f.op g' = G.map f.op g := by
      intro V f ⟨p⟩
      apply cancel Q _ _ (φ.app V f p)
      exact congrArg (fun z : IsoOver P Q T => z.app V f p) (e.trans eq1.symm)
    exact (hG T _ hR).isSeparatedFor.ext (fun V f hf => this V f hf)
  locallyNonempty T := by
    refine ⟨cov P T ⊓ cov Q T, K.intersection_covering (cov_mem P T) (cov_mem Q T), ?_⟩
    intro V f ⟨⟨p0⟩, ⟨q0⟩⟩
    have d : ∀ (U : C) (k : U ⟶ V) (p : P.sec.obj (op U)),
        ∃ h : G.obj (op U), P.act h (P.sec.map k.op p0) = p :=
      fun U k p => (P.simplyTransitive _ p).exists
    choose δ hδ using d
    have uniq : ∀ (U : C) (k : U ⟶ V) (h : G.obj (op U)),
        δ U k (P.act h (P.sec.map k.op p0)) = h :=
      fun U k h => cancel P _ _ _ (hδ U k _)
    refine ⟨{ app := fun U k p => Q.act (δ U k p) (Q.sec.map k.op q0)
              bijective := ?_, map_app := ?_, app_act := ?_ }⟩
    · intro U k
      constructor
      · intro p p' e
        have := cancel Q _ _ _ e
        rw [← hδ U k p, ← hδ U k p', this]
      · intro q
        obtain ⟨h, hh, _⟩ := Q.simplyTransitive (Q.sec.map k.op q0) q
        refine ⟨P.act h (P.sec.map k.op p0), ?_⟩
        show Q.act (δ U k _) _ = q
        rw [uniq, hh]
    · intro U W h k p
      rw [Q.map_act, mc Q.sec]
      congr 1
      apply cancel P _ _ (P.sec.map (h ≫ k).op p0)
      rw [hδ, ← mc P.sec, ← P.map_act, hδ]
    · intro U k g p
      rw [← Q.mul_act]
      congr 1
      apply cancel P _ _ (P.sec.map k.op p0)
      rw [hδ, P.mul_act, hδ]

end OMA_H_S

open CategoryTheory Opposite OMA.S_mo_385913 in
theorem OMA.solution : type_of% @OMA.S_mo_385913.main := by
  intro J G hG
  have hsh : ∀ S : AlgebraicGeometry.Scheme.{0},
      Presieve.IsSheaf (J.over S) (restrict G S ⋙ forget CommGrpCat.{1}) := by
    intro S
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      ((J.overPullback (Type 1) S).obj
        ⟨G ⋙ forget CommGrpCat.{1}, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩).property
  have triv : ∀ S : AlgebraicGeometry.Scheme.{0}, ∃ E : TorsorOver J G S,
        E.sec = restrict G S ⋙ forget CommGrpCat.{1} ∧
        ∀ P : TorsorOver J G S, Representable P.sec ↔ Representable (isom E P) := by
    intro S
    let E : TorsorOver J G S :=
      { sec := restrict G S ⋙ forget CommGrpCat.{1}
        isSheaf := hsh S
        act := fun {U} g p => (g * (show (restrict G S).obj (op U) from p))
        one_act := fun p => one_mul _
        mul_act := fun g h p => mul_assoc _ _ _
        map_act := fun f g p => map_mul ((restrict G S).map f.op).hom g _
        simplyTransitive := fun {U} p q => by
          let a : (restrict G S).obj (op U) := p
          let b : (restrict G S).obj (op U) := q
          refine ⟨b * a⁻¹, inv_mul_cancel_right b a, fun g (hg : g * a = b) => ?_⟩
          rw [← hg, mul_inv_cancel_right]
        locallyNonempty := fun U => ⟨⊤, (J.over S).top_mem U, fun V _ _ =>
          ⟨(1 : (restrict G S).obj (op V))⟩⟩ }
    refine ⟨E, rfl, fun P => ?_⟩
    let one : ∀ T : Over S, E.sec.obj (op T) := fun T => (1 : (restrict G S).obj (op T))
    let ev : ∀ T : Over S, IsoOver E P T → P.sec.obj (op T) := fun T φ => φ.app T (𝟙 T) (one T)
    have nat : ∀ (T T' : Over S) (t : T' ⟶ T) (φ : IsoOver E P T),
        P.sec.map t.op (ev T φ) = ev T' ((isom E P).map t.op φ) := by
      intro T T' t φ
      show P.sec.map t.op (φ.app T (𝟙 T) (one T)) = φ.app T' (𝟙 T' ≫ t) (one T')
      rw [φ.map_app, Category.id_comp, Category.comp_id]
      congr 1
      exact map_one ((restrict G S).map t.op).hom
    have inj : ∀ T, Function.Injective (ev T) := by
      intro T φ ψ e
      refine OMA_H_S.ext' _ _ fun U f p => ?_
      let h : (restrict G S).obj (op U) := p
      have hp : p = E.act h (one U) := (mul_one h).symm
      have : ∀ χ : IsoOver E P T, χ.app U f (one U) = P.sec.map f.op (ev T χ) := by
        intro χ
        show _ = P.sec.map f.op (χ.app T (𝟙 T) (one T))
        rw [χ.map_app, Category.comp_id]
        congr 1
        exact (map_one ((restrict G S).map f.op).hom).symm
      rw [hp, φ.app_act, ψ.app_act, this, this, e]
    have surj : ∀ T, Function.Surjective (ev T) := by
      intro T q
      let ρ : ∀ (U : Over S), (U ⟶ T) → E.sec.obj (op U) → P.sec.obj (op U) :=
        fun U f h => P.act (show (restrict G S).obj (op U) from h) (P.sec.map f.op q)
      refine ⟨{ app := ρ, bijective := ?_, map_app := ?_, app_act := ?_ }, ?_⟩
      · intro U f
        constructor
        · intro a b e
          exact OMA_H_S.cancel P _ _ _ e
        · intro r
          obtain ⟨g, hg, _⟩ := P.simplyTransitive (P.sec.map f.op q) r
          exact ⟨g, hg⟩
      · intro U V h f p
        show P.sec.map h.op (P.act _ _) = P.act _ _
        rw [P.map_act, OMA_H_S.mc P.sec]
        rfl
      · intro U f g p
        exact P.mul_act _ _ _
      · show P.act (1 : (restrict G S).obj (op T)) (P.sec.map (𝟙 T).op q) = q
        rw [P.one_act, OMA_H_S.mi P.sec]
    constructor
    · rintro ⟨X, x, hx⟩
      obtain ⟨φ, hφ⟩ := surj X x
      refine ⟨X, φ, fun T y => ?_⟩
      obtain ⟨f, hf, hu⟩ := hx T (ev T y)
      refine ⟨f, inj T ?_, fun g hg => hu g ?_⟩
      · rw [← nat, hφ]; exact hf
      · have := congrArg (ev T) hg
        rw [← nat, hφ] at this
        exact this
    · rintro ⟨X, x, hx⟩
      refine ⟨X, ev X x, fun T y => ?_⟩
      obtain ⟨ψ, hψ⟩ := surj T y
      obtain ⟨f, hf, hu⟩ := hx T ψ
      refine ⟨f, ?_, fun g hg => hu g (inj T ((nat X T g x).symm.trans (hg.trans hψ.symm)))⟩
      show P.sec.map f.op (ev X x) = y
      exact (nat X T f x).trans (by rw [hf, hψ])
  refine ⟨triv, fun h S P => ?_, fun h S P Q => ?_⟩
  · obtain ⟨E, _, hE⟩ := triv S
    exact (hE P).2 (h S E P)
  · have hR : ∀ T : Over S, ∀ R ∈ (J.over S) T,
        Presieve.IsSheafFor (restrict G S ⋙ forget CommGrpCat.{1}) R.arrows :=
      fun T R hR => hsh S R hR
    exact h S (OMA_H_S.tor hR P Q)
