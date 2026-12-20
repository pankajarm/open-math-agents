import OMAStatements.S_mo_440037
import Mathlib
-- Credit: @pankajarm

namespace X440037
open OMA.S_mo_440037

section G
variable (G : Grpd)

theorem c1 {w x y : G.Obj} (f : G.Hom x y) (g : G.Hom w x) : G.comp (G.inv f) (G.comp f g) = g := by
  rw [← G.assoc, G.inv_comp, G.id_comp]
theorem c2 {w x y : G.Obj} (f : G.Hom x y) (g : G.Hom w y) : G.comp f (G.comp (G.inv f) g) = g := by
  rw [← G.assoc, G.comp_inv, G.id_comp]
theorem lc {x y z : G.Obj} (g : G.Hom y z) {f f' : G.Hom x y} (h : G.comp g f = G.comp g f') :
    f = f' := by
  have := congrArg (G.comp (G.inv g)) h
  rwa [c1, c1] at this
theorem rc {x y z : G.Obj} (g : G.Hom x y) {f f' : G.Hom y z} (h : G.comp f g = G.comp f' g) :
    f = f' := by
  have := congrArg (fun k => G.comp k (G.inv g)) h
  simp only [G.assoc, G.comp_inv, G.comp_id] at this
  exact this
theorem inv_inv' {x y : G.Obj} (f : G.Hom x y) : G.inv (G.inv f) = f := by
  apply rc G (G.inv f); rw [G.inv_comp, G.comp_inv]

end G

theorem eqToHom_trans {G : Grpd} {a b c : G.Obj} (p : a = b) (q : b = c) :
    G.comp (eqToHom q) (eqToHom p) = eqToHom (p.trans q) := by
  subst p; subst q; exact G.id_comp _
theorem map_eqToHom {G H : Grpd} (F : GrpdFunctor G H) {a b : G.Obj} (p : a = b) :
    F.map (eqToHom p) = eqToHom (congrArg F.obj p) := by
  subst p; exact F.map_id _
theorem eqToHom_refl {G : Grpd} {a : G.Obj} (p : a = a) : eqToHom p = G.id a := rfl

theorem hnat {X Y : Grpd} {E K : GrpdFunctor X Y} (h : E = K) {a b : X.Obj} (f : X.Hom a b) :
    Y.comp (eqToHom (congrArg (fun T => T.obj b) h)) (E.map f) =
      Y.comp (K.map f) (eqToHom (congrArg (fun T => T.obj a) h)) := by
  subst h; simp only [eqToHom, Y.id_comp, Y.comp_id]

theorem map_inv {G H : Grpd} (F : GrpdFunctor G H) {a b : G.Obj} (f : G.Hom a b) :
    F.map (G.inv f) = H.inv (F.map f) := by
  apply rc H (F.map f)
  rw [← F.map_comp, G.inv_comp, F.map_id, H.inv_comp]

def FFP {G H : Grpd} (F : GrpdFunctor G H) : Prop :=
  ∀ a b : G.Obj, Function.Bijective (@GrpdFunctor.map G H F a b)
def ESOP {G H : Grpd} (F : GrpdFunctor G H) : Prop :=
  ∀ h : H.Obj, ∃ g : G.Obj, Nonempty (H.Hom (F.obj g) h)
def FFE {G H : Grpd} (F : GrpdFunctor G H) : Prop := FFP F ∧ ESOP F

theorem equiv_ffe {G H : Grpd} (e : GrpdEquiv G H) : FFE e.toFun := by
  obtain ⟨F, K, η, ε⟩ := e
  have Ff : ∀ a b (f f' : G.Hom a b), F.map f = F.map f' → f = f' := by
    intro a b f f' h
    have h1 := η.naturality f
    have h2 := η.naturality f'
    simp only [compGrpdFunctor, idGrpdFunctor] at h1 h2
    rw [h] at h1
    rw [← h2] at h1
    exact lc G _ h1
  have Kf : ∀ a b (f f' : H.Hom a b), K.map f = K.map f' → f = f' := by
    intro a b f f' h
    have h1 := ε.naturality f
    have h2 := ε.naturality f'
    simp only [compGrpdFunctor, idGrpdFunctor] at h1 h2
    rw [h, h2] at h1
    exact (rc H _ h1).symm
  refine ⟨fun a b => ⟨fun f f' h => Ff a b f f' h, fun k => ?_⟩, fun h => ⟨K.obj h, ⟨ε.app h⟩⟩⟩
  refine ⟨G.comp (G.inv (η.app b)) (G.comp (K.map k) (η.app a)), ?_⟩
  apply Kf
  have h1 := η.naturality (G.comp (G.inv (η.app b)) (G.comp (K.map k) (η.app a)))
  simp only [compGrpdFunctor, idGrpdFunctor] at h1
  rw [c2] at h1
  exact (rc G _ h1).symm

section mk
variable {G H : Grpd} (F : GrpdFunctor G H) (hf : FFP F) (he : ESOP F)

noncomputable def pre {a b : G.Obj} (k : H.Hom (F.obj a) (F.obj b)) : G.Hom a b :=
  Classical.choose ((hf a b).2 k)
theorem pre_spec {a b : G.Obj} (k : H.Hom (F.obj a) (F.obj b)) : F.map (pre F hf k) = k :=
  Classical.choose_spec ((hf a b).2 k)
noncomputable def gob (h : H.Obj) : G.Obj := Classical.choose (he h)
noncomputable def eps (h : H.Obj) : H.Hom (F.obj (gob F he h)) h :=
  Classical.choice (Classical.choose_spec (he h))

noncomputable def invF : GrpdFunctor H G where
  obj := gob F he
  map {h h'} k := pre F hf (H.comp (H.inv (eps F he h')) (H.comp k (eps F he h)))
  map_id h := by
    apply (hf _ _).1
    rw [pre_spec, F.map_id, H.id_comp, H.inv_comp]
  map_comp g f := by
    apply (hf _ _).1
    rw [pre_spec, F.map_comp, pre_spec, pre_spec]
    simp only [H.assoc, c2]

noncomputable def mkEquiv : GrpdEquiv G H where
  toFun := F
  invFun := invF F hf he
  unitIso :=
    { app := fun a => pre F hf (H.inv (eps F he (F.obj a)))
      naturality := by
        intro x y f
        apply (hf _ _).1
        simp only [compGrpdFunctor, idGrpdFunctor, invF]
        rw [F.map_comp, F.map_comp, pre_spec, pre_spec, pre_spec]
        simp only [H.assoc, H.comp_inv, H.comp_id] }
  counitIso :=
    { app := fun h => eps F he h
      naturality := by
        intro x y f
        simp only [compGrpdFunctor, idGrpdFunctor, invF]
        rw [pre_spec, c2] }
end mk

theorem ffe_equiv {G H : Grpd} (F : GrpdFunctor G H) (h : FFE F) : ∃ e : GrpdEquiv G H, e.toFun = F :=
  ⟨mkEquiv F h.1 h.2, rfl⟩
theorem ffe_iff {G H : Grpd} (F : GrpdFunctor G H) : (∃ e : GrpdEquiv G H, e.toFun = F) ↔ FFE F := by
  constructor
  · rintro ⟨e, rfl⟩; exact equiv_ffe e
  · exact ffe_equiv F

theorem ffe_comp {A B C : Grpd} (K : GrpdFunctor B C) (F : GrpdFunctor A B) (hK : FFE K) (hF : FFE F) :
    FFE (compGrpdFunctor K F) := by
  refine ⟨fun a b => (hK.1 _ _).comp (hF.1 a b), fun c => ?_⟩
  obtain ⟨m, ⟨k⟩⟩ := hK.2 c
  obtain ⟨g, ⟨f⟩⟩ := hF.2 m
  exact ⟨g, ⟨C.comp k (K.map f)⟩⟩

theorem ffe_left {A B C : Grpd} (K : GrpdFunctor B C) (F : GrpdFunctor A B) (hK : FFE K)
    (hKF : FFE (compGrpdFunctor K F)) : FFE F := by
  refine ⟨fun a b => ⟨fun f f' h => (hKF.1 a b).1 (by
      show K.map (F.map f) = K.map (F.map f')
      rw [h]), fun k => ?_⟩, fun m => ?_⟩
  · obtain ⟨f, hf⟩ := (hKF.1 a b).2 (K.map k)
    exact ⟨f, (hK.1 _ _).1 hf⟩
  · obtain ⟨g, ⟨k⟩⟩ := hKF.2 (K.obj m)
    obtain ⟨f, _⟩ := (hK.1 _ _).2 k
    exact ⟨g, ⟨f⟩⟩

theorem ffe_natiso {X Y : Grpd} (P Q : GrpdFunctor X Y) (θ : ∀ u, Y.Hom (P.obj u) (Q.obj u))
    (hθ : ∀ {u v} (α : X.Hom u v), Y.comp (θ v) (P.map α) = Y.comp (Q.map α) (θ u)) :
    FFE P → FFE Q := by
  intro hP
  have key : ∀ {u v} (α : X.Hom u v), Q.map α = Y.comp (θ v) (Y.comp (P.map α) (Y.inv (θ u))) := by
    intro u v α
    rw [← Y.assoc, hθ, Y.assoc, Y.comp_inv, Y.comp_id]
  refine ⟨fun a b => ⟨fun f f' h => ?_, fun k => ?_⟩, fun h => ?_⟩
  · rw [key, key] at h
    exact (hP.1 a b).1 (rc Y _ (lc Y _ h))
  · obtain ⟨f, hf⟩ := (hP.1 a b).2 (Y.comp (Y.inv (θ b)) (Y.comp k (θ a)))
    refine ⟨f, ?_⟩
    rw [key, hf]; simp only [Y.assoc, c2, Y.comp_inv, Y.comp_id]
  · obtain ⟨g, ⟨k⟩⟩ := hP.2 h
    exact ⟨g, ⟨Y.comp k (Y.inv (θ g))⟩⟩

theorem ffe_natiso_iff {X Y : Grpd} (P Q : GrpdFunctor X Y) (θ : ∀ u, Y.Hom (P.obj u) (Q.obj u))
    (hθ : ∀ {u v} (α : X.Hom u v), Y.comp (θ v) (P.map α) = Y.comp (Q.map α) (θ u)) :
    FFE P ↔ FFE Q := by
  refine ⟨ffe_natiso P Q θ hθ, ffe_natiso Q P (fun u => Y.inv (θ u)) ?_⟩
  intro u v α
  apply lc Y (θ v)
  rw [c2, ← Y.assoc, hθ, Y.assoc, Y.comp_inv, Y.comp_id]


/-- fibre functor from levelwise data -/
def fibF {W V : SimplicialGrpd} (f0 : GrpdFunctor W.G0 V.G0) (f1 : GrpdFunctor W.G1 V.G1)
    (h0 : compGrpdFunctor V.d0 f1 = compGrpdFunctor f0 W.d0)
    (h1 : compGrpdFunctor V.d1 f1 = compGrpdFunctor f0 W.d1) (x y : W.G0.Obj) :
    GrpdFunctor (MapGrpd W x y) (MapGrpd V (f0.obj x) (f0.obj y)) where
  obj u :=
    { e := f1.obj u.e
      iso :=
        (V.G0.comp (f0.map u.iso.1) (eqToHom (congrArg (fun K => K.obj u.e) h1)),
         V.G0.comp (f0.map u.iso.2) (eqToHom (congrArg (fun K => K.obj u.e) h0))) }
  map {u v} α :=
    { fe := f1.map α.fe
      comm := by
        have hc1 : W.G0.comp v.iso.1 (W.d1.map α.fe) = u.iso.1 := congrArg Prod.fst α.comm
        have hc0 : W.G0.comp v.iso.2 (W.d0.map α.fe) = u.iso.2 := congrArg Prod.snd α.comm
        have hnat1 := hnat h1 α.fe
        have hnat0 := hnat h0 α.fe
        dsimp only [compGrpdFunctor] at hnat1 hnat0
        apply Prod.ext
        · change V.G0.comp (V.G0.comp (f0.map v.iso.1) (eqToHom _)) (V.d1.map (f1.map α.fe)) =
                 V.G0.comp (f0.map u.iso.1) (eqToHom _)
          erw [V.G0.assoc, hnat1, ← V.G0.assoc, ← f0.map_comp, hc1]; rfl
        · change V.G0.comp (V.G0.comp (f0.map v.iso.2) (eqToHom _)) (V.d0.map (f1.map α.fe)) =
                 V.G0.comp (f0.map u.iso.2) (eqToHom _)
          erw [V.G0.assoc, hnat0, ← V.G0.assoc, ← f0.map_comp, hc0]; rfl }
  map_id u := by
    simp only [MapGrpd, HomotopyFiber, f1.map_id]
  map_comp β α := by
    simp only [MapGrpd, HomotopyFiber, f1.map_comp]

theorem mapOn_eq {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) (x y : W.G0.Obj) :
    mapOnMapGrpd F x y = fibF F.f0 F.f1 F.comm_d0 F.comm_d1 x y := rfl

theorem fibHom_ext {W : SimplicialGrpd} {x y : W.G0.Obj} {u v : (MapGrpd W x y).Obj}
    (f g : (MapGrpd W x y).Hom u v) (h : f.fe = g.fe) : f = g := by
  cases f; cases g; cases h; rfl

theorem compo {W0 V0 W1 V1 : Grpd} (f0 : GrpdFunctor W0 V0) (f1 : GrpdFunctor W1 V1)
    (D : GrpdFunctor W1 W0) (D' : GrpdFunctor V1 V0)
    (h : compGrpdFunctor D' f1 = compGrpdFunctor f0 D) (hf0 : FFP f0) {e e' : W1.Obj} {z : W0.Obj}
    (i : W0.Hom (D.obj e) z) (i' : W0.Hom (D.obj e') z) (α : W1.Hom e e')
    (hβ : V0.comp (V0.comp (f0.map i') (eqToHom (congrArg (fun K => K.obj e') h)))
      (D'.map (f1.map α)) = V0.comp (f0.map i) (eqToHom (congrArg (fun K => K.obj e) h))) :
    W0.comp i' (D.map α) = i := by
  apply (hf0 _ _).1
  have hn := hnat h α
  dsimp only [compGrpdFunctor] at hn
  apply rc V0 (eqToHom (congrArg (fun K => K.obj e) h))
  refine Eq.trans ?_ hβ
  erw [f0.map_comp, V0.assoc, V0.assoc, hn]; rfl

theorem compo_eso {W0 V0 W1 V1 : Grpd} (f0 : GrpdFunctor W0 V0) (f1 : GrpdFunctor W1 V1)
    (D : GrpdFunctor W1 W0) (D' : GrpdFunctor V1 V0)
    (h : compGrpdFunctor D' f1 = compGrpdFunctor f0 D) (hf0 : FFP f0) {e : W1.Obj} {e' : V1.Obj}
    {z : W0.Obj} (k : V1.Hom (f1.obj e) e') (j : V0.Hom (D'.obj e') (f0.obj z)) :
    ∃ i : W0.Hom (D.obj e) z, V0.comp j (D'.map k) =
      V0.comp (f0.map i) (eqToHom (congrArg (fun K => K.obj e) h)) := by
  obtain ⟨i, hi⟩ := (hf0 _ _).2
    (V0.comp (V0.comp j (D'.map k)) (V0.inv (eqToHom (congrArg (fun K => K.obj e) h))))
  refine ⟨i, ?_⟩
  erw [hi, V0.assoc, V0.inv_comp, V0.comp_id]

theorem fib_ffe {W V : SimplicialGrpd} (f0 : GrpdFunctor W.G0 V.G0) (f1 : GrpdFunctor W.G1 V.G1)
    (h0 : compGrpdFunctor V.d0 f1 = compGrpdFunctor f0 W.d0)
    (h1 : compGrpdFunctor V.d1 f1 = compGrpdFunctor f0 W.d1) (hf0 : FFE f0) (hf1 : FFE f1)
    (x y : W.G0.Obj) : FFE (fibF f0 f1 h0 h1 x y) := by
  refine ⟨fun u v => ⟨fun f g hfg => ?_, fun β => ?_⟩, fun o => ?_⟩
  · apply fibHom_ext
    have : f1.map f.fe = f1.map g.fe := congrArg HomotopyFiberHom.fe hfg
    exact (hf1.1 _ _).1 this
  · obtain ⟨α, hα⟩ := (hf1.1 u.e v.e).2 β.fe
    have hb1 := congrArg Prod.fst β.comm
    have hb0 := congrArg Prod.snd β.comm
    refine ⟨⟨α, Prod.ext ?_ ?_⟩, ?_⟩
    · apply compo f0 f1 W.d1 V.d1 h1 hf0.1 u.iso.1 v.iso.1 α
      rw [hα]; exact hb1
    · apply compo f0 f1 W.d0 V.d0 h0 hf0.1 u.iso.2 v.iso.2 α
      rw [hα]; exact hb0
    · apply fibHom_ext; exact hα
  · obtain ⟨e, ⟨k⟩⟩ := hf1.2 o.e
    obtain ⟨i1, hi1⟩ := compo_eso f0 f1 W.d1 V.d1 h1 hf0.1 k o.iso.1
    obtain ⟨i0, hi0⟩ := compo_eso f0 f1 W.d0 V.d0 h0 hf0.1 k o.iso.2
    exact ⟨⟨e, (i1, i0)⟩, ⟨⟨k, Prod.ext hi1 hi0⟩⟩⟩

theorem compSq {A B C A' B' C' : Grpd} {D : GrpdFunctor A A'} {D' : GrpdFunctor B B'}
    {D'' : GrpdFunctor C C'} {f1 : GrpdFunctor A B} {g1 : GrpdFunctor B C}
    {f0 : GrpdFunctor A' B'} {g0 : GrpdFunctor B' C'}
    (h : compGrpdFunctor D' f1 = compGrpdFunctor f0 D)
    (h' : compGrpdFunctor D'' g1 = compGrpdFunctor g0 D') :
    compGrpdFunctor D'' (compGrpdFunctor g1 f1) = compGrpdFunctor (compGrpdFunctor g0 f0) D := by
  show compGrpdFunctor (compGrpdFunctor D'' g1) f1 = _
  rw [h']
  show compGrpdFunctor g0 (compGrpdFunctor D' f1) = _
  rw [h]; rfl

theorem fib_comp_iff {W V U : SimplicialGrpd} (f0 : GrpdFunctor W.G0 V.G0) (f1 : GrpdFunctor W.G1 V.G1)
    (h0 : compGrpdFunctor V.d0 f1 = compGrpdFunctor f0 W.d0)
    (h1 : compGrpdFunctor V.d1 f1 = compGrpdFunctor f0 W.d1)
    (g0 : GrpdFunctor V.G0 U.G0) (g1 : GrpdFunctor V.G1 U.G1)
    (hg0 : compGrpdFunctor U.d0 g1 = compGrpdFunctor g0 V.d0)
    (hg1 : compGrpdFunctor U.d1 g1 = compGrpdFunctor g0 V.d1)
    (hc0 : compGrpdFunctor U.d0 (compGrpdFunctor g1 f1) = compGrpdFunctor (compGrpdFunctor g0 f0) W.d0)
    (hc1 : compGrpdFunctor U.d1 (compGrpdFunctor g1 f1) = compGrpdFunctor (compGrpdFunctor g0 f0) W.d1)
    (x y : W.G0.Obj) :
    FFE (compGrpdFunctor (fibF g0 g1 hg0 hg1 (f0.obj x) (f0.obj y)) (fibF f0 f1 h0 h1 x y)) ↔
      FFE (fibF (compGrpdFunctor g0 f0) (compGrpdFunctor g1 f1) hc0 hc1 x y) := by
  refine ffe_natiso_iff (compGrpdFunctor (fibF g0 g1 hg0 hg1 (f0.obj x) (f0.obj y))
    (fibF f0 f1 h0 h1 x y)) (fibF (compGrpdFunctor g0 f0) (compGrpdFunctor g1 f1) hc0 hc1 x y)
    (fun u => ⟨U.G1.id _, ?_⟩) ?_
  · apply Prod.ext
    · show U.G0.comp (U.G0.comp (g0.map (f0.map u.iso.1)) (eqToHom _)) (U.d1.map (U.G1.id _)) =
        U.G0.comp (g0.map (V.G0.comp (f0.map u.iso.1) (eqToHom _))) (eqToHom _)
      rw [U.d1.map_id, U.G0.comp_id, g0.map_comp, U.G0.assoc]
      erw [map_eqToHom, eqToHom_trans]
    · show U.G0.comp (U.G0.comp (g0.map (f0.map u.iso.2)) (eqToHom _)) (U.d0.map (U.G1.id _)) =
        U.G0.comp (g0.map (V.G0.comp (f0.map u.iso.2) (eqToHom _))) (eqToHom _)
      rw [U.d0.map_id, U.G0.comp_id, g0.map_comp, U.G0.assoc]
      erw [map_eqToHom, eqToHom_trans]
  · intro u v α
    apply fibHom_ext
    show U.G1.comp (U.G1.id _) (g1.map (f1.map α.fe)) = U.G1.comp (g1.map (f1.map α.fe)) (U.G1.id _)
    rw [U.G1.id_comp, U.G1.comp_id]

theorem fib_congr {W V : SimplicialGrpd} {f0 f0' : GrpdFunctor W.G0 V.G0} {f1 f1' : GrpdFunctor W.G1 V.G1}
    (e0 : f0 = f0') (e1 : f1 = f1')
    (h0 : compGrpdFunctor V.d0 f1 = compGrpdFunctor f0 W.d0)
    (h1 : compGrpdFunctor V.d1 f1 = compGrpdFunctor f0 W.d1)
    (h0' : compGrpdFunctor V.d0 f1' = compGrpdFunctor f0' W.d0)
    (h1' : compGrpdFunctor V.d1 f1' = compGrpdFunctor f0' W.d1) (x y : W.G0.Obj) :
    FFE (fibF f0 f1 h0 h1 x y) → FFE (fibF f0' f1' h0' h1' x y) := by
  subst e0; subst e1; exact id

theorem lw_ffe {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) (h : IsLevelwiseEquiv F)
    (x y : W.G0.Obj) : FFE (mapOnMapGrpd F x y) := by
  obtain ⟨⟨e0, he0⟩, ⟨e1, he1⟩, -⟩ := h
  have a0 := equiv_ffe e0
  have a1 := equiv_ffe e1
  rw [he0] at a0; rw [he1] at a1
  exact fib_ffe F.f0 F.f1 F.comm_d0 F.comm_d1 a0 a1 x y

theorem ff_ffe {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V) :
    IsFullyFaithful F ↔ ∀ x y, FFE (mapOnMapGrpd F x y) :=
  forall_congr' fun x => forall_congr' fun y => ffe_iff _

theorem partA1 : ∀ (L : CSSReflection) (W W_hat : SimplicialGrpd) (j : SimplicialGrpdMap W W_hat),
      IsSegal W → IsSegal W_hat → IsComplete W_hat → IsDKEquiv j →
      IsFullyFaithful (L.unit W) := by
  intro L W Wh j hW hWh hcWh hj
  have hC := (ff_ffe j).1 hj.1
  have hD := lw_ffe (L.unit Wh) (L.unit_equiv_of_complete Wh hWh hcWh)
  have hB := lw_ffe (L.map j) (L.map_equiv_of_dk j hW hWh hj)
  rw [ff_ffe]
  intro x y
  have hDC := ffe_comp _ _ (hD (j.f0.obj x) (j.f0.obj y)) (hC x y)
  rw [mapOn_eq, mapOn_eq, fib_comp_iff _ _ _ _ _ _ _ _
    (compSq j.comm_d0 (L.unit Wh).comm_d0) (compSq j.comm_d1 (L.unit Wh).comm_d1)] at hDC
  have hBA := fib_congr (L.unit_nat_f0 j).symm (L.unit_nat_f1 j).symm _ _
    (compSq (L.unit W).comm_d0 (L.map j).comm_d0) (compSq (L.unit W).comm_d1 (L.map j).comm_d1) x y hDC
  rw [← fib_comp_iff (L.unit W).f0 (L.unit W).f1 (L.unit W).comm_d0 (L.unit W).comm_d1
    (L.map j).f0 (L.map j).f1 (L.map j).comm_d0 (L.map j).comm_d1] at hBA
  exact ffe_left _ _ (hB _ _) hBA


theorem ffe_disc {G H : Grpd} (F : GrpdFunctor G H) (hG : ∀ a b, Subsingleton (G.Hom a b))
    (hH : ∀ a b, Subsingleton (H.Hom a b))
    (full : ∀ a b, H.Hom (F.obj a) (F.obj b) → Nonempty (G.Hom a b)) (eso : ESOP F) : FFE F := by
  refine ⟨fun a b => ⟨fun f g _ => (hG a b).elim f g, fun k => ?_⟩, eso⟩
  obtain ⟨f⟩ := full a b k
  exact ⟨f, (hH _ _).elim _ _⟩

theorem plift_sub (p : Prop) : Subsingleton (PLift p) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

theorem comp2_ext {C : SmallCat} (σ τ : CatComp2 C)
    (h1 : (⟨σ.x0, σ.x1, σ.f01⟩ : CatArr C) = ⟨τ.x0, τ.x1, τ.f01⟩)
    (h2 : (⟨σ.x1, σ.x2, σ.f12⟩ : CatArr C) = ⟨τ.x1, τ.x2, τ.f12⟩) : σ = τ := by
  obtain ⟨a0, a1, a2, f, g⟩ := σ
  obtain ⟨b0, b1, b2, f', g'⟩ := τ
  simp only [CatArr.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, h1⟩ := h1
  obtain ⟨-, rfl, h2⟩ := h2
  cases h1; cases h2; rfl

theorem segal_disc (C : SmallCat) : IsSegal (DiscreteNerve C) := by
  refine ffe_equiv _ (ffe_disc _ (fun a b => plift_sub _) (fun a b => ⟨fun f g => ?_⟩) ?_ ?_)
  · obtain ⟨⟨_⟩, ⟨_⟩, _⟩ := f; obtain ⟨⟨_⟩, ⟨_⟩, _⟩ := g; rfl
  · intro σ τ k
    exact ⟨⟨comp2_ext σ τ k.fa.down k.fb.down⟩⟩
  · intro o
    obtain ⟨⟨a0, a1, f⟩, ⟨b0, b1, g⟩, ⟨hi⟩⟩ := o
    dsimp only [DiscreteNerve] at hi f g
    subst hi
    exact ⟨⟨a0, a1, b1, f, g⟩, ⟨⟨⟨rfl⟩, ⟨rfl⟩, rfl⟩⟩⟩

def WIedge : CatArr WalkingIsoCat := ⟨false, true, PUnit.unit⟩

def WIwit : HoEquivWitness (DiscreteNerve WalkingIsoCat) WIedge where
  gL := ⟨true, false, PUnit.unit⟩
  σL := ⟨false, true, false, PUnit.unit, PUnit.unit⟩
  hL22 := ⟨rfl⟩
  hL20 := ⟨rfl⟩
  hL21 := ⟨rfl⟩
  gR := ⟨true, false, PUnit.unit⟩
  σR := ⟨true, false, true, PUnit.unit, PUnit.unit⟩
  hR22 := ⟨rfl⟩
  hR20 := ⟨rfl⟩
  hR21 := ⟨rfl⟩

theorem not_complete_WI : ¬ OMA.S_mo_440037.IsComplete (DiscreteNerve WalkingIsoCat) := by
  rintro ⟨e, he⟩
  have h := (equiv_ffe e).2 ⟨WIedge, WIwit⟩
  rw [he] at h
  obtain ⟨g, ⟨k⟩⟩ := h
  have k' : (⟨g, g, PUnit.unit⟩ : CatArr WalkingIsoCat) = WIedge := k.down
  have h1 := congrArg CatArr.src k'
  have h2 := congrArg CatArr.tgt k'
  simp only [WIedge] at h1 h2
  rw [h1] at h2
  exact Bool.false_ne_true h2

theorem not_equiv_WI : ¬ (∃ e : GrpdEquiv (DiscreteNerve WalkingIsoCat).G0 (RezkNerve WalkingIsoCat).G0,
          e.toFun = (nerveToRezk WalkingIsoCat).f0) := by
  rintro ⟨e, he⟩
  have h := (equiv_ffe e).1 false true
  rw [he] at h
  obtain ⟨a, -⟩ := h.2 (⟨PUnit.unit, PUnit.unit, rfl, rfl⟩ : CatIso WalkingIsoCat false true)
  exact Bool.false_ne_true a.down

def S01 : Spine2Edge := ⟨0, 1, by decide, by decide⟩
def S12 : Spine2Edge := ⟨1, 2, by decide, by decide⟩

theorem not_segal_spine : ¬ IsSegal Spine2 := by
  rintro ⟨e, he⟩
  have h := (equiv_ffe e).2 (⟨S01, S12, ⟨rfl⟩⟩ : HomotopyPullbackObj Spine2.d0 Spine2.d1)
  rw [he] at h
  obtain ⟨σ, ⟨k⟩⟩ := h
  have ha : (Spine2.d22.obj σ) = S01 := k.fa.down
  have hb : (Spine2.d20.obj σ) = S12 := k.fb.down
  have h0 := congrArg (fun t => t.src.val) ha
  have h2 := congrArg (fun t => t.tgt.val) hb
  have := σ.step02
  simp only [Spine2, S01, S12] at h0 h2
  omega

theorem not_equiv_spine : ¬ Nonempty (GrpdEquiv
         (MapGrpd Spine2 ⟨0, by omega⟩ ⟨2, by omega⟩)
         (MapGrpd (RezkNerve Ordinal2Cat) ⟨0, by omega⟩ ⟨2, by omega⟩)) := by
  rintro ⟨e⟩
  let o : (MapGrpd (RezkNerve Ordinal2Cat) ⟨0, by omega⟩ ⟨2, by omega⟩).Obj :=
    ⟨⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨by decide⟩⟩, ((CoreGrpd _).id _, (CoreGrpd _).id _)⟩
  obtain ⟨⟨s, t, hle, hst⟩, ⟨h1⟩, ⟨h2⟩⟩ := e.invFun.obj o
  have a := congrArg Fin.val h1
  have b := congrArg Fin.val h2
  simp only [Spine2, pairGrpdFunctor] at a b
  omega


section Cat
variable {C : SmallCat}

theorem iso_ext {x y : C.Obj} (i j : CatIso C x y) (h : i.hom = j.hom) : i = j := by
  have hinv : i.inv = j.inv := by
    calc i.inv = C.comp i.inv (C.comp j.hom j.inv) := by rw [j.hom_inv, C.comp_id]
      _ = C.comp (C.comp i.inv i.hom) j.inv := by rw [h, C.assoc]
      _ = j.inv := by rw [i.inv_hom, C.id_comp]
  cases i; cases j; cases h; cases hinv; rfl

theorem ih1 {x y z : C.Obj} (i : CatIso C x y) (g : C.Hom z x) :
    C.comp i.inv (C.comp i.hom g) = g := by rw [← C.assoc, i.inv_hom, C.id_comp]
theorem ih2 {x y z : C.Obj} (i : CatIso C x y) (g : C.Hom z y) :
    C.comp i.hom (C.comp i.inv g) = g := by rw [← C.assoc, i.hom_inv, C.id_comp]

theorem cah_ext {a b : CatArr C} (f g : CoreArrHom C a b) (h1 : f.srcIso = g.srcIso)
    (h2 : f.tgtIso = g.tgtIso) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

theorem c2h_ext {a b : CatComp2 C} (f g : CoreComp2Hom C a b) (h0 : f.i0 = g.i0)
    (h1 : f.i1 = g.i1) (h2 : f.i2 = g.i2) : f = g := by
  cases f; cases g; cases h0; cases h1; cases h2; rfl

theorem hpb_ext {A B D : Grpd} {F : GrpdFunctor A D} {G : GrpdFunctor B D}
    {x y : HomotopyPullbackObj F G} (f g : HomotopyPullbackHom x y) (h1 : f.fa = g.fa)
    (h2 : f.fb = g.fb) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

end Cat

theorem segal_rezk (C : SmallCat) : IsSegal (RezkNerve C) := by
  refine ffe_equiv _ ⟨fun σ τ => ⟨fun α β h => ?_, fun k => ?_⟩, fun o => ?_⟩
  · have ha := congrArg HomotopyPullbackHom.fa h
    have hb := congrArg HomotopyPullbackHom.fb h
    have a0 := congrArg CoreArrHom.srcIso ha
    have a1 := congrArg CoreArrHom.tgtIso ha
    have a2 := congrArg CoreArrHom.tgtIso hb
    exact c2h_ext _ _ a0 a1 a2
  · have hc : k.fb.srcIso = k.fa.tgtIso := by
      have := k.comm
      simp only [RezkNerve, segalMap, eqToHom] at this
      erw [(CoreGrpd C).comp_id, (CoreGrpd C).id_comp] at this
      exact this
    refine ⟨⟨k.fa.srcIso, k.fa.tgtIso, k.fb.tgtIso, k.fa.comm, ?_⟩, ?_⟩
    · have := k.fb.comm
      rw [hc] at this
      exact this
    · exact hpb_ext _ _ (cah_ext _ _ rfl rfl) (cah_ext _ _ hc.symm rfl)
  · obtain ⟨a, b, i⟩ := o
    change CatArr C at a b
    change CatIso C a.tgt b.src at i
    refine ⟨⟨a.src, b.src, b.tgt, C.comp i.hom a.hom, b.hom⟩,
      ⟨⟨⟨(CoreGrpd C).id _, (CoreGrpd C).inv i, ?_⟩, (CoreArrGrpd C).id b, ?_⟩⟩⟩
    · show C.comp i.inv (C.comp i.hom a.hom) = C.comp a.hom (C.id _)
      rw [ih1, C.comp_id]
    · show (CoreGrpd C).comp ((CoreGrpd C).id _) ((CoreGrpd C).id _) =
        (CoreGrpd C).comp i ((CoreGrpd C).inv i)
      exact ((CoreGrpd C).id_comp _).trans ((CoreGrpd C).comp_inv i).symm

theorem wit_iso {C : SmallCat} (f : CatArr C) (w : HoEquivWitness (RezkNerve C) f) :
    ∃ g : C.Hom f.tgt f.src, C.comp g f.hom = C.id _ ∧ C.comp f.hom g = C.id _ := by
  obtain ⟨gL, σL, ⟨i0, i1, ci⟩, -, ⟨k0, k2, ck⟩, gR, σR, -, ⟨m1, m2, cm⟩, ⟨n0, n2, cn⟩⟩ := w
  simp only [RezkNerve] at ci ck cm cn i0 i1 k0 k2 m1 m2 n0 n2
  have hf : f.hom = C.comp i1.hom (C.comp σL.f01 i0.inv) := by
    rw [← C.assoc, ci, C.assoc, i0.hom_inv, C.comp_id]
  have hf' : f.hom = C.comp m2.hom (C.comp σR.f12 m1.inv) := by
    rw [← C.assoc, cm, C.assoc, m1.hom_inv, C.comp_id]
  have ck' : C.comp k2.hom (C.comp σL.f12 σL.f01) = k0.hom := by rw [ck, C.id_comp]
  have cn' : C.comp σR.f12 σR.f01 = C.comp n2.inv n0.hom := by
    rw [C.id_comp] at cn
    rw [← cn, ih1]
  let L := C.comp i0.hom (C.comp k0.inv (C.comp k2.hom (C.comp σL.f12 i1.inv)))
  let R := C.comp m1.hom (C.comp σR.f01 (C.comp n0.inv (C.comp n2.hom m2.inv)))
  have hL : C.comp L f.hom = C.id _ := by
    show C.comp (C.comp i0.hom (C.comp k0.inv (C.comp k2.hom (C.comp σL.f12 i1.inv)))) f.hom = _
    rw [hf]
    simp only [C.assoc, ih1]
    rw [← C.assoc σL.f12 σL.f01, ← C.assoc k2.hom, ck', ih1, i0.hom_inv]
  have hR : C.comp f.hom R = C.id _ := by
    show C.comp f.hom (C.comp m1.hom (C.comp σR.f01 (C.comp n0.inv (C.comp n2.hom m2.inv)))) = _
    rw [hf']
    simp only [C.assoc, ih1]
    rw [← C.assoc σR.f12 σR.f01, cn', C.assoc, ih2, ih1, m2.hom_inv]
  refine ⟨L, hL, ?_⟩
  calc C.comp f.hom L = C.comp (C.comp f.hom L) (C.comp f.hom R) := by rw [hR, C.comp_id]
    _ = C.comp f.hom (C.comp (C.comp L f.hom) R) := by simp only [C.assoc]
    _ = C.id _ := by rw [hL, C.id_comp, hR]

theorem complete_rezk (C : SmallCat) : OMA.S_mo_440037.IsComplete (RezkNerve C) := by
  refine ffe_equiv _ ⟨fun x y => ⟨fun i j h => ?_, fun k => ?_⟩, fun o => ?_⟩
  · exact congrArg CoreArrHom.srcIso h
  · have hc : k.tgtIso = k.srcIso := by
      apply iso_ext
      have := k.comm
      simp only [RezkNerve, s0ToHoEquiv] at this
      exact (C.comp_id _).symm.trans (this.trans (C.id_comp _))
    exact ⟨k.srcIso, cah_ext _ _ rfl hc.symm⟩
  · obtain ⟨f, w⟩ := o
    obtain ⟨g, h1, h2⟩ := wit_iso f w
    exact ⟨f.src, ⟨⟨(CoreGrpd C).id _, ⟨f.hom, g, h1, h2⟩, rfl⟩⟩⟩


theorem alg1 {C : SmallCat} {a b c d x y : C.Obj} (vi2 : CatIso C d y) (t : CatIso C b d)
    (uf : C.Hom a b) (s : CatIso C a c) (vi1 : CatIso C c x) (vf : C.Hom c d)
    (cst : C.comp t.hom uf = C.comp vf s.hom) :
    C.comp (C.comp vi2.hom t.hom) (C.comp uf (C.comp s.inv vi1.inv)) =
      C.comp vi2.hom (C.comp vf vi1.inv) := by
  calc _ = C.comp vi2.hom (C.comp (C.comp t.hom uf) (C.comp s.inv vi1.inv)) := by
        simp only [C.assoc]
    _ = C.comp vi2.hom (C.comp (C.comp vf s.hom) (C.comp s.inv vi1.inv)) := by rw [cst]
    _ = _ := by simp only [C.assoc, ih2]

theorem alg2 {C : SmallCat} {a b c d x y : C.Obj} (ui2 : CatIso C b y) (uf : C.Hom a b)
    (ui1 : CatIso C a x) (vi2 : CatIso C d y) (vf : C.Hom c d) (vi1 : CatIso C c x)
    (hk : C.comp ui2.hom (C.comp uf ui1.inv) = C.comp vi2.hom (C.comp vf vi1.inv)) :
    C.comp (C.comp vi2.inv ui2.hom) uf = C.comp vf (C.comp vi1.inv ui1.hom) := by
  calc C.comp (C.comp vi2.inv ui2.hom) uf
      = C.comp vi2.inv (C.comp (C.comp ui2.hom (C.comp uf ui1.inv)) ui1.hom) := by
        simp only [C.assoc, ui1.inv_hom, C.comp_id]
    _ = C.comp vi2.inv (C.comp (C.comp vi2.hom (C.comp vf vi1.inv)) ui1.hom) := by rw [hk]
    _ = C.comp vf (C.comp vi1.inv ui1.hom) := by simp only [C.assoc, ih1]

section Phi
variable (C : SmallCat) (x y : C.Obj)

def phiObj (u : (MapGrpd (RezkNerve C) x y).Obj) : C.Hom x y :=
  C.comp u.iso.2.hom (C.comp u.e.hom u.iso.1.inv)

theorem phi_eq {u v : (MapGrpd (RezkNerve C) x y).Obj} (α : (MapGrpd (RezkNerve C) x y).Hom u v) :
    phiObj C x y u = phiObj C x y v := by
  obtain ⟨⟨s, t, cst⟩, hc⟩ := α
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  change (CoreGrpd C).comp v.iso.1 s = u.iso.1 at h1
  change (CoreGrpd C).comp v.iso.2 t = u.iso.2 at h2
  change C.comp t.hom u.e.hom = C.comp v.e.hom s.hom at cst
  unfold phiObj
  rw [← h1, ← h2]
  show C.comp (C.comp v.iso.2.hom t.hom) (C.comp u.e.hom (C.comp s.inv v.iso.1.inv)) = _
  exact alg1 _ _ _ _ _ _ cst

def Phi : GrpdFunctor (MapGrpd (RezkNerve C) x y) (DiscreteGrpd (C.Hom x y)) where
  obj := phiObj C x y
  map α := ⟨phi_eq C x y α⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem map_sub (u v : (MapGrpd (RezkNerve C) x y).Obj) :
    Subsingleton ((MapGrpd (RezkNerve C) x y).Hom u v) := by
  constructor
  intro α β
  apply fibHom_ext
  have a1 := congrArg Prod.fst α.comm
  have a2 := congrArg Prod.snd α.comm
  have b1 := congrArg Prod.fst β.comm
  have b2 := congrArg Prod.snd β.comm
  apply cah_ext
  · exact lc (CoreGrpd C) _ (a1.trans b1.symm)
  · exact lc (CoreGrpd C) _ (a2.trans b2.symm)

theorem Phi_ffe : FFE (Phi C x y) := by
  refine ffe_disc _ (map_sub C x y) (fun a b => plift_sub _) ?_ ?_
  · intro u v k
    have hk : phiObj C x y u = phiObj C x y v := k.down
    unfold phiObj at hk
    refine ⟨⟨⟨(CoreGrpd C).comp ((CoreGrpd C).inv v.iso.1) u.iso.1,
      (CoreGrpd C).comp ((CoreGrpd C).inv v.iso.2) u.iso.2, ?_⟩, ?_⟩⟩
    · show C.comp (C.comp v.iso.2.inv u.iso.2.hom) u.e.hom =
        C.comp v.e.hom (C.comp v.iso.1.inv u.iso.1.hom)
      exact alg2 _ _ _ _ _ _ hk
    · exact Prod.ext (c2 (CoreGrpd C) _ _) (c2 (CoreGrpd C) _ _)
  · intro h
    change C.Hom x y at h
    refine ⟨⟨⟨x, y, h⟩, ((CoreGrpd C).id x, (CoreGrpd C).id y)⟩, ⟨⟨?_⟩⟩⟩
    show C.comp (C.id y) (C.comp h (C.id x)) = h
    rw [C.id_comp, C.comp_id]

theorem rezk_map_equiv : Nonempty (GrpdEquiv (MapGrpd (RezkNerve C) x y) (DiscreteGrpd (C.Hom x y))) :=
  ⟨mkEquiv _ (Phi_ffe C x y).1 (Phi_ffe C x y).2⟩

theorem disc_map_sub (u v : (MapGrpd (DiscreteNerve C) x y).Obj) :
    Subsingleton ((MapGrpd (DiscreteNerve C) x y).Hom u v) := by
  constructor
  intro α β
  apply fibHom_ext
  exact (plift_sub _).elim _ _

theorem nerve_ff : ∀ x y, FFE (mapOnMapGrpd (nerveToRezk C) x y) := by
  intro (x : C.Obj) (y : C.Obj)
  apply ffe_left (Phi C x y) _ (Phi_ffe C x y)
  refine ffe_disc _ (disc_map_sub C x y) (fun a b => plift_sub _) ?_ ?_
  · intro u v k
    have hk : phiObj C x y ((mapOnMapGrpd (nerveToRezk C) x y).obj u) =
      phiObj C x y ((mapOnMapGrpd (nerveToRezk C) x y).obj v) := k.down
    obtain ⟨⟨s, t, f⟩, ⟨p⟩, ⟨q⟩⟩ := u
    obtain ⟨⟨s', t', f'⟩, ⟨p'⟩, ⟨q'⟩⟩ := v
    change s = x at p
    change t = y at q
    change s' = x at p'
    change t' = y at q'
    subst p q p'
    subst q'
    have e : f = f' := by
      have := hk
      simp only [phiObj, mapOnMapGrpd, nerveToRezk, eqToHom] at this
      change C.comp (C.comp (C.id _) (C.id _)) (C.comp f (C.comp (C.id _) (C.id _))) =
        C.comp (C.comp (C.id _) (C.id _)) (C.comp f' (C.comp (C.id _) (C.id _))) at this
      simpa only [C.id_comp, C.comp_id] using this
    subst e
    exact ⟨⟨⟨rfl⟩, rfl⟩⟩
  · intro h
    change C.Hom x y at h
    refine ⟨⟨⟨x, y, h⟩, (⟨rfl⟩, ⟨rfl⟩)⟩, ⟨⟨?_⟩⟩⟩
    show C.comp (C.comp (C.id y) (C.id y)) (C.comp h (C.comp (C.id x) (C.id x))) = h
    simp only [C.id_comp, C.comp_id]

theorem nerve_dk : IsDKEquiv (nerveToRezk C) := by
  refine ⟨(ff_ffe _).2 (nerve_ff C), fun v => ?_⟩
  exact ⟨v, (RezkNerve C).s0.obj v, ⟨((s0ToHoEquiv (RezkNerve C)).obj v).2⟩,
    ⟨(CoreGrpd C).id v⟩, ⟨(CoreGrpd C).id v⟩⟩

end Phi

end X440037

theorem OMA.solution : type_of% @OMA.S_mo_440037.main :=
  ⟨X440037.partA1,
   fun C => ⟨X440037.segal_disc C, X440037.segal_rezk C, X440037.complete_rezk C,
     X440037.nerve_dk C, fun x y => X440037.rezk_map_equiv C x y⟩,
   ⟨X440037.segal_disc _, X440037.not_complete_WI, X440037.complete_rezk _,
     X440037.not_equiv_WI, X440037.nerve_dk _⟩,
   ⟨X440037.not_segal_spine, X440037.not_equiv_spine⟩⟩
