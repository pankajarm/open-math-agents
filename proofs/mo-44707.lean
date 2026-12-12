import OMAStatements.S_mo_44707
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_44707

theorem p5 : IsEmpty (ConnectionPair noConnDoubleCat) := by
  refine ⟨fun Γ => ?_⟩
  have := (Γ.plus (a := false) (b := true) ⟨Or.inr rfl⟩).down
  rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Bool.noConfusion h

def qGamma : ConnectionPair quintetBool where
  plus := fun {a b} f => (⟨by cases f <;> rfl⟩, false)
  minus := fun {a b} f => (⟨by cases f <;> rfl⟩, false)
  plus_id := fun _ => rfl
  minus_id := fun _ => rfl
  plus_comp := fun {a b c} f g => by
    cases a; cases b; cases c; cases f <;> cases g <;> rfl
  minus_comp := fun {a b c} f g => by
    cases a; cases b; cases c; cases f <;> cases g <;> rfl
  cancelH := fun {a b} f => by cases a; cases b; cases f <;> rfl
  cancelV := fun {a b} f => by cases a; cases b; cases f <;> rfl

theorem q_gen_false : ∀ {a b c d : boolXorCat.Obj} {t : boolXorCat.Hom a b}
    {bt : boolXorCat.Hom c d} {l : boolXorCat.Hom a c} {r : boolXorCat.Hom b d}
    (α : quintetBool.Sq t bt l r), GeneratedByConn quintetBool qGamma α →
    (show PLift (boolXorCat.comp t r = boolXorCat.comp l bt) × Bool from α).2 = false := by
  intro a b c d t bt l r α h
  induction h with
  | idV f => rfl
  | idH u => rfl
  | plus f => rfl
  | minus f => rfl
  | compH _ _ ih1 ih2 =>
    show Bool.xor _ _ = false
    rw [ih1, ih2]; rfl
  | compV _ _ ih1 ih2 =>
    show Bool.xor _ _ = false
    rw [ih1, ih2]; rfl

theorem p4 : ∃ (Γ : ConnectionPair quintetBool)
       (α : quintetBool.Sq (a := ()) (b := ()) (c := ()) (d := ()) true true false false),
      ¬ GeneratedByConn quintetBool Γ α :=
  ⟨qGamma, (⟨rfl⟩, true), fun h => Bool.noConfusion (q_gen_false _ h)⟩

end OMA.S_mo_44707
namespace OMA.S_mo_44707

theorem cf_ext {A B : SmallCat} (F G : CatFunctor A B) (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b} (u : A.Hom a b), castHom (hobj a) (hobj b) (F.map u) = G.map u) :
    F = G := by
  cases F with
  | mk fo fm fid fcomp =>
  cases G with
  | mk go gm gid gcomp =>
  have h1 : fo = go := funext hobj
  subst h1
  have h2 : @fm = @gm := by
    funext a b u; exact hmap u
  subst h2; rfl

theorem sqc_eq {C : SmallCat} {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
    {l : C.Hom a c} {r : C.Hom b d} (x y : (commSqDoubleCat C).Sq t bt l r) : x = y := by
  cases x; cases y; rfl

def evalPath (C : SmallCat) : {a b : C.Obj} → DblPath (commSqDoubleCat C) a b → C.Hom a b
  | _, _, .nil a => C.id a
  | _, _, .consH f p => C.comp f (evalPath C p)
  | _, _, .consV u p => C.comp u (evalPath C p)

theorem evalPath_append (C : SmallCat) {a b c : (commSqDoubleCat C).Obj} (p : DblPath (commSqDoubleCat C) a b)
    (q : DblPath (commSqDoubleCat C) b c) :
    evalPath C (p.append q) = C.comp (evalPath C p) (evalPath C q) := by
  induction p with
  | nil _ => exact (C.id_comp _).symm
  | consH f p ih =>
    show C.comp f (evalPath C (p.append q)) = _
    rw [ih]; exact (C.comp_assoc _ _ _).symm
  | consV u p ih =>
    show C.comp u (evalPath C (p.append q)) = _
    rw [ih]; exact (C.comp_assoc _ _ _).symm

theorem evalPath_resp (C : SmallCat) {a b : (commSqDoubleCat C).Obj} (p q : DblPath (commSqDoubleCat C) a b)
    (h : DblPathEq (commSqDoubleCat C) p q) : evalPath C p = evalPath C q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append_congr _ _ ih₁ ih₂ => rw [evalPath_append, evalPath_append, ih₁, ih₂]
  | hid_nil a => exact C.id_comp _
  | vid_nil a => exact C.id_comp _
  | hcomp_step f g =>
    exact (C.comp_assoc f g (C.id _)).symm
  | vcomp_step u v =>
    exact (C.comp_assoc u v (C.id _)).symm
  | sq_comm α =>
    exact ((congrArg (C.comp _) (C.comp_id _)).trans α.down).trans
      (congrArg (C.comp _) (C.comp_id _)).symm

def qCounit (C : SmallCat) : CatFunctor (piCat (commSqDoubleCat C)) C where
  obj := fun a => a
  map := fun {a b} f => Quot.lift (evalPath C) (fun p q h => evalPath_resp C p q h) f
  map_id := fun _ => rfl
  map_comp := fun f g => Quot.inductionOn f fun p => Quot.inductionOn g fun q =>
    evalPath_append C p q

theorem df_ext_comm {E : DoubleCat} {C : SmallCat} (F₁ F₂ : DoubleFunctor E (commSqDoubleCat C))
    (hobj : F₁.obj = F₂.obj)
    (hH : ∀ {a b} (f : E.HHom a b), HEq (F₁.mapH f) (F₂.mapH f))
    (hV : ∀ {a b} (u : E.VHom a b), HEq (F₁.mapV u) (F₂.mapV u)) : F₁ = F₂ := by
  cases F₁ with
  | mk o1 h1 h1i h1c v1 v1i v1c s1 s1a s1b s1c s1d =>
  cases F₂ with
  | mk o2 h2 h2i h2c v2 v2i v2c s2 s2a s2b s2c s2d =>
  simp only at hobj
  subst hobj
  have eH : @h1 = @h2 := by
    funext a b f; exact eq_of_heq (hH f)
  have eV : @v1 = @v2 := by
    funext a b u; exact eq_of_heq (hV u)
  subst eH; subst eV
  have eS : @s1 = @s2 := by
    funext a b c d t bt l r α; exact sqc_eq _ _
  subst eS; rfl

def liftDF {E : DoubleCat} {C : SmallCat} (G : CatFunctor (piCat E) C) :
    DoubleFunctor E (commSqDoubleCat C) where
  obj := G.obj
  mapH := fun {a b} f => G.map (Quot.mk _ (.consH f (.nil b)))
  mapH_id := fun a => (congrArg G.map (Quot.sound (DblPathEq.hid_nil a))).trans (G.map_id a)
  mapH_comp := fun {a b c} f g =>
    (congrArg G.map (Quot.sound (DblPathEq.symm (DblPathEq.hcomp_step f g)))).trans
      (G.map_comp (Quot.mk _ (.consH f (.nil b))) (Quot.mk _ (.consH g (.nil c))))
  mapV := fun {a b} u => G.map (Quot.mk _ (.consV u (.nil b)))
  mapV_id := fun a => (congrArg G.map (Quot.sound (DblPathEq.vid_nil a))).trans (G.map_id a)
  mapV_comp := fun {a b c} u v =>
    (congrArg G.map (Quot.sound (DblPathEq.symm (DblPathEq.vcomp_step u v)))).trans
      (G.map_comp (Quot.mk _ (.consV u (.nil b))) (Quot.mk _ (.consV v (.nil c))))
  mapSq := fun {a b c d t bt l r} α =>
    ⟨(G.map_comp (Quot.mk _ (.consH t (.nil b))) (Quot.mk _ (.consV r (.nil d)))).symm.trans
      ((congrArg G.map (Quot.sound (DblPathEq.sq_comm α))).trans
        (G.map_comp (Quot.mk _ (.consV l (.nil c))) (Quot.mk _ (.consH bt (.nil d)))))⟩
  mapSq_idV := fun _ => sqc_eq _ _
  mapSq_idH := fun _ => sqc_eq _ _
  mapSq_compH := fun _ _ => sqc_eq _ _
  mapSq_compV := fun _ _ => sqc_eq _ _

theorem liftDF_spec {E : DoubleCat} {C : SmallCat} (G : CatFunctor (piCat E) C) :
    CatFunctor.comp (piMap (liftDF G)) (qCounit C) = G := by
  refine cf_ext _ _ (fun _ => rfl) (fun {a b} u => ?_)
  show (qCounit C).map ((piMap (liftDF G)).map u) = G.map u
  induction u using Quot.ind with
  | mk p =>
  show evalPath C (piMapPath (liftDF G) p) = G.map (Quot.mk _ p)
  induction p with
  | nil a => exact (G.map_id a).symm
  | consH f p ih =>
    exact (congrArg (C.comp _) ih).trans
      (G.map_comp (Quot.mk _ (.consH f (.nil _))) (Quot.mk _ p)).symm
  | consV u p ih =>
    exact (congrArg (C.comp _) ih).trans
      (G.map_comp (Quot.mk _ (.consV u (.nil _))) (Quot.mk _ p)).symm

theorem castHom_eq_heq {C : SmallCat} {a₁ a₂ b₁ b₂ : C.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : C.Hom a₁ b₁) : HEq (castHom ha hb f) f := by
  subst ha hb; rfl

theorem liftDF_uniq {E : DoubleCat} {C : SmallCat} (G : CatFunctor (piCat E) C)
    (F : DoubleFunctor E (commSqDoubleCat C))
    (hF : CatFunctor.comp (piMap F) (qCounit C) = G) : F = liftDF G := by
  subst hF
  refine df_ext_comm _ _ rfl (fun {a b} f => ?_) (fun {a b} u => ?_)
  · exact heq_of_eq (C.comp_id (F.mapH f)).symm
  · exact heq_of_eq (C.comp_id (F.mapV u)).symm

def qAdj (C : SmallCat) : IsPiRightAdjointValue C (commSqDoubleCat C) where
  counit := qCounit C
  univ := fun E G => ⟨liftDF G, liftDF_spec G, fun F hF => liftDF_uniq G F hF⟩

theorem piMap_comp {A B D : DoubleCat} (F : DoubleFunctor A B) (G : DoubleFunctor B D) :
    piMap (DoubleFunctor.comp F G) = CatFunctor.comp (piMap F) (piMap G) := by
  refine cf_ext _ _ (fun _ => rfl) (fun {a b} u => ?_)
  show (piMap (DoubleFunctor.comp F G)).map u = (piMap G).map ((piMap F).map u)
  induction u using Quot.ind with
  | mk p =>
  show Quot.mk _ (piMapPath (DoubleFunctor.comp F G) p) = Quot.mk _ (piMapPath G (piMapPath F p))
  congr 1
  induction p with
  | nil a => rfl
  | consH f p ih => exact congrArg (DblPath.consH _) ih
  | consV u p ih => exact congrArg (DblPath.consV _) ih

theorem piMap_id_comp {A : DoubleCat} {C : SmallCat} (K : CatFunctor (piCat A) C) :
    CatFunctor.comp (piMap (DoubleFunctor.id A)) K = K := by
  refine cf_ext _ _ (fun _ => rfl) (fun {a b} u => ?_)
  show K.map ((piMap (DoubleFunctor.id A)).map u) = K.map u
  congr 1
  induction u using Quot.ind with
  | mk p =>
  show Quot.mk _ (piMapPath (DoubleFunctor.id A) p) = Quot.mk _ p
  congr 1
  induction p with
  | nil a => rfl
  | consH f p ih => exact congrArg (DblPath.consH _) ih
  | consV u p ih => exact congrArg (DblPath.consV _) ih

theorem p3b (C : SmallCat) (X : DoubleCat) (U : IsPiRightAdjointValue C X) :
    Nonempty (DoubleIso X (commSqDoubleCat C)) := by
  obtain ⟨F, hF, -⟩ := U.univ (commSqDoubleCat C) (qCounit C)
  obtain ⟨F', hF', -⟩ := (qAdj C).univ X U.counit
  refine ⟨⟨F', F, ?_, ?_⟩⟩
  · obtain ⟨_, _, hu⟩ := U.univ X U.counit
    have e1 : CatFunctor.comp (piMap (DoubleFunctor.comp F' F)) U.counit = U.counit := by
      rw [piMap_comp]
      show CatFunctor.comp (piMap F') (CatFunctor.comp (piMap F) U.counit) = U.counit
      rw [hF]; exact hF'
    have e2 := piMap_id_comp U.counit
    exact (hu _ e1).trans (hu _ e2).symm
  · obtain ⟨_, _, hu⟩ := (qAdj C).univ (commSqDoubleCat C) (qCounit C)
    have e1 : CatFunctor.comp (piMap (DoubleFunctor.comp F F')) (qCounit C) = qCounit C := by
      rw [piMap_comp]
      show CatFunctor.comp (piMap F) (CatFunctor.comp (piMap F') (qCounit C)) = qCounit C
      rw [show CatFunctor.comp (piMap F') (qCounit C) = U.counit from hF']; exact hF
    have e2 := piMap_id_comp (qCounit C)
    exact (hu _ e1).trans (hu _ e2).symm

end OMA.S_mo_44707

namespace OMA.S_mo_44707

section BM
variable {C : SmallCat} {D : EdgeSymDoubleCat C}

theorem csc_heq {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (α : D.Sq t₁ b₁ l₁ r₁) : HEq (castSqCore ht hb hl hr α) α := by
  subst ht hb hl hr; rfl

theorem hH {a b e c d f : C.Obj}
    {t₁ t₁' : C.Hom a b} {t₂ t₂' : C.Hom b e} {b₁ b₁' : C.Hom c d} {b₂ b₂' : C.Hom d f}
    {l l' : C.Hom a c} {m m' : C.Hom b d} {r r' : C.Hom e f}
    {α : D.Sq t₁ b₁ l m} {α' : D.Sq t₁' b₁' l' m'} {β : D.Sq t₂ b₂ m r} {β' : D.Sq t₂' b₂' m' r'}
    (hα : HEq α α') (hβ : HEq β β')
    (e1 : t₁ = t₁' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e2 : t₂ = t₂' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e3 : b₁ = b₁' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e4 : b₂ = b₂' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e5 : l = l' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e6 : m = m' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e7 : r = r' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp]) :
    HEq (D.compH α β) (D.compH α' β') := by
  subst e1 e2 e3 e4 e5 e6 e7
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  rfl

theorem hV {a b c d e f : C.Obj}
    {t t' : C.Hom a b} {m m' : C.Hom c d} {bt bt' : C.Hom e f}
    {l₁ l₁' : C.Hom a c} {l₂ l₂' : C.Hom c e} {r₁ r₁' : C.Hom b d} {r₂ r₂' : C.Hom d f}
    {α : D.Sq t m l₁ r₁} {α' : D.Sq t' m' l₁' r₁'} {β : D.Sq m bt l₂ r₂} {β' : D.Sq m' bt' l₂' r₂'}
    (hα : HEq α α') (hβ : HEq β β')
    (e1 : t = t' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e2 : m = m' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e3 : bt = bt' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e4 : l₁ = l₁' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e5 : l₂ = l₂' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e6 : r₁ = r₁' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp])
    (e7 : r₂ = r₂' := by first | rfl | simp only [SmallCat.comp_assoc, SmallCat.comp_id, SmallCat.id_comp]) :
    HEq (D.compV α β) (D.compV α' β') := by
  subst e1 e2 e3 e4 e5 e6 e7
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  rfl

theorem idV_heq {a b : C.Obj} {x y : C.Hom a b} (h : x = y) : HEq (D.idV x) (D.idV y) := by
  subst h; rfl

theorem idH_heq {a b : C.Obj} {x y : C.Hom a b} (h : x = y) : HEq (D.idH x) (D.idH y) := by
  subst h; rfl

theorem e_idH_compH {a b c d} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compH (D.idH l) α) α :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (D.idH_compH α))

theorem e_compH_idH {a b c d} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compH α (D.idH r)) α :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (D.compH_idH α))

theorem e_idV_compV {a b c d} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compV (D.idV t) α) α :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (D.idV_compV α))

theorem e_compV_idV {a b c d} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compV α (D.idV bt)) α :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (D.compV_idV α))

theorem e_idVid_compH {a b d} {t : C.Hom a b} {bt : C.Hom a d} {r : C.Hom b d}
    (α : D.Sq t bt (C.id a) r) : HEq (D.compH (D.idV (C.id a)) α) α := by
  rw [← D.idH_idV]; exact e_idH_compH α

theorem e_compH_idVid {a b c} {t : C.Hom a b} {bt : C.Hom c b} {l : C.Hom a c}
    (α : D.Sq t bt l (C.id b)) : HEq (D.compH α (D.idV (C.id b))) α := by
  rw [← D.idH_idV]; exact e_compH_idH α

theorem e_compH_assoc {a b e g c d f h}
    {t₁ : C.Hom a b} {t₂ : C.Hom b e} {t₃ : C.Hom e g}
    {b₁ : C.Hom c d} {b₂ : C.Hom d f} {b₃ : C.Hom f h}
    {l : C.Hom a c} {m₁ : C.Hom b d} {m₂ : C.Hom e f} {r : C.Hom g h}
    (α : D.Sq t₁ b₁ l m₁) (β : D.Sq t₂ b₂ m₁ m₂) (γ : D.Sq t₃ b₃ m₂ r) :
    HEq (D.compH (D.compH α β) γ) (D.compH α (D.compH β γ)) :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (D.compH_assoc α β γ))

theorem e_compV_assoc {a b c d e f g h}
    {t : C.Hom a b} {m₁ : C.Hom c d} {m₂ : C.Hom e f} {bt : C.Hom g h}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {l₃ : C.Hom e g}
    {r₁ : C.Hom b d} {r₂ : C.Hom d f} {r₃ : C.Hom f h}
    (α : D.Sq t m₁ l₁ r₁) (β : D.Sq m₁ m₂ l₂ r₂) (γ : D.Sq m₂ bt l₃ r₃) :
    HEq (D.compV (D.compV α β) γ) (D.compV α (D.compV β γ)) :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (D.compV_assoc α β γ))

def theta (Γ : ConnectionPair D) {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
    {l : C.Hom a c} {r : C.Hom b d} (h : C.comp t r = C.comp l bt) : D.Sq t bt l r :=
  castSqCore (C.comp_id t) (C.id_comp bt) (C.id_comp l) (C.comp_id r)
    (D.compV (castSqCore rfl h rfl rfl (D.compH (D.idV t) (Γ.plus r)))
      (D.compH (Γ.minus l) (D.idV bt)))

theorem theta_heq (Γ : ConnectionPair D) {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
    {l : C.Hom a c} {r : C.Hom b d} (h : C.comp t r = C.comp l bt) :
    HEq (theta Γ h) (D.compV (castSqCore rfl h rfl rfl (D.compH (D.idV t) (Γ.plus r)))
      (D.compH (Γ.minus l) (D.idV bt))) := csc_heq _ _ _ _ _

theorem thetaL (Γ : ConnectionPair D) {a b d : C.Obj} {t : C.Hom a b} {bt : C.Hom a d}
    {r : C.Hom b d} (h : C.comp t r = C.comp (C.id a) bt) :
    HEq (theta Γ h) (D.compH (D.idV t) (Γ.plus r)) := by
  refine (theta_heq Γ h).trans ?_
  rw [Γ.minus_id, D.idV_compH]
  exact (e_compV_idV _).trans (csc_heq _ _ _ _ _)

theorem e_cancelH (Γ : ConnectionPair D) {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (Γ.plus f) (Γ.minus f)) (D.idV f) :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (Γ.cancelH f))

theorem e_cancelV (Γ : ConnectionPair D) {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compV (Γ.plus f) (Γ.minus f)) (D.idH f) :=
  (csc_heq _ _ _ _ _).symm.trans (heq_of_eq (Γ.cancelV f))

theorem thetaR (Γ : ConnectionPair D) {a b c : C.Obj} {t : C.Hom a b} {bt : C.Hom c b}
    {l : C.Hom a c} (h : C.comp t (C.id b) = C.comp l bt) :
    HEq (theta Γ h) (D.compH (Γ.minus l) (D.idV bt)) := by
  refine (theta_heq Γ h).trans ?_
  rw [Γ.plus_id, D.idV_compH]
  exact (hV ((csc_heq _ _ _ _ _).trans (idV_heq h)) HEq.rfl (e1 := h)).trans (e_idV_compV _)

theorem thetaPlus (Γ : ConnectionPair D) {a b : C.Obj} (f : C.Hom a b) :
    theta Γ (rfl : C.comp (C.id a) f = C.comp (C.id a) f) = Γ.plus f :=
  eq_of_heq ((thetaL Γ _).trans (e_idVid_compH _))

theorem thetaMinus (Γ : ConnectionPair D) {a b : C.Obj} (f : C.Hom a b) :
    theta Γ (rfl : C.comp f (C.id b) = C.comp f (C.id b)) = Γ.minus f :=
  eq_of_heq ((thetaR Γ _).trans (e_compH_idVid _))

theorem thetaIdV (Γ : ConnectionPair D) {a b : C.Obj} (f : C.Hom a b)
    (h : C.comp f (C.id b) = C.comp (C.id a) f) : theta Γ h = D.idV f := by
  refine eq_of_heq ((thetaL Γ h).trans ?_)
  rw [Γ.plus_id, D.idV_compH]; exact idV_heq (C.comp_id f)

theorem thetaIdH (Γ : ConnectionPair D) {a c : C.Obj} (u : C.Hom a c)
    (h : C.comp (C.id a) u = C.comp u (C.id c)) : theta Γ h = D.idH u := by
  refine eq_of_heq ((theta_heq Γ h).trans ?_)
  refine (hV ((csc_heq _ _ _ _ _).trans (e_idVid_compH _)) (e_compH_idVid _)).trans ?_
  exact e_cancelV Γ u

theorem thetaLem (Γ : ConnectionPair D) {b e d f : C.Obj} {m : C.Hom b d} {t₂ : C.Hom b e}
    {b₂ : C.Hom d f} {r : C.Hom e f} (h₂ : C.comp t₂ r = C.comp m b₂) :
    HEq (D.compH (Γ.plus m) (theta Γ h₂)) (D.compH (D.idV t₂) (Γ.plus r)) := by
  refine (hH (e_idV_compV _).symm (theta_heq Γ h₂)).trans ?_
  rw [← D.interchange]
  have hY : HEq (D.compH (Γ.plus m) (D.compH (Γ.minus m) (D.idV b₂))) (D.idV (C.comp m b₂)) :=
    (e_compH_assoc _ _ _).symm.trans ((hH (e_cancelH Γ m) HEq.rfl).trans
      (heq_of_eq (D.idV_compH m b₂)))
  exact (hV (e_idVid_compH _) hY).trans ((e_compV_idV _).trans (csc_heq _ _ _ _ _))

theorem theta_compH (Γ : ConnectionPair D) {a b e c d f : C.Obj}
    {t₁ : C.Hom a b} {t₂ : C.Hom b e} {b₁ : C.Hom c d} {b₂ : C.Hom d f}
    {l : C.Hom a c} {m : C.Hom b d} {r : C.Hom e f}
    (h₁ : C.comp t₁ m = C.comp l b₁) (h₂ : C.comp t₂ r = C.comp m b₂)
    (h : C.comp (C.comp t₁ t₂) r = C.comp l (C.comp b₁ b₂)) :
    D.compH (theta Γ h₁) (theta Γ h₂) = theta Γ h := by
  refine eq_of_heq ((hH (theta_heq Γ h₁) (e_compV_idV (theta Γ h₂)).symm).trans ?_)
  rw [← D.interchange]
  refine HEq.trans ?_ (theta_heq Γ h).symm
  have hA : HEq (D.compH (castSqCore rfl h₁ rfl rfl (D.compH (D.idV t₁) (Γ.plus m))) (theta Γ h₂))
      (castSqCore rfl h rfl rfl (D.compH (D.idV (C.comp t₁ t₂)) (Γ.plus r))) := by
    refine (hH (csc_heq _ _ _ _ _) HEq.rfl (e3 := h₁.symm)).trans ?_
    refine (e_compH_assoc _ _ _).trans ?_
    refine (hH HEq.rfl (thetaLem Γ h₂) (e4 := h₂.symm)).trans ?_
    refine (e_compH_assoc _ _ _).symm.trans ?_
    rw [D.idV_compH]
    exact (csc_heq _ _ _ _ _).symm
  have hB : HEq (D.compH (D.compH (Γ.minus l) (D.idV b₁)) (D.idV b₂))
      (D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂))) := by
    refine (e_compH_assoc _ _ _).trans ?_
    rw [D.idV_compH]
  exact hV hA hB

theorem theta_congr (Γ : ConnectionPair D) {a b c d : C.Obj}
    {t t' : C.Hom a b} {bt bt' : C.Hom c d} {l l' : C.Hom a c} {r r' : C.Hom b d}
    (h : C.comp t r = C.comp l bt) (h' : C.comp t' r' = C.comp l' bt')
    (e1 : t = t') (e2 : bt = bt') (e3 : l = l') (e4 : r = r') :
    HEq (theta Γ h) (theta Γ h') := by
  subst e1 e2 e3 e4; rfl

theorem theta_compV (Γ : ConnectionPair D) {a b c d e f : C.Obj}
    {t : C.Hom a b} {m : C.Hom c d} {bt : C.Hom e f}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {r₁ : C.Hom b d} {r₂ : C.Hom d f}
    (h₁ : C.comp t r₁ = C.comp l₁ m) (h₂ : C.comp m r₂ = C.comp l₂ bt)
    (h : C.comp t (C.comp r₁ r₂) = C.comp (C.comp l₁ l₂) bt) :
    D.compV (theta Γ h₁) (theta Γ h₂) = theta Γ h := by
  have hM0 : C.comp (C.comp l₁ m) r₂ = C.comp l₁ (C.comp (C.id c) (C.comp l₂ bt)) := by
    rw [C.id_comp, C.comp_assoc, h₂]
  have hM : C.comp (C.comp l₁ m) r₂ = C.comp l₁ (C.comp l₂ bt) := by
    rw [C.comp_assoc, h₂]
  have hX : C.comp m r₂ = C.comp (C.id c) (C.comp l₂ bt) := by rw [C.id_comp, h₂]
  -- step 0
  have s0 := hV (D := D) ((theta_heq Γ h₁).trans (hV HEq.rfl
      (csc_heq rfl (C.id_comp m) rfl rfl (D.compH (Γ.minus l₁) (D.idV m))).symm))
    ((theta_heq Γ h₂).trans (hV
      (csc_heq (C.comp_id m) rfl rfl rfl
        (castSqCore rfl h₂ rfl rfl (D.compH (D.idV m) (Γ.plus r₂)))).symm HEq.rfl))
  refine eq_of_heq (s0.trans ?_)
  refine (e_compV_assoc _ _ _).trans ?_
  refine (hV HEq.rfl (e_compV_assoc _ _ _).symm).trans ?_
  -- middle
  have hMid : HEq (D.compV
      (castSqCore rfl (C.id_comp m) rfl rfl (D.compH (Γ.minus l₁) (D.idV m)))
      (castSqCore (C.comp_id m) rfl rfl rfl
        (castSqCore rfl h₂ rfl rfl (D.compH (D.idV m) (Γ.plus r₂)))))
      (theta Γ hM0) := by
    refine (hV (csc_heq _ _ _ _ _) (e_idVid_compH _).symm).trans ?_
    rw [D.interchange]
    refine (hH (e_compV_idV _) (e_idV_compV _)).trans ?_
    refine HEq.trans ?_ (heq_of_eq (theta_compH Γ rfl hX hM0))
    refine hH (heq_of_eq (thetaMinus Γ l₁)).symm ?_
    exact (csc_heq _ _ _ _ _).trans ((csc_heq _ _ _ _ _).trans (thetaL Γ hX).symm)
  have hMid' := (hMid.trans (theta_congr Γ hM0 hM rfl (C.id_comp _) rfl rfl)).trans
    ((theta_heq Γ hM).trans (hV (csc_heq (C.comp_id _) rfl rfl rfl _).symm (csc_heq rfl (C.id_comp _) rfl rfl
      (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt)))).symm))
  have s3 : HEq (D.compV (D.compV
      (castSqCore rfl (C.id_comp m) rfl rfl (D.compH (Γ.minus l₁) (D.idV m)))
      (castSqCore (C.comp_id m) rfl rfl rfl
        (castSqCore rfl h₂ rfl rfl (D.compH (D.idV m) (Γ.plus r₂)))))
      (D.compH (Γ.minus l₂) (D.idV bt)))
      (D.compV (D.compV (castSqCore (C.comp_id _) rfl rfl rfl (castSqCore rfl hM rfl rfl (D.compH (D.idV (C.comp l₁ m)) (Γ.plus r₂))))
        (castSqCore rfl (C.id_comp _) rfl rfl (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt)))))
        (D.compH (Γ.minus l₂) (D.idV bt))) := hV hMid' HEq.rfl
  refine (hV HEq.rfl s3).trans ?_
  refine (hV HEq.rfl (e_compV_assoc _ _ _)).trans ?_
  refine (e_compV_assoc _ _ _).symm.trans ?_
  -- step 4
  have hZ : HEq (castSqCore (C.comp_id _) rfl rfl rfl (castSqCore rfl hM rfl rfl (D.compH (D.idV (C.comp l₁ m)) (Γ.plus r₂))))
      (D.compH (D.idV t) (castSqCore (C.comp_id r₁) rfl rfl rfl
        (D.compH (D.idV r₁) (Γ.plus r₂)))) := by
    refine (csc_heq _ _ _ _ _).trans ((csc_heq _ _ _ _ _).trans ?_)
    refine (hH (idV_heq h₁.symm) HEq.rfl (e1 := h₁.symm) (e3 := h₁.symm)).trans ?_
    rw [← D.idV_compH]
    refine (e_compH_assoc _ _ _).trans ?_
    exact hH HEq.rfl (csc_heq _ _ _ _ _).symm
  have hA : HEq (D.compV (castSqCore rfl h₁ rfl rfl (D.compH (D.idV t) (Γ.plus r₁)))
      (castSqCore (C.comp_id _) rfl rfl rfl (castSqCore rfl hM rfl rfl (D.compH (D.idV (C.comp l₁ m)) (Γ.plus r₂)))))
      (D.compH (D.idV t) (Γ.plus (C.comp r₁ r₂))) := by
    refine (hV (csc_heq _ _ _ _ _) hZ (e2 := h₁.symm)
      (e3 := by simp only [SmallCat.comp_assoc] at h ⊢; exact h.symm)).trans ?_
    rw [D.interchange]
    exact hH (e_idV_compV _) ((csc_heq _ _ _ _ _).symm.trans (heq_of_eq (Γ.plus_comp r₁ r₂)))
  have hB : HEq (D.compV
      (castSqCore rfl (C.id_comp _) rfl rfl (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt))))
      (D.compH (Γ.minus l₂) (D.idV bt)))
      (D.compH (Γ.minus (C.comp l₁ l₂)) (D.idV bt)) := by
    have hB1 : HEq
        (castSqCore rfl (C.id_comp _) rfl rfl (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt))))
        (D.compH (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂)))
          (D.idV bt)) := by
      refine (csc_heq _ _ _ _ _).trans ?_
      rw [← D.idV_compH]
      refine (e_compH_assoc _ _ _).symm.trans ?_
      exact hH (csc_heq _ _ _ _ _).symm HEq.rfl
    refine (hV hB1 HEq.rfl).trans ?_
    rw [D.interchange]
    exact hH ((csc_heq _ _ _ _ _).symm.trans (heq_of_eq (Γ.minus_comp l₁ l₂))) (e_idV_compV _)
  exact (hV (hA.trans (csc_heq rfl h rfl rfl _).symm) hB).trans (theta_heq Γ h).symm

def thinOf (Γ : ConnectionPair D) : ThinStructure D where
  thin := fun h => theta Γ h
  thin_idV := fun f => thetaIdV Γ f _
  thin_idH := fun u => thetaIdH Γ u _
  thin_compH := fun h₁ h₂ => theta_compH Γ h₁ h₂ _
  thin_compV := fun h₁ h₂ => theta_compV Γ h₁ h₂ _

theorem thin_cast (T : ThinStructure D) {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (h : C.comp t₁ r₁ = C.comp l₁ b₁)
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) :
    castSqCore ht hb hl hr (T.thin h) = T.thin (by subst ht hb hl hr; exact h) := by
  subst ht hb hl hr; rfl

def connOf (T : ThinStructure D) : ConnectionPair D where
  plus := fun {a b} f => T.thin (rfl : C.comp (C.id a) f = C.comp (C.id a) f)
  minus := fun {a b} f => T.thin (rfl : C.comp f (C.id b) = C.comp f (C.id b))
  plus_id := fun a => T.thin_idV (C.id a)
  minus_id := fun a => T.thin_idV (C.id a)
  plus_comp := fun f g => by
    rw [← T.thin_idV f, T.thin_compH, thin_cast, T.thin_compV, thin_cast]
  minus_comp := fun f g => by
    rw [← T.thin_idV g, T.thin_compH, thin_cast, T.thin_compV, thin_cast]
  cancelH := fun f => by
    rw [T.thin_compH, thin_cast]; exact T.thin_idV f
  cancelV := fun f => by
    rw [T.thin_compV, thin_cast]; exact T.thin_idH f

theorem conn_ext (Γ Γ' : ConnectionPair D)
    (hp : ∀ {a b} (f : C.Hom a b), Γ.plus f = Γ'.plus f)
    (hm : ∀ {a b} (f : C.Hom a b), Γ.minus f = Γ'.minus f) : Γ = Γ' := by
  cases Γ with
  | mk p m _ _ _ _ _ _ =>
  cases Γ' with
  | mk p' m' _ _ _ _ _ _ =>
  have e1 : @p = @p' := by funext a b f; exact hp f
  have e2 : @m = @m' := by funext a b f; exact hm f
  subst e1 e2; rfl

theorem thin_ext (T T' : ThinStructure D)
    (hp : ∀ {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c}
      {r : C.Hom b d} (h : C.comp t r = C.comp l bt), T.thin h = T'.thin h) : T = T' := by
  cases T with
  | mk p _ _ _ _ =>
  cases T' with
  | mk p' _ _ _ _ =>
  have e1 : @p = @p' := by
    funext a b c d t bt l r h; exact hp h
  subst e1; rfl

theorem conn_thin (Γ : ConnectionPair D) : connOf (thinOf Γ) = Γ :=
  conn_ext _ _ (fun f => thetaPlus Γ f) (fun f => thetaMinus Γ f)

theorem thin_conn (T : ThinStructure D) : thinOf (connOf T) = T := by
  refine thin_ext _ _ (fun {a b c d t bt l r} h => ?_)
  show theta (connOf T) h = T.thin h
  unfold theta
  show castSqCore _ _ _ _ (D.compV (castSqCore rfl h rfl rfl
    (D.compH (D.idV t) (T.thin (rfl : C.comp (C.id b) r = C.comp (C.id b) r))))
    (D.compH (T.thin (rfl : C.comp l (C.id c) = C.comp l (C.id c))) (D.idV bt))) = T.thin h
  rw [← T.thin_idV t, ← T.thin_idV bt, T.thin_compH, T.thin_compH, thin_cast, T.thin_compV,
    thin_cast]

def bmEquiv : ConnectionPair D ≃ ThinStructure D where
  toFun := thinOf
  invFun := connOf
  left_inv := conn_thin
  right_inv := thin_conn

theorem gen_cast (Γ : ConnectionPair D) {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    {α : D.Sq t₁ b₁ l₁ r₁} (hα : GeneratedByConn D Γ α) :
    GeneratedByConn D Γ (castSqCore ht hb hl hr α) := by
  subst ht hb hl hr; exact hα

theorem gen_iff (Γ : ConnectionPair D) {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
    {l : C.Hom a c} {r : C.Hom b d} (α : D.Sq t bt l r) :
    GeneratedByConn D Γ α ↔ ∃ h : C.comp t r = C.comp l bt, α = (thinOf Γ).thin h := by
  constructor
  · intro hg
    induction hg with
    | idV f => exact ⟨by rw [C.comp_id, C.id_comp], (thetaIdV Γ f _).symm⟩
    | idH u => exact ⟨by rw [C.comp_id, C.id_comp], (thetaIdH Γ u _).symm⟩
    | plus f => exact ⟨rfl, (thetaPlus Γ f).symm⟩
    | minus f => exact ⟨rfl, (thetaMinus Γ f).symm⟩
    | compH _ _ ih₁ ih₂ =>
      obtain ⟨h₁, rfl⟩ := ih₁
      obtain ⟨h₂, rfl⟩ := ih₂
      exact ⟨_, (theta_compH Γ h₁ h₂
        (by rw [C.comp_assoc, h₂, ← C.comp_assoc, h₁, C.comp_assoc]))⟩
    | compV _ _ ih₁ ih₂ =>
      obtain ⟨h₁, rfl⟩ := ih₁
      obtain ⟨h₂, rfl⟩ := ih₂
      exact ⟨_, (theta_compV Γ h₁ h₂
        (by rw [← C.comp_assoc, h₁, C.comp_assoc, h₂, ← C.comp_assoc]))⟩
  · rintro ⟨h, rfl⟩
    exact gen_cast Γ _ _ _ _ (.compV (gen_cast Γ _ _ _ _ (.compH (.idV t) (.plus r)))
      (.compH (.minus l) (.idV bt)))

end BM

theorem p1 : ∀ {C : SmallCat} (D : EdgeSymDoubleCat C),
    Nonempty (ConnectionPair D ≃ ThinStructure D) := fun _ => ⟨bmEquiv⟩

theorem p2 : ∀ {C : SmallCat} (D : EdgeSymDoubleCat C) (Γ : ConnectionPair D),
      ∃ Θ : ThinStructure D,
        (∀ {a b} (f : C.Hom a b),
          Θ.thin (rfl : C.comp (C.id a) f = C.comp (C.id a) f) =
            Γ.plus f) ∧
        (∀ {a b} (f : C.Hom a b),
          Θ.thin (rfl : C.comp f (C.id b) = C.comp f (C.id b)) =
            Γ.minus f) ∧
        (∀ {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
           {l : C.Hom a c} {r : C.Hom b d} (α : D.Sq t bt l r),
          GeneratedByConn D Γ α ↔ ∃ h : C.comp t r = C.comp l bt, α = Θ.thin h) :=
  fun _ Γ => ⟨thinOf Γ, fun f => thetaPlus Γ f, fun f => thetaMinus Γ f, fun α => gen_iff Γ α⟩

end OMA.S_mo_44707

theorem OMA.solution : type_of% @OMA.S_mo_44707.main :=
  ⟨OMA.S_mo_44707.p1, OMA.S_mo_44707.p2, fun C => ⟨OMA.S_mo_44707.qAdj C⟩, OMA.S_mo_44707.p3b,
    OMA.S_mo_44707.p4, OMA.S_mo_44707.p5⟩
