import OMAStatements.S_mo_302678
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_302678

universe u v w

section
variable (K : Strict2Cat.{u, v, w})

theorem eqTC_trans {A B : K.Obj} {a b c : K.Hom A B} (h : a = b) (h' : b = c) :
    K.vcomp (eqToTwoCell K h) (eqToTwoCell K h') = eqToTwoCell K (h.trans h') := by
  subst h h'; exact K.id2_vcomp _

theorem eqTC_trans_assoc {A B : K.Obj} {a b c d : K.Hom A B} (h : a = b) (h' : b = c)
    (x : K.TwoCell c d) :
    K.vcomp (eqToTwoCell K h) (K.vcomp (eqToTwoCell K h') x) =
      K.vcomp (eqToTwoCell K (h.trans h')) x := by
  rw [← K.vassoc, eqTC_trans]

theorem eqTC_rfl {A B : K.Obj} {a : K.Hom A B} (h : a = a) : eqToTwoCell K h = K.id2 a := rfl

theorem whiskerL_eqTC {A B C : K.Obj} (f : K.Hom A B) {g₁ g₂ : K.Hom B C} (h : g₁ = g₂) :
    K.whiskerL f (eqToTwoCell K h) = eqToTwoCell K (congrArg (K.comp1 f) h) := by
  subst h; exact K.whiskerL_id2 _ _

theorem whiskerR_eqTC {A B C : K.Obj} {f₁ f₂ : K.Hom A B} (h : f₁ = f₂) (g : K.Hom B C) :
    K.whiskerR (eqToTwoCell K h) g = eqToTwoCell K (congrArg (fun x => K.comp1 x g) h) := by
  subst h; exact K.whiskerR_id2 _ _

theorem cancel_eqTC {A B : K.Obj} {a b c : K.Hom A B} (x : K.TwoCell a b) (y : K.TwoCell a c)
    (h : b = c) (e : K.vcomp x (eqToTwoCell K h) = y) : x = K.vcomp y (eqToTwoCell K h.symm) := by
  rw [← e, K.vassoc, eqTC_trans, eqTC_rfl, K.vcomp_id2]

theorem wL_id1' {A B : K.Obj} {g₁ g₂ : K.Hom A B} (α : K.TwoCell g₁ g₂) :
    K.whiskerL (K.id1 A) α = K.vcomp (eqToTwoCell K (K.id1_comp1 g₁))
      (K.vcomp α (eqToTwoCell K (K.id1_comp1 g₂).symm)) := by
  rw [← K.vassoc]; exact cancel_eqTC K _ _ _ (K.whiskerL_id1 α)

theorem wL_comp1' {A B C D : K.Obj} (f : K.Hom A B) (g : K.Hom B C)
    {h₁ h₂ : K.Hom C D} (α : K.TwoCell h₁ h₂) :
    K.whiskerL (K.comp1 f g) α = K.vcomp (eqToTwoCell K (K.assoc1 f g h₁))
      (K.vcomp (K.whiskerL f (K.whiskerL g α)) (eqToTwoCell K (K.assoc1 f g h₂).symm)) := by
  rw [← K.vassoc]; exact cancel_eqTC K _ _ _ (K.whiskerL_comp1 f g α)

theorem wR_comp1' {A B C D : K.Obj} {f₁ f₂ : K.Hom A B} (α : K.TwoCell f₁ f₂)
    (g : K.Hom B C) (h : K.Hom C D) :
    K.whiskerR α (K.comp1 g h) = K.vcomp (eqToTwoCell K (K.assoc1 f₁ g h).symm)
      (K.vcomp (K.whiskerR (K.whiskerR α g) h) (eqToTwoCell K (K.assoc1 f₂ g h))) := by
  rw [← K.vassoc]; exact cancel_eqTC K _ _ _ (K.whiskerR_comp1 α g h)

theorem wLwR' {A B C D : K.Obj} (f : K.Hom A B) {g₁ g₂ : K.Hom B C}
    (α : K.TwoCell g₁ g₂) (h : K.Hom C D) :
    K.whiskerL f (K.whiskerR α h) = K.vcomp (eqToTwoCell K (K.assoc1 f g₁ h).symm)
      (K.vcomp (K.whiskerR (K.whiskerL f α) h) (eqToTwoCell K (K.assoc1 f g₂ h))) := by
  rw [← K.vassoc]; exact cancel_eqTC K _ _ _ (K.whiskerL_whiskerR f α h)

theorem wL_comp1'' {A B C D : K.Obj} (f : K.Hom A B) (g : K.Hom B C)
    {h₁ h₂ : K.Hom C D} (α : K.TwoCell h₁ h₂) :
    K.whiskerL f (K.whiskerL g α) = K.vcomp (eqToTwoCell K (K.assoc1 f g h₁).symm)
      (K.vcomp (K.whiskerL (K.comp1 f g) α) (eqToTwoCell K (K.assoc1 f g h₂))) := by
  rw [wL_comp1']
  simp only [← K.vassoc, eqTC_trans, eqTC_rfl, K.id2_vcomp]
  simp only [K.vassoc, eqTC_trans, eqTC_rfl, K.vcomp_id2]

theorem interchange_assoc {A B C : K.Obj} {f₁ f₂ : K.Hom A B} {g₁ g₂ : K.Hom B C}
    (α : K.TwoCell f₁ f₂) (β : K.TwoCell g₁ g₂) {Z : K.Hom A C} (x : K.TwoCell (K.comp1 f₂ g₂) Z) :
    K.vcomp (K.whiskerR α g₁) (K.vcomp (K.whiskerL f₂ β) x) =
      K.vcomp (K.whiskerL f₁ β) (K.vcomp (K.whiskerR α g₂) x) := by
  rw [← K.vassoc, K.interchange, K.vassoc]

end

section
variable {K : Strict2Cat.{u, v, w}} {A B : K.Obj} (adj : Adjunction K A B)

def etaZ {X : K.Obj} (z : K.Hom A X) : K.TwoCell z (K.comp1 adj.f (K.comp1 adj.u z)) :=
  K.vcomp (eqToTwoCell K (K.id1_comp1 z).symm)
    (K.vcomp (K.whiskerR adj.unit z) (eqToTwoCell K (K.assoc1 adj.f adj.u z)))

def epsW {X : K.Obj} (w : K.Hom B X) : K.TwoCell (K.comp1 adj.u (K.comp1 adj.f w)) w :=
  K.vcomp (eqToTwoCell K (K.assoc1 adj.u adj.f w).symm)
    (K.vcomp (K.whiskerR adj.counit w) (eqToTwoCell K (K.id1_comp1 w)))

theorem etaZ_nat {X : K.Obj} {z z' : K.Hom A X} (γ : K.TwoCell z z') :
    K.vcomp γ (etaZ adj z') = K.vcomp (etaZ adj z) (K.whiskerL adj.f (K.whiskerL adj.u γ)) := by
  unfold etaZ
  rw [wL_comp1'']
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl, K.vcomp_id2, K.id2_vcomp]
  rw [interchange_assoc, wL_id1']
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl, K.vcomp_id2, K.id2_vcomp]

theorem epsW_nat {X : K.Obj} {w w' : K.Hom B X} (δ : K.TwoCell w w') :
    K.vcomp (K.whiskerL adj.u (K.whiskerL adj.f δ)) (epsW adj w') = K.vcomp (epsW adj w) δ := by
  unfold epsW
  rw [wL_comp1'']
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl, K.vcomp_id2, K.id2_vcomp]
  rw [← K.vassoc (K.whiskerL _ δ), ← K.interchange]
  rw [wL_id1']
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl, K.vcomp_id2, K.id2_vcomp]

theorem fin1 {X : K.Obj} (y : K.Hom A X)
    (h1 : K.comp1 adj.u y = K.comp1 (K.comp1 adj.u (K.id1 A)) y)
    (h2 : K.comp1 (K.comp1 adj.u (K.comp1 adj.f adj.u)) y = K.comp1 (K.comp1 (K.comp1 adj.u adj.f) adj.u) y)
    (h3 : K.comp1 (K.comp1 (K.id1 B) adj.u) y = K.comp1 adj.u y) :
    K.vcomp (eqToTwoCell K h1)
      (K.vcomp (K.whiskerR (K.whiskerL adj.u adj.unit) y)
        (K.vcomp (eqToTwoCell K h2) (K.vcomp (K.whiskerR (K.whiskerR adj.counit adj.u) y)
          (eqToTwoCell K h3)))) = K.id2 (K.comp1 adj.u y) := by
  have e : eqToTwoCell K h2 = K.whiskerR (eqToTwoCell K (K.assoc1 adj.u adj.f adj.u).symm) y :=
    (whiskerR_eqTC K _ y).symm
  rw [e, ← K.vassoc (K.whiskerR _ y) (K.whiskerR _ y), ← K.whiskerR_vcomp,
    ← K.vassoc (K.whiskerR _ y) (K.whiskerR _ y), ← K.whiskerR_vcomp, K.vassoc, adj.triR,
    K.whiskerR_vcomp, whiskerR_eqTC, whiskerR_eqTC]
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl]

theorem fin2 {X : K.Obj} (k : K.Hom B X)
    (h1 : K.comp1 adj.f k = K.comp1 (K.comp1 (K.id1 A) adj.f) k)
    (h2 : K.comp1 (K.comp1 (K.comp1 adj.f adj.u) adj.f) k = K.comp1 (K.comp1 adj.f (K.comp1 adj.u adj.f)) k)
    (h3 : K.comp1 (K.comp1 adj.f (K.id1 B)) k = K.comp1 adj.f k) :
    K.vcomp (eqToTwoCell K h1)
      (K.vcomp (K.whiskerR (K.whiskerR adj.unit adj.f) k)
        (K.vcomp (eqToTwoCell K h2) (K.vcomp (K.whiskerR (K.whiskerL adj.f adj.counit) k)
          (eqToTwoCell K h3)))) = K.id2 (K.comp1 adj.f k) := by
  have e : eqToTwoCell K h2 = K.whiskerR (eqToTwoCell K (K.assoc1 adj.f adj.u adj.f)) k :=
    (whiskerR_eqTC K _ k).symm
  rw [e, ← K.vassoc (K.whiskerR _ k) (K.whiskerR _ k), ← K.whiskerR_vcomp,
    ← K.vassoc (K.whiskerR _ k) (K.whiskerR _ k), ← K.whiskerR_vcomp, K.vassoc, adj.triL,
    K.whiskerR_vcomp, whiskerR_eqTC, whiskerR_eqTC]
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl]

theorem T1 {X : K.Obj} (y : K.Hom A X) :
    K.vcomp (K.whiskerL adj.u (etaZ adj y)) (epsW adj (K.comp1 adj.u y)) = K.id2 (K.comp1 adj.u y) := by
  unfold etaZ epsW
  simp only [K.whiskerL_vcomp, wLwR', wR_comp1', whiskerL_eqTC]
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl, K.vcomp_id2, K.id2_vcomp]
  exact fin1 adj y _ _ _

theorem T2 {X : K.Obj} (k : K.Hom B X) :
    K.vcomp (etaZ adj (K.comp1 adj.f k)) (K.whiskerL adj.f (epsW adj k)) = K.id2 (K.comp1 adj.f k) := by
  unfold etaZ epsW
  simp only [K.whiskerL_vcomp, wLwR', wR_comp1', whiskerL_eqTC]
  simp only [K.vassoc, eqTC_trans_assoc, eqTC_trans, eqTC_rfl, K.vcomp_id2, K.id2_vcomp]
  exact fin2 adj k _ _ _

def leftExtAdj {X : K.Obj} (y : K.Hom A X) : IsLeftExt K y adj.f (K.comp1 adj.u y) where
  equiv k :=
    { toFun := fun α => K.vcomp (etaZ adj y) (K.whiskerL adj.f α)
      invFun := fun β => K.vcomp (K.whiskerL adj.u β) (epsW adj k)
      left_inv := fun α => by
        simp only [K.whiskerL_vcomp, K.vassoc]
        rw [epsW_nat, ← K.vassoc, T1, K.id2_vcomp]
      right_inv := fun β => by
        simp only [K.whiskerL_vcomp]
        rw [← K.vassoc, ← etaZ_nat, K.vassoc, T2, K.vcomp_id2] }
  natural α β := by
    simp only [Equiv.coe_fn_mk, K.whiskerL_vcomp, K.vassoc]

def rightExtAdj {X : K.Obj} (y' : K.Hom B X) : IsRightExt K y' adj.u (K.comp1 adj.f y') where
  equiv k :=
    { toFun := fun α => K.vcomp (K.whiskerL adj.u α) (epsW adj y')
      invFun := fun β => K.vcomp (etaZ adj k) (K.whiskerL adj.f β)
      left_inv := fun α => by
        simp only [K.whiskerL_vcomp]
        rw [← K.vassoc, ← etaZ_nat, K.vassoc, T2, K.vcomp_id2]
      right_inv := fun β => by
        simp only [K.whiskerL_vcomp, K.vassoc]
        rw [epsW_nat, ← K.vassoc, T1, K.id2_vcomp] }
  natural α β := by
    simp only [Equiv.coe_fn_mk, K.whiskerL_vcomp, K.vassoc]

end

section
variable {K : Strict2Cat.{u, v, w}}

def leftExtIso {A B X : K.Obj} {y : K.Hom A X} {f : K.Hom A B} {e₁ e₂ : K.Hom B X}
    (E₁ : IsLeftExt K y f e₁) (E₂ : IsLeftExt K y f e₂) : TwoIso K e₁ e₂ where
  hom := (E₁.equiv e₂).symm (E₂.equiv e₂ (K.id2 e₂))
  inv := (E₂.equiv e₁).symm (E₁.equiv e₁ (K.id2 e₁))
  hom_inv := by
    apply (E₁.equiv e₁).injective
    rw [E₁.natural, Equiv.apply_symm_apply, ← E₂.natural, K.id2_vcomp, Equiv.apply_symm_apply]
  inv_hom := by
    apply (E₂.equiv e₂).injective
    rw [E₂.natural, Equiv.apply_symm_apply, ← E₁.natural, K.id2_vcomp, Equiv.apply_symm_apply]

def rightExtIso {A B X : K.Obj} {y : K.Hom B X} {u : K.Hom B A} {e₁ e₂ : K.Hom A X}
    (R₁ : IsRightExt K y u e₁) (R₂ : IsRightExt K y u e₂) : TwoIso K e₁ e₂ where
  hom := (R₂.equiv e₁).symm (R₁.equiv e₁ (K.id2 e₁))
  inv := (R₁.equiv e₂).symm (R₂.equiv e₂ (K.id2 e₂))
  hom_inv := by
    apply (R₁.equiv e₁).injective
    rw [R₁.natural, Equiv.apply_symm_apply, ← R₂.natural, K.vcomp_id2, Equiv.apply_symm_apply]
  inv_hom := by
    apply (R₂.equiv e₂).injective
    rw [R₂.natural, Equiv.apply_symm_apply, ← R₁.natural, K.vcomp_id2, Equiv.apply_symm_apply]

def isoTrans {A B : K.Obj} {a b c : K.Hom A B} (i : TwoIso K a b) (j : TwoIso K b c) :
    TwoIso K a c where
  hom := K.vcomp i.hom j.hom
  inv := K.vcomp j.inv i.inv
  hom_inv := by rw [K.vassoc, ← K.vassoc j.hom, j.hom_inv, K.id2_vcomp, i.hom_inv]
  inv_hom := by rw [K.vassoc, ← K.vassoc i.inv, i.inv_hom, K.id2_vcomp, j.inv_hom]

def mateIso (Y : AmbidextrousYoneda K) {A B : K.Obj} {g₁ g₂ : K.Hom A (Y.P B)}
    (i : TwoIso K g₁ g₂) : TwoIso K (Y.mate g₁) (Y.mate g₂) where
  hom := Y.mate2 i.inv
  inv := Y.mate2 i.hom
  hom_inv := by rw [← Y.mate2_vcomp, i.hom_inv, Y.mate2_id]
  inv_hom := by rw [← Y.mate2_vcomp, i.inv_hom, Y.mate2_id]

end

def trivK : Strict2Cat.{1, 0, 0} where
  Obj := ULift Bool
  Hom := fun _ _ => Unit
  TwoCell := fun _ _ => Unit
  id1 := by intros; exact ()
  comp1 := by intros; exact ()
  id1_comp1 := by intros; rfl
  comp1_id1 := by intros; rfl
  assoc1 := by intros; rfl
  id2 := by intros; exact ()
  vcomp := by intros; exact ()
  id2_vcomp := by intros; rfl
  vcomp_id2 := by intros; rfl
  vassoc := by intros; rfl
  whiskerL := by intros; exact ()
  whiskerR := by intros; exact ()
  whiskerL_id2 := by intros; rfl
  whiskerR_id2 := by intros; rfl
  whiskerL_vcomp := by intros; rfl
  whiskerR_vcomp := by intros; rfl
  interchange := by intros; rfl
  whiskerL_id1 := by intros; rfl
  whiskerR_id1 := by intros; rfl
  whiskerL_comp1 := by intros; rfl
  whiskerR_comp1 := by intros; rfl
  whiskerL_whiskerR := by intros; rfl

def trivY : AmbidextrousYoneda trivK where
  P := fun A => A
  Psharp := fun A => A
  Pmap := fun _ => ()
  y := fun _ => ()
  ySharp := fun _ => ()
  mate := Equiv.refl Unit
  mate2 := Equiv.refl Unit
  mate2_id := fun _ => rfl
  mate2_vcomp := fun _ _ => rfl
  mate_y := fun _ => rfl
  mate_postcomp := fun _ _ => rfl
  yoneda_leftExt := fun _ => ⟨fun _ => Equiv.refl Unit, fun _ _ => rfl⟩

def trivAdj : Adjunction trivK ⟨false⟩ ⟨true⟩ where
  f := ()
  u := ()
  unit := ()
  counit := ()
  triL := rfl
  triR := rfl

theorem part2' (K : Strict2Cat.{u, v, w}) (Y : AmbidextrousYoneda K) (A B : K.Obj)
    (adj : Adjunction K A B) (eL : K.Hom B (Y.P A)) (eR : K.Hom A (Y.Psharp B))
    (hL : IsLeftExt K (Y.y A) adj.f eL) (hR : IsRightExt K (Y.ySharp B) adj.u eR) :
    Nonempty (TwoIso K (Y.mate eL) eR) := by
  have i1 := mateIso Y (leftExtIso hL (Y.yoneda_leftExt adj.f))
  rw [Y.mate_postcomp, Y.mate_y] at i1
  exact ⟨isoTrans i1 (rightExtIso (rightExtAdj adj (Y.ySharp B)) hR)⟩

end OMA.S_mo_302678

theorem OMA.solution : type_of% @OMA.S_mo_302678.main :=
  ⟨fun K A B X adj y y' => ⟨⟨OMA.S_mo_302678.leftExtAdj adj y⟩, ⟨OMA.S_mo_302678.rightExtAdj adj y'⟩⟩,
    OMA.S_mo_302678.part2',
    ⟨OMA.S_mo_302678.trivK, OMA.S_mo_302678.trivY, _, _, OMA.S_mo_302678.trivAdj,
      fun h => Bool.noConfusion (congrArg ULift.down h)⟩⟩
