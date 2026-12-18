import OMAStatements.S_mo_421886

namespace OMA_mo_421886_Proof

open OMA.S_mo_421886
open Classical

/-! ### Part 1: General Orthogonal Factorization System Unification -/

theorem ofs_id_mem (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (hOFS : IsOrthFactSys C L R) (X : C.Obj) :
    L (C.id X) ∧ R (C.id X) := by
  rcases hOFS.factor (C.id X) with ⟨M, l, r, hL, hR, hrl⟩
  have hsq : C.comp r l = C.comp r l := rfl
  rcases hOFS.lift l r l r hL hR hsq with ⟨d, _, huniq⟩
  have h1 : C.comp (C.comp l r) l = l := by rw [C.assoc, hrl, C.comp_id]
  have h2 : C.comp r (C.comp l r) = r := by rw [← C.assoc, hrl, C.id_comp]
  have hlr : C.comp l r = C.id M :=
    (huniq (C.comp l r) h1 h2).trans (huniq (C.id M) (C.id_comp l) (C.comp_id r)).symm
  have hIsoR : IsIso C r := ⟨l, hlr, hrl⟩
  have hIsoL : IsIso C l := ⟨r, hrl, hlr⟩
  refine ⟨?_, ?_⟩
  · rw [← hrl]; exact hOFS.L_comp_iso r l hIsoR hL
  · rw [← hrl]; exact hOFS.R_iso_comp r l hR hIsoL

theorem ofs_iso_iff (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (hOFS : IsOrthFactSys C L R) {X Y : C.Obj} (f : C.Hom X Y) :
    IsIso C f ↔ (L f ∧ R f) := by
  constructor
  · intro hIso
    have hIdX := (ofs_id_mem C L R hOFS X).1
    have hIdY := (ofs_id_mem C L R hOFS Y).2
    refine ⟨?_, ?_⟩
    · rw [← C.comp_id f]; exact hOFS.L_comp_iso f (C.id X) hIso hIdX
    · rw [← C.id_comp f]; exact hOFS.R_iso_comp (C.id Y) f hIdY hIso
  · rintro ⟨hL, hR⟩
    have hsq : C.comp f (C.id X) = C.comp (C.id Y) f := by rw [C.comp_id, C.id_comp]
    rcases hOFS.lift f f (C.id X) (C.id Y) hL hR hsq with ⟨g, ⟨hgf, hfg⟩, _⟩
    exact ⟨g, hgf, hfg⟩

theorem ofs_L_comp (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (hOFS : IsOrthFactSys C L R) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y)
    (hf : L f) (hg : L g) : L (C.comp g f) := by
  rcases hOFS.factor (C.comp g f) with ⟨M, l, r, hL, hR, hrl⟩
  rcases hOFS.lift f r l g hf hR hrl with ⟨d₁, ⟨hd₁f, hrd₁⟩, _⟩
  have hsq2 : C.comp r d₁ = C.comp (C.id Z) g := by rw [hrd₁, C.id_comp]
  rcases hOFS.lift g r d₁ (C.id Z) hg hR hsq2 with ⟨d₂, ⟨hd₂g, hrd₂⟩, _⟩
  rcases hOFS.lift l r l r hL hR rfl with ⟨_, _, huniq⟩
  have h1 : C.comp (C.comp d₂ r) l = l := by
    rw [C.assoc, hrl, ← C.assoc, hd₂g, hd₁f]
  have h2 : C.comp r (C.comp d₂ r) = r := by
    rw [← C.assoc, hrd₂, C.id_comp]
  have hd₂r : C.comp d₂ r = C.id M :=
    (huniq (C.comp d₂ r) h1 h2).trans (huniq (C.id M) (C.id_comp l) (C.comp_id r)).symm
  rw [← hrl]
  exact hOFS.L_comp_iso r l ⟨d₂, hd₂r, hrd₂⟩ hL

theorem ofs_R_comp (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (hOFS : IsOrthFactSys C L R) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y)
    (hf : R f) (hg : R g) : R (C.comp g f) := by
  rcases hOFS.factor (C.comp g f) with ⟨M, l, r, hL, hR, hrl⟩
  rcases hOFS.lift l g f r hL hg (by rw [← hrl]) with ⟨d₁, ⟨hd₁l, hgd₁⟩, _⟩
  have hsq2 : C.comp f (C.id X) = C.comp d₁ l := by rw [C.comp_id, hd₁l]
  rcases hOFS.lift l f (C.id X) d₁ hL hf hsq2 with ⟨d₂, ⟨hd₂l, hfd₂⟩, _⟩
  rcases hOFS.lift l r l r hL hR rfl with ⟨_, _, huniq⟩
  have h1 : C.comp (C.comp l d₂) l = l := by
    rw [C.assoc, hd₂l, C.comp_id]
  have h2 : C.comp r (C.comp l d₂) = r := by
    rw [← C.assoc, hrl, C.assoc, hfd₂, hgd₁]
  have hld₂ : C.comp l d₂ = C.id M :=
    (huniq (C.comp l d₂) h1 h2).trans (huniq (C.id M) (C.id_comp l) (C.comp_id r)).symm
  rw [← hrl]
  exact hOFS.R_iso_comp r l hR ⟨d₂, hd₂l, hld₂⟩

theorem ofs_factor_unique (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (hOFS : IsOrthFactSys C L R) {X Y M₁ M₂ : C.Obj}
    (l₁ : C.Hom X M₁) (r₁ : C.Hom M₁ Y) (l₂ : C.Hom X M₂) (r₂ : C.Hom M₂ Y)
    (hl₁ : L l₁) (hr₁ : R r₁) (hl₂ : L l₂) (hr₂ : R r₂)
    (heq : C.comp r₁ l₁ = C.comp r₂ l₂) :
    ∃ u : C.Hom M₁ M₂,
      IsIso C u ∧ C.comp u l₁ = l₂ ∧ C.comp r₂ u = r₁ ∧
      ∀ u' : C.Hom M₁ M₂, C.comp u' l₁ = l₂ → C.comp r₂ u' = r₁ → u' = u := by
  rcases hOFS.lift l₁ r₂ l₂ r₁ hl₁ hr₂ heq.symm with ⟨u, ⟨hul₁, hr₂u⟩, huniq⟩
  rcases hOFS.lift l₂ r₁ l₁ r₂ hl₂ hr₁ heq with ⟨v, ⟨hvl₂, hr₁v⟩, _⟩
  rcases hOFS.lift l₁ r₁ l₁ r₁ hl₁ hr₁ rfl with ⟨_, _, huniq1⟩
  rcases hOFS.lift l₂ r₂ l₂ r₂ hl₂ hr₂ rfl with ⟨_, _, huniq2⟩
  have hvu : C.comp v u = C.id M₁ :=
    (huniq1 (C.comp v u) (by rw [C.assoc, hul₁, hvl₂]) (by rw [← C.assoc, hr₁v, hr₂u])).trans
      (huniq1 (C.id M₁) (C.id_comp l₁) (C.comp_id r₁)).symm
  have huv : C.comp u v = C.id M₂ :=
    (huniq2 (C.comp u v) (by rw [C.assoc, hvl₂, hul₁]) (by rw [← C.assoc, hr₂u, hr₁v])).trans
      (huniq2 (C.id M₂) (C.id_comp l₂) (C.comp_id r₂)).symm
  exact ⟨u, ⟨v, hvu, huv⟩, hul₁, hr₂u, huniq⟩

theorem ofs_reflective (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (hOFS : IsOrthFactSys C L R) (T : Terminal C) (X : C.Obj) :
    ∃ (τX : C.Obj) (η : C.Hom X τX),
      R (T.toTerm τX) ∧
      ∀ (Y : C.Obj), R (T.toTerm Y) →
        ∀ (f : C.Hom X Y),
          ∃ g : C.Hom τX Y,
            C.comp g η = f ∧ ∀ g' : C.Hom τX Y, C.comp g' η = f → g' = g := by
  rcases hOFS.factor (T.toTerm X) with ⟨τX, η, r, hLη, hRr, _⟩
  have hr : r = T.toTerm τX := T.toTerm_unique τX r
  subst hr
  refine ⟨τX, η, hRr, fun Y hRY f => ?_⟩
  have hsq : C.comp (T.toTerm Y) f = C.comp (T.toTerm τX) η :=
    (T.toTerm_unique X _).trans (T.toTerm_unique X _).symm
  rcases hOFS.lift η (T.toTerm Y) f (T.toTerm τX) hLη hRY hsq with ⟨g, ⟨hgη, _⟩, huniq⟩
  refine ⟨g, hgη, fun g' hg'η => huniq g' hg'η (T.toTerm_unique τX _)⟩

theorem part1 (C : Cat) (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) (hOFS : IsOrthFactSys C L R) :
    (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f ↔ (L f ∧ R f)) ∧
    (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), L f → L g → L (C.comp g f)) ∧
    (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y), R f → R g → R (C.comp g f)) ∧
    (∀ {X Y M₁ M₂ : C.Obj} (l₁ : C.Hom X M₁) (r₁ : C.Hom M₁ Y)
       (l₂ : C.Hom X M₂) (r₂ : C.Hom M₂ Y),
       L l₁ → R r₁ → L l₂ → R r₂ → C.comp r₁ l₁ = C.comp r₂ l₂ →
       ∃ u : C.Hom M₁ M₂,
         IsIso C u ∧ C.comp u l₁ = l₂ ∧ C.comp r₂ u = r₁ ∧
         ∀ u' : C.Hom M₁ M₂, C.comp u' l₁ = l₂ → C.comp r₂ u' = r₁ → u' = u) ∧
    (∀ (T : Terminal C) (X : C.Obj),
      ∃ (τX : C.Obj) (η : C.Hom X τX),
        R (T.toTerm τX) ∧
        ∀ (Y : C.Obj), R (T.toTerm Y) →
          ∀ (f : C.Hom X Y),
            ∃ g : C.Hom τX Y,
              C.comp g η = f ∧ ∀ g' : C.Hom τX Y, C.comp g' η = f → g' = g) :=
  ⟨ofs_iso_iff C L R hOFS,
   ofs_L_comp C L R hOFS,
   ofs_R_comp C L R hOFS,
   ofs_factor_unique C L R hOFS,
   ofs_reflective C L R hOFS⟩

/-! ### Part 2: Topos (-1)-Truncation Instance (`SetCat`) -/

theorem setCat_ofs : IsOrthFactSys SetCat IsSurj IsInj where
  factor := fun {A B} f =>
    ⟨{ b : B // ∃ a : A, f a = b },
     fun a => ⟨f a, a, rfl⟩,
     fun m => m.1,
     fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩,
     fun _ _ h => Subtype.ext h,
     rfl⟩
  lift := fun {A B X Y} l r u v hl hr hsq => by
    let d : B → X := fun b => u (Classical.choose (hl b))
    have hdl : SetCat.comp d l = u := by
      funext a
      apply hr
      change r (u (Classical.choose (hl (l a)))) = r (u a)
      have h1 := congrFun hsq (Classical.choose (hl (l a)))
      have h2 := congrFun hsq a
      change r (u (Classical.choose (hl (l a)))) = v (l (Classical.choose (hl (l a)))) at h1
      change r (u a) = v (l a) at h2
      rw [h1, Classical.choose_spec (hl (l a)), h2]
    have hrd : SetCat.comp r d = v := by
      funext b
      have h1 := congrFun hsq (Classical.choose (hl b))
      change r (u (Classical.choose (hl b))) = v (l (Classical.choose (hl b))) at h1
      rw [Classical.choose_spec (hl b)] at h1
      exact h1
    refine ⟨d, ⟨hdl, hrd⟩, fun d' hd'l _ => ?_⟩
    funext b
    rcases hl b with ⟨a, rfl⟩
    exact (congrFun hd'l a).trans (congrFun hdl a).symm
  L_comp_iso := fun e l ⟨g, _, heg⟩ hl z => by
    rcases hl (g z) with ⟨x, hx⟩
    exact ⟨x, by change e (l x) = z; rw [hx]; exact congrFun heg z⟩
  R_iso_comp := fun r e hr ⟨g, hge, _⟩ x₁ x₂ h => by
    have h1 := hr _ _ h
    have h2 : g (e x₁) = g (e x₂) := congrArg g h1
    have h3 : g (e x₁) = x₁ := congrFun hge x₁
    have h4 : g (e x₂) = x₂ := congrFun hge x₂
    exact h3.symm.trans (h2.trans h4)

theorem part2 :
    IsOrthFactSys SetCat IsSurj IsInj ∧
    (∀ X : Type, IsInj (setTerminal.toTerm X) ↔ ∀ x y : X, x = y) :=
  ⟨setCat_ofs, fun _ => ⟨fun h x y => h x y rfl, fun h x y _ => h x y⟩⟩

/-! ### Part 3: Stable t-Structure Truncation Instance (`CochCat`) -/

theorem abHom_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  subst hfun
  rfl

theorem cochMap_ext {A B : CochZ} {f g : CochMap A B}
    (h : ∀ k x, (f.fn k).toFun x = (g.fn k).toFun x) : f = g := by
  cases f; cases g
  have hfn : _ = _ := funext fun k => abHom_ext (h k)
  subst hfn
  rfl

theorem isAbIso_id (A : AbGrp) : IsAbIso (AbHom.id A) :=
  ⟨AbHom.id A, fun _ => rfl, fun _ => rfl⟩

theorem isAbIso_comp {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbIso g) (hf : IsAbIso f) : IsAbIso (AbHom.comp g f) := by
  rcases hg with ⟨g', hgg1, hgg2⟩
  rcases hf with ⟨f', hff1, hff2⟩
  exact ⟨AbHom.comp f' g', fun x => by simp [AbHom.comp, hgg1, hff1],
    fun y => by simp [AbHom.comp, hff2, hgg2]⟩

def abCastInv {A B : AbGrp} (h : A = B) : AbHom B A := abCast h.symm

theorem abCast_toFun_rfl {A : AbGrp} (x : A.Carrier) : (abCast (rfl : A = A)).toFun x = x := rfl

theorem abCast_comp_self {A B : AbGrp} (h : A = B) (x : A.Carrier) :
    (abCast h.symm).toFun ((abCast h).toFun x) = x := by
  subst h; rfl

theorem abCast_comp_self' {A B : AbGrp} (h : A = B) (y : B.Carrier) :
    (abCast h).toFun ((abCast h.symm).toFun y) = y := by
  subst h; rfl

/-- Middle complex `M` factoring `f : A → B` into `CochL n` followed by `CochR n`:
`M^k = A^k` for `k ≤ n`, `M^k = B^k` for `k > n`. -/
def factorCoch (n : Int) {A B : CochZ} (f : CochMap A B) : CochZ where
  obj := fun k => if k ≤ n then A.obj k else B.obj k
  d := fun k =>
    if h1 : k ≤ n then
      if h2 : k + 1 ≤ n then
        AbHom.comp (abCast (by simp [h2])) (AbHom.comp (A.d k) (abCast (by simp [h1])))
      else
        AbHom.comp (abCast (by simp [h2])) (AbHom.comp (f.fn (k + 1)) (AbHom.comp (A.d k) (abCast (by simp [h1]))))
    else
      have h2 : ¬ k + 1 ≤ n := by omega
      AbHom.comp (abCast (by simp [h2])) (AbHom.comp (B.d k) (abCast (by simp [h1])))
  d_sq := fun k x => by
    by_cases h1 : k ≤ n
    · by_cases h2 : k + 1 ≤ n
      · by_cases h3 : k + 1 + 1 ≤ n
        · simp only [h1, h2, h3, dite_true, AbHom.comp, abCast_comp_self]
          have hsq := A.d_sq k ((abCast (by simp [h1])).toFun x)
          rw [hsq, (abCast (by simp [h3])).map_zero]
        · simp only [h1, h2, h3, dite_true, dite_false, AbHom.comp, abCast_comp_self]
          have hsq := A.d_sq k ((abCast (by simp [h1])).toFun x)
          rw [hsq, (f.fn (k + 1 + 1)).map_zero, (abCast (by simp [h3])).map_zero]
      · have h3 : ¬ k + 1 + 1 ≤ n := by omega
        simp only [h1, h2, h3, dite_true, dite_false, AbHom.comp, abCast_comp_self]
        rw [← f.comm (k + 1), A.d_sq, (f.fn (k + 1 + 1)).map_zero, (abCast (by simp [h3])).map_zero]
    · have h2 : ¬ k + 1 ≤ n := by omega
      have h3 : ¬ k + 1 + 1 ≤ n := by omega
      simp only [h1, h2, h3, dite_false, AbHom.comp, abCast_comp_self]
      rw [B.d_sq, (abCast (by simp [h3])).map_zero]

def factorL (n : Int) {A B : CochZ} (f : CochMap A B) : CochMap A (factorCoch n f) where
  fn := fun k =>
    if h : k ≤ n then
      abCast (by simp [factorCoch, h])
    else
      AbHom.comp (abCast (by simp [factorCoch, h])) (f.fn k)
  comm := fun k x => by
    by_cases h1 : k ≤ n
    · by_cases h2 : k + 1 ≤ n
      · simp only [factorCoch, h1, h2, dite_true, AbHom.comp, abCast_comp_self']
      · simp only [factorCoch, h1, h2, dite_true, dite_false, AbHom.comp, abCast_comp_self']
    · have h2 : ¬ k + 1 ≤ n := by omega
      simp only [factorCoch, h1, h2, dite_false, AbHom.comp, abCast_comp_self', f.comm]

def factorR (n : Int) {A B : CochZ} (f : CochMap A B) : CochMap (factorCoch n f) B where
  fn := fun k =>
    if h : k ≤ n then
      AbHom.comp (f.fn k) (abCast (by simp [factorCoch, h]))
    else
      abCast (by simp [factorCoch, h])
  comm := fun k x => by
    by_cases h1 : k ≤ n
    · by_cases h2 : k + 1 ≤ n
      · simp only [factorCoch, h1, h2, dite_true, AbHom.comp, abCast_comp_self, f.comm]
      · simp only [factorCoch, h1, h2, dite_true, dite_false, AbHom.comp, abCast_comp_self, f.comm]
    · have h2 : ¬ k + 1 ≤ n := by omega
      simp only [factorCoch, h1, h2, dite_false, AbHom.comp, abCast_comp_self]

theorem cochCat_ofs (n : Int) : IsOrthFactSys CochCat (CochL n) (CochR n) where
  factor := fun {A B} f => by
    refine ⟨factorCoch n f, factorL n f, factorR n f, ?_, ?_, ?_⟩
    · intro k hk
      simp only [factorL, dif_pos hk]
      exact ⟨abCast (by simp [factorCoch, hk]), abCast_comp_self _, abCast_comp_self' _⟩
    · intro k hk
      have hnot : ¬ k ≤ n := by omega
      simp only [factorR, dif_neg hnot]
      exact ⟨abCast (by simp [factorCoch, hnot]), abCast_comp_self _, abCast_comp_self' _⟩
    · apply cochMap_ext
      intro k x
      change ((factorR n f).fn k).toFun (((factorL n f).fn k).toFun x) = (f.fn k).toFun x
      by_cases hk : k ≤ n
      · simp only [factorL, factorR, dif_pos hk, AbHom.comp, abCast_comp_self]
      · simp only [factorL, factorR, dif_neg hk, AbHom.comp, abCast_comp_self]
  lift := fun {A B X Y} l r u v hl hr hsq => by
    have hsq_k : ∀ k x, (r.fn k).toFun ((u.fn k).toFun x) = (v.fn k).toFun ((l.fn k).toFun x) :=
      fun k x => by
        have := congrArg (fun (m : CochMap A Y) => (m.fn k).toFun x) hsq
        exact this
    let dFn : ∀ k : Int, AbHom (B.obj k) (X.obj k) := fun k =>
      if hk : k ≤ n then
        AbHom.comp (u.fn k) (Classical.choose (hl k hk))
      else
        AbHom.comp (Classical.choose (hr k (by omega))) (v.fn k)
    have hd_comm : ∀ (k : Int) (x : (B.obj k).Carrier),
        (dFn (k + 1)).toFun ((B.d k).toFun x) = (X.d k).toFun ((dFn k).toFun x) := by
      intro k x
      by_cases h1 : k ≤ n
      · let lk_inv := Classical.choose (hl k h1)
        have hlk_left : ∀ a, lk_inv.toFun ((l.fn k).toFun a) = a := (Classical.choose_spec (hl k h1)).1
        have hlk_right : ∀ b, (l.fn k).toFun (lk_inv.toFun b) = b := (Classical.choose_spec (hl k h1)).2
        by_cases h2 : k + 1 ≤ n
        · let lk1_inv := Classical.choose (hl (k + 1) h2)
          have hlk1_left : ∀ a, lk1_inv.toFun ((l.fn (k + 1)).toFun a) = a :=
            (Classical.choose_spec (hl (k + 1) h2)).1
          simp only [dFn, dif_pos h1, dif_pos h2, AbHom.comp]
          have hB : (B.d k).toFun x = (l.fn (k + 1)).toFun ((A.d k).toFun (lk_inv.toFun x)) := by
            rw [l.comm, hlk_right]
          rw [hB, hlk1_left, u.comm]
        · let rk1_inv := Classical.choose (hr (k + 1) (by omega))
          have hrk1_left : ∀ z, rk1_inv.toFun ((r.fn (k + 1)).toFun z) = z :=
            (Classical.choose_spec (hr (k + 1) (by omega))).1
          simp only [dFn, dif_pos h1, dif_neg h2, AbHom.comp]
          have hB : (B.d k).toFun x = (l.fn (k + 1)).toFun ((A.d k).toFun (lk_inv.toFun x)) := by
            rw [l.comm, hlk_right]
          rw [hB, ← hsq_k (k + 1), hrk1_left, u.comm]
      · have h2 : ¬ k + 1 ≤ n := by omega
        let rk_inv := Classical.choose (hr k (by omega))
        have hrk_right : ∀ y, (r.fn k).toFun (rk_inv.toFun y) = y :=
          (Classical.choose_spec (hr k (by omega))).2
        let rk1_inv := Classical.choose (hr (k + 1) (by omega))
        have hrk1_left : ∀ z, rk1_inv.toFun ((r.fn (k + 1)).toFun z) = z :=
          (Classical.choose_spec (hr (k + 1) (by omega))).1
        simp only [dFn, dif_neg h1, dif_neg h2, AbHom.comp]
        have hY : (v.fn (k + 1)).toFun ((B.d k).toFun x) =
            (r.fn (k + 1)).toFun ((X.d k).toFun (rk_inv.toFun ((v.fn k).toFun x))) := by
          rw [v.comm, r.comm, hrk_right]
        rw [hY, hrk1_left]
    let d : CochMap B X := ⟨dFn, hd_comm⟩
    have hdl : CochCat.comp d l = u := by
      apply cochMap_ext
      intro k a
      change (dFn k).toFun ((l.fn k).toFun a) = (u.fn k).toFun a
      by_cases hk : k ≤ n
      · simp only [dFn, dif_pos hk, AbHom.comp]
        rw [(Classical.choose_spec (hl k hk)).1]
      · simp only [dFn, dif_neg hk, AbHom.comp]
        rw [← hsq_k k, (Classical.choose_spec (hr k (by omega))).1]
    have hrd : CochCat.comp r d = v := by
      apply cochMap_ext
      intro k b
      change (r.fn k).toFun ((dFn k).toFun b) = (v.fn k).toFun b
      by_cases hk : k ≤ n
      · simp only [dFn, dif_pos hk, AbHom.comp]
        rw [hsq_k k, (Classical.choose_spec (hl k hk)).2]
      · simp only [dFn, dif_neg hk, AbHom.comp]
        rw [(Classical.choose_spec (hr k (by omega))).2]
    refine ⟨d, ⟨hdl, hrd⟩, fun d' hd'l hrd' => ?_⟩
    apply cochMap_ext
    intro k b
    by_cases hk : k ≤ n
    · rcases hl k hk with ⟨lk_inv, _, hlk_right⟩
      have h1 := congrArg (fun (m : CochMap A X) => (m.fn k).toFun (lk_inv.toFun b)) hd'l
      have h2 := congrArg (fun (m : CochMap A X) => (m.fn k).toFun (lk_inv.toFun b)) hdl
      change (d'.fn k).toFun ((l.fn k).toFun (lk_inv.toFun b)) = (u.fn k).toFun (lk_inv.toFun b) at h1
      change (d.fn k).toFun ((l.fn k).toFun (lk_inv.toFun b)) = (u.fn k).toFun (lk_inv.toFun b) at h2
      rw [hlk_right] at h1 h2
      exact h1.trans h2.symm
    · rcases hr k (by omega) with ⟨rk_inv, hrk_left, _⟩
      have h1 := congrArg (fun (m : CochMap B Y) => rk_inv.toFun ((m.fn k).toFun b)) hrd'
      have h2 := congrArg (fun (m : CochMap B Y) => rk_inv.toFun ((m.fn k).toFun b)) hrd
      change rk_inv.toFun ((r.fn k).toFun ((d'.fn k).toFun b)) = rk_inv.toFun ((v.fn k).toFun b) at h1
      change rk_inv.toFun ((r.fn k).toFun ((d.fn k).toFun b)) = rk_inv.toFun ((v.fn k).toFun b) at h2
      rw [hrk_left] at h1 h2
      exact h1.trans h2.symm
  L_comp_iso := fun e l ⟨g, hge, heg⟩ hl k hk => by
    have hek : IsAbIso (e.fn k) :=
      ⟨g.fn k,
       fun x => congrArg (fun (m : CochMap _ _) => (m.fn k).toFun x) hge,
       fun y => congrArg (fun (m : CochMap _ _) => (m.fn k).toFun y) heg⟩
    exact isAbIso_comp hek (hl k hk)
  R_iso_comp := fun r e hr ⟨g, hge, heg⟩ k hk => by
    have hek : IsAbIso (e.fn k) :=
      ⟨g.fn k,
       fun x => congrArg (fun (m : CochMap _ _) => (m.fn k).toFun x) hge,
       fun y => congrArg (fun (m : CochMap _ _) => (m.fn k).toFun y) heg⟩
    exact isAbIso_comp (hr k hk) hek

theorem part3 (n : Int) :
    IsOrthFactSys CochCat (CochL n) (CochR n) ∧
    (∀ K : CochZ, CochR n (cochTerminal.toTerm K) ↔
      ∀ k : Int, k > n → ∀ x : (K.obj k).Carrier, x = (K.obj k).zero) := by
  refine ⟨cochCat_ofs n, fun K => ?_⟩
  constructor
  · intro hR k hk x
    rcases hR k hk with ⟨g, hgf, _⟩
    have h1 := hgf x
    have h2 := hgf (K.obj k).zero
    change g.toFun PUnit.unit = x at h1
    change g.toFun PUnit.unit = (K.obj k).zero at h2
    exact h1.symm.trans h2
  · intro hZero k hk
    refine ⟨AbHom.zero zeroAb (K.obj k), fun x => ?_, fun _ => rfl⟩
    exact (hZero k hk x).symm

/-! ### Part 4: Collapse of Categorical n-Truncation in Stable Categories -/

def shiftCancelIso (k : Int) (X : CochZ) : CochMap (shiftCoch k (shiftCoch (-k) X)) X where
  fn := fun m => abCast (congrArg X.obj (by omega : (m + k) + (-k) = m))
  comm := fun m x => by
    change (abCast (congrArg X.obj (by omega : ((m + 1) + k) + (-k) = m + 1))).toFun
      ((abCast (congrArg (shiftCoch (-k) X).obj (by omega : (m + k) + 1 = (m + 1) + k))).toFun
        ((abCast (congrArg X.obj (by omega : ((m + k) + (-k)) + 1 = ((m + k) + 1) + (-k)))).toFun
          ((X.d ((m + k) + (-k))).toFun x))) =
      (X.d m).toFun ((abCast (congrArg X.obj (by omega : (m + k) + (-k) = m))).toFun x)
    have haux : ∀ (a b c : Int) (h1 : a + 1 = b) (h2 : b = c) (h3 : c = m + 1)
        (h5 : a = m) (y : (X.obj a).Carrier),
        (abCast (congrArg X.obj h3)).toFun
          ((abCast (congrArg X.obj h2)).toFun
            ((abCast (congrArg X.obj h1)).toFun ((X.d a).toFun y))) =
        (X.d m).toFun ((abCast (congrArg X.obj h5)).toFun y) := by
      intro a b c h1 h2 h3 h5 y
      subst h5; subst h1; subst h2
      rfl
    exact haux ((m + k) + (-k)) (((m + k) + 1) + (-k)) (((m + 1) + k) + (-k))
      (by omega) (by omega) (by omega) (by omega) x

theorem catTruncated_isZero (n : Int) (X : CochZ) (hTr : IsCatTruncated n X) : IsZeroCoch X := by
  intro m x
  let k := n + 1
  have hk : k > n := by omega
  have hZeroMap : shiftCancelIso k X = CochMap.zero (shiftCoch k (shiftCoch (-k) X)) X :=
    hTr (shiftCoch (-k) X) k hk (shiftCancelIso k X)
  let hEq : X.obj ((m + k) + (-k)) = X.obj m := congrArg X.obj (by omega)
  let y : (X.obj ((m + k) + (-k))).Carrier := (abCast hEq.symm).toFun x
  have hval := congrArg (fun (f : CochMap (shiftCoch k (shiftCoch (-k) X)) X) => (f.fn m).toFun y) hZeroMap
  change (abCast hEq).toFun ((abCast hEq.symm).toFun x) = (X.obj m).zero at hval
  rw [abCast_comp_self'] at hval
  exact hval

theorem part4 :
    (∀ (n : Int) (X : CochZ), IsCatTruncated n X → IsZeroCoch X) ∧
    CochR 0 (cochTerminal.toTerm intAtZero) ∧
    (∀ n : Int, ¬ IsCatTruncated n intAtZero) := by
  refine ⟨catTruncated_isZero, ?_, ?_⟩
  · exact ((part3 0).2 intAtZero).mpr fun k hk => by
      have hne : k ≠ 0 := by omega
      simp only [intAtZero]
      rw [if_neg hne]
      intro x; cases x; rfl
  · intro n hTr
    have hZ := catTruncated_isZero n intAtZero hTr 0 (1 : Int)
    exact (by decide : (1 : Int) ≠ 0) hZ

end OMA_mo_421886_Proof

theorem OMA.solution : type_of% @OMA.S_mo_421886.main :=
  ⟨OMA_mo_421886_Proof.part1,
   OMA_mo_421886_Proof.part2,
   OMA_mo_421886_Proof.part3,
   OMA_mo_421886_Proof.part4⟩
