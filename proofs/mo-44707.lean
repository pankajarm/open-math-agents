import OMAStatements.S_mo_44707

open OMA.S_mo_44707

namespace OMA_mo_44707

-- ============================================================================
-- Section 0: castSqCore & HEq Helpers
-- ============================================================================

private lemma castSqCore_heq {C : SmallCat} {D : EdgeSymDoubleCat C} {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (α : D.Sq t₁ b₁ l₁ r₁) :
    HEq (castSqCore ht hb hl hr α) α := by
  subst ht; subst hb; subst hl; subst hr; rfl

private lemma compH_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b e c d f : C.Obj}
    {t₁ t₁' : C.Hom a b} {t₂ t₂' : C.Hom b e}
    {b₁ b₁' : C.Hom c d} {b₂ b₂' : C.Hom d f}
    {l l' : C.Hom a c} {m m' : C.Hom b d} {r r' : C.Hom e f}
    (ht₁ : t₁ = t₁') (ht₂ : t₂ = t₂') (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂')
    (hl : l = l') (hm : m = m') (hr : r = r')
    {α : D.Sq t₁ b₁ l m} {α' : D.Sq t₁' b₁' l' m'}
    {β : D.Sq t₂ b₂ m r} {β' : D.Sq t₂' b₂' m' r'}
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (D.compH α β) (D.compH α' β') := by
  subst ht₁; subst ht₂; subst hb₁; subst hb₂; subst hl; subst hm; subst hr
  cases eq_of_heq hα; cases eq_of_heq hβ; rfl

private lemma compV_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b c d e f : C.Obj}
    {t t' : C.Hom a b} {m m' : C.Hom c d} {bt bt' : C.Hom e f}
    {l₁ l₁' : C.Hom a c} {l₂ l₂' : C.Hom c e}
    {r₁ r₁' : C.Hom b d} {r₂ r₂' : C.Hom d f}
    (ht : t = t') (hm : m = m') (hbt : bt = bt')
    (hl₁ : l₁ = l₁') (hl₂ : l₂ = l₂') (hr₁ : r₁ = r₁') (hr₂ : r₂ = r₂')
    {α : D.Sq t m l₁ r₁} {α' : D.Sq t' m' l₁' r₁'}
    {β : D.Sq m bt l₂ r₂} {β' : D.Sq m' bt' l₂' r₂'}
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (D.compV α β) (D.compV α' β') := by
  subst ht; subst hm; subst hbt; subst hl₁; subst hl₂; subst hr₁; subst hr₂
  cases eq_of_heq hα; cases eq_of_heq hβ; rfl

private lemma idV_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b : C.Obj}
    {f g : C.Hom a b} (h : f = g) : HEq (D.idV f) (D.idV g) := by
  subst h; rfl

private lemma idH_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a c : C.Obj}
    {u v : C.Hom a c} (h : u = v) : HEq (D.idH u) (D.idH v) := by
  subst h; rfl

private lemma idH_compH_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b c d : C.Obj}
    {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compH (D.idH l) α) α :=
  HEq.trans (HEq.symm (castSqCore_heq (C.id_comp t) (C.id_comp bt) rfl rfl (D.compH (D.idH l) α)))
    (heq_of_eq (D.idH_compH α))

private lemma compH_idH_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b c d : C.Obj}
    {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compH α (D.idH r)) α :=
  HEq.trans (HEq.symm (castSqCore_heq (C.comp_id t) (C.comp_id bt) rfl rfl (D.compH α (D.idH r))))
    (heq_of_eq (D.compH_idH α))

private lemma idV_compV_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b c d : C.Obj}
    {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compV (D.idV t) α) α :=
  HEq.trans (HEq.symm (castSqCore_heq rfl rfl (C.id_comp l) (C.id_comp r) (D.compV (D.idV t) α)))
    (heq_of_eq (D.idV_compV α))

private lemma compV_idV_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b c d : C.Obj}
    {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) : HEq (D.compV α (D.idV bt)) α :=
  HEq.trans (HEq.symm (castSqCore_heq rfl rfl (C.comp_id l) (C.comp_id r) (D.compV α (D.idV bt))))
    (heq_of_eq (D.compV_idV α))

private lemma compH_assoc_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b e g c d f h : C.Obj}
    {t₁ : C.Hom a b} {t₂ : C.Hom b e} {t₃ : C.Hom e g}
    {b₁ : C.Hom c d} {b₂ : C.Hom d f} {b₃ : C.Hom f h}
    {l : C.Hom a c} {m₁ : C.Hom b d} {m₂ : C.Hom e f} {r : C.Hom g h}
    (α : D.Sq t₁ b₁ l m₁) (β : D.Sq t₂ b₂ m₁ m₂) (γ : D.Sq t₃ b₃ m₂ r) :
    HEq (D.compH (D.compH α β) γ) (D.compH α (D.compH β γ)) :=
  HEq.trans (HEq.symm (castSqCore_heq (C.comp_assoc t₁ t₂ t₃) (C.comp_assoc b₁ b₂ b₃) rfl rfl (D.compH (D.compH α β) γ)))
    (heq_of_eq (D.compH_assoc α β γ))

private lemma compV_assoc_heq {C : SmallCat} (D : EdgeSymDoubleCat C) {a b c d e f g h : C.Obj}
    {t : C.Hom a b} {m₁ : C.Hom c d} {m₂ : C.Hom e f} {bt : C.Hom g h}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {l₃ : C.Hom e g}
    {r₁ : C.Hom b d} {r₂ : C.Hom d f} {r₃ : C.Hom f h}
    (α : D.Sq t m₁ l₁ r₁) (β : D.Sq m₁ m₂ l₂ r₂) (γ : D.Sq m₂ bt l₃ r₃) :
    HEq (D.compV (D.compV α β) γ) (D.compV α (D.compV β γ)) :=
  HEq.trans (HEq.symm (castSqCore_heq rfl rfl (C.comp_assoc l₁ l₂ l₃) (C.comp_assoc r₁ r₂ r₃) (D.compV (D.compV α β) γ)))
    (heq_of_eq (D.compV_assoc α β γ))

private lemma cancelH_heq {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) : HEq (D.compH (Γ.plus f) (Γ.minus f)) (D.idV f) :=
  HEq.trans (HEq.symm (castSqCore_heq (C.id_comp f) (C.comp_id f) rfl rfl (D.compH (Γ.plus f) (Γ.minus f))))
    (heq_of_eq (Γ.cancelH f))

private lemma cancelV_heq {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) : HEq (D.compV (Γ.plus f) (Γ.minus f)) (D.idH f) :=
  HEq.trans (HEq.symm (castSqCore_heq rfl rfl (C.id_comp f) (C.comp_id f) (D.compV (Γ.plus f) (Γ.minus f))))
    (heq_of_eq (Γ.cancelV f))

private lemma thin_castSqCore {C : SmallCat} {D : EdgeSymDoubleCat C} (Θ : ThinStructure D)
    {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (h₁ : C.comp t₁ r₁ = C.comp l₁ b₁) (h₂ : C.comp t₂ r₂ = C.comp l₂ b₂) :
    castSqCore ht hb hl hr (Θ.thin h₁) = Θ.thin h₂ := by
  subst ht; subst hb; subst hl; subst hr; rfl

-- ============================================================================
-- Section 1: Brown–Mosa Equivalence (ConnectionPair D ≃ ThinStructure D)
-- ============================================================================

private def thinToConn {C : SmallCat} {D : EdgeSymDoubleCat C} (Θ : ThinStructure D) :
    ConnectionPair D where
  plus f := Θ.thin rfl
  minus f := Θ.thin rfl
  plus_id a := Θ.thin_idV (C.id a)
  minus_id a := Θ.thin_idV (C.id a)
  plus_comp f g := by
    rw [← Θ.thin_idV f, Θ.thin_compH,
        thin_castSqCore Θ (C.comp_id f) rfl rfl rfl _ (C.id_comp _).symm,
        Θ.thin_compV, thin_castSqCore Θ rfl rfl (C.id_comp (C.id _)) rfl _ rfl]
  minus_comp f g := by
    rw [← Θ.thin_idV g, Θ.thin_compH,
        thin_castSqCore Θ rfl (C.id_comp g) rfl rfl _ (C.comp_id _),
        Θ.thin_compV, thin_castSqCore Θ rfl rfl rfl (C.comp_id (C.id _)) _ rfl]
  cancelH f := by
    rw [Θ.thin_compH,
        thin_castSqCore Θ (C.id_comp f) (C.comp_id f) rfl rfl _ (by rw [C.comp_id, C.id_comp]),
        Θ.thin_idV f]
  cancelV f := by
    rw [Θ.thin_compV,
        thin_castSqCore Θ rfl rfl (C.id_comp f) (C.comp_id f) _ (by rw [C.id_comp, C.comp_id]),
        Θ.thin_idH f]

private def connThinSq {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (h : C.comp t r = C.comp l bt) : D.Sq t bt l r :=
  castSqCore (C.comp_id t) (C.id_comp bt) (C.id_comp l) (C.comp_id r)
    (D.compV (castSqCore rfl h rfl rfl (D.compH (D.idV t) (Γ.plus r)))
      (D.compH (Γ.minus l) (D.idV bt)))

private lemma connThinSq_heq {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (h : C.comp t r = C.comp l bt) :
    HEq (connThinSq Γ h)
      (D.compV (castSqCore rfl h rfl rfl (D.compH (D.idV t) (Γ.plus r)))
        (D.compH (Γ.minus l) (D.idV bt))) :=
  castSqCore_heq _ _ _ _ _

private def connToThin {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D) :
    ThinStructure D where
  thin h := connThinSq Γ h
  thin_idV f := by
    apply eq_of_heq
    refine HEq.trans (connThinSq_heq Γ _) ?_
    have htop : HEq (castSqCore rfl (by rw [C.comp_id, C.id_comp] : C.comp f (C.id _) = C.comp (C.id _) f) rfl rfl
        (D.compH (D.idV f) (Γ.plus (C.id _)))) (D.idV (C.comp (C.id _) f)) := by
      refine HEq.trans (castSqCore_heq _ _ _ _ _) ?_
      rw [Γ.plus_id, D.idV_compH]
      exact idV_heq D (by rw [C.comp_id, C.id_comp])
    have hbot : HEq (D.compH (Γ.minus (C.id _)) (D.idV f)) (D.idV (C.comp (C.id _) f)) := by
      rw [Γ.minus_id, D.idV_compH]
    have hV := compV_heq D (by rw [C.comp_id, C.id_comp]) rfl rfl rfl rfl rfl rfl htop hbot
    exact HEq.trans hV (HEq.trans (idV_compV_heq D (D.idV (C.comp (C.id _) f))) (idV_heq D (C.id_comp f)))
  thin_idH u := by
    apply eq_of_heq
    refine HEq.trans (connThinSq_heq Γ _) ?_
    have htop : HEq (castSqCore rfl (by rw [C.id_comp, C.comp_id] : C.comp (C.id _) u = C.comp u (C.id _)) rfl rfl
        (D.compH (D.idV (C.id _)) (Γ.plus u))) (Γ.plus u) := by
      refine HEq.trans (castSqCore_heq _ _ _ _ _) ?_
      rw [← D.idH_idV]
      exact idH_compH_heq D (Γ.plus u)
    have hbot : HEq (D.compH (Γ.minus u) (D.idV (C.id _))) (Γ.minus u) := by
      rw [← D.idH_idV]
      exact compH_idH_heq D (Γ.minus u)
    have hV := compV_heq D (C.comp_id _) (C.comp_id u) (C.id_comp _) rfl rfl rfl rfl htop hbot
    exact HEq.trans hV (cancelV_heq Γ u)
  thin_compH {a b e c d f t₁ t₂ b₁ b₂ l m r} h₁ h₂ := by
    apply eq_of_heq
    -- Express both α = connThinSq Γ h₁ and β = connThinSq Γ h₂ as 3-row vertical compositions!
    -- α = compV (compV (idV t₁) (idV t₁ | Γ⁺ m)) (Γ⁻ l | idV b₁)
    -- β = compV (compV (idV t₂ | Γ⁺ r) (Γ⁻ m | idV b₂)) (idV b₂)
    let A₁ := castSqCore rfl h₁ rfl rfl (D.compH (D.idV t₁) (Γ.plus m))
    let B₁ := D.compH (Γ.minus l) (D.idV b₁)
    let A₂ := castSqCore rfl h₂ rfl rfl (D.compH (D.idV t₂) (Γ.plus r))
    let B₂ := D.compH (Γ.minus m) (D.idV b₂)
    have hα' : HEq (connThinSq Γ h₁)
        (D.compV (D.idV (C.comp t₁ (C.id b))) (D.compV A₁ B₁)) :=
      HEq.trans (connThinSq_heq Γ h₁) (HEq.symm (idV_compV_heq D (D.compV A₁ B₁)))
    have hβ' : HEq (connThinSq Γ h₂)
        (D.compV A₂ (D.compV B₂ (D.idV (C.comp (C.id d) b₂)))) := by
      refine HEq.trans (connThinSq_heq Γ h₂) ?_
      exact compV_heq D rfl rfl rfl rfl (C.comp_id m).symm rfl (C.comp_id (C.id f)).symm
        HEq.rfl (HEq.symm (compV_idV_heq D B₂))
    have hH := compH_heq D (C.comp_id t₁).symm (C.comp_id t₂).symm (C.id_comp b₁).symm (C.id_comp b₂).symm
      (by rw [C.id_comp, C.id_comp]) (by rw [C.id_comp, C.comp_id]) (by rw [C.comp_id, C.comp_id])
      hα' hβ'
    -- Interchange at outer level:
    -- compH (compV (idV t₁) (compV A₁ B₁)) (compV A₂ (compV B₂ (idV b₂)))
    -- = compV (compH (idV t₁) A₂) (compH (compV A₁ B₁) (compV B₂ (idV b₂)))
    -- = compV (compH (idV t₁) A₂) (compV (compH A₁ B₂) (compH B₁ (idV b₂)))!
    -- Wait: check vertical edges of inner interchange:
    -- A₁ has right edge m, B₂ has left edge m!
    -- B₁ has right edge id d, idV b₂ has left edge id d!
    -- IT MATCHES ON THE NOSE!!
    have hinter : D.compH (D.compV (D.idV (C.comp t₁ (C.id b))) (D.compV A₁ B₁))
        (D.compV A₂ (D.compV B₂ (D.idV (C.comp (C.id d) b₂)))) =
        D.compV (D.compH (D.idV (C.comp t₁ (C.id b))) A₂)
          (D.compV (D.compH A₁ B₂) (D.compH B₁ (D.idV (C.comp (C.id d) b₂)))) := by
      rw [← D.interchange, ← D.interchange]
    -- Now simplify each of the 3 rows!
    -- Row 1: compH (idV (t₁;id b)) A₂ ≍ compH (idV (t₁;t₂)) (Γ⁺ r)
    have hrow1 : HEq (D.compH (D.idV (C.comp t₁ (C.id b))) A₂)
        (D.compH (D.idV (C.comp t₁ t₂)) (Γ.plus r)) := by
      have h1' : HEq A₂ (D.compH (D.idV t₂) (Γ.plus r)) := castSqCore_heq _ _ _ _ _
      have hc1 := compH_heq D (C.comp_id t₁) rfl (C.comp_id t₁) h₂.symm rfl rfl rfl (idV_heq D (C.comp_id t₁)) h1'
      have hc2 := HEq.symm (compH_assoc_heq D (D.idV t₁) (D.idV t₂) (Γ.plus r))
      have hc3 : D.compH (D.compH (D.idV t₁) (D.idV t₂)) (Γ.plus r) = D.compH (D.idV (C.comp t₁ t₂)) (Γ.plus r) := by
        rw [D.idV_compH]
      exact HEq.trans hc1 (HEq.trans hc2 (heq_of_eq hc3))
    -- Row 2: compH A₁ B₂ ≍ idV (C.comp (C.comp t₁ m) b₂)
    have hrow2 : HEq (D.compH A₁ B₂) (D.idV (C.comp (C.comp t₁ m) b₂)) := by
      have h1' : HEq A₁ (D.compH (D.idV t₁) (Γ.plus m)) := castSqCore_heq _ _ _ _ _
      have hc1 := compH_heq D rfl rfl h₁.symm rfl rfl rfl rfl h1' (HEq.refl B₂)
      -- compH (compH (idV t₁) (Γ⁺ m)) (compH (Γ⁻ m) (idV b₂))
      -- ≍ compH (idV t₁) (compH (compH (Γ⁺ m) (Γ⁻ m)) (idV b₂))
      have hc2 := compH_assoc_heq D (D.idV t₁) (Γ.plus m) B₂
      have hc3 := compH_heq D rfl (C.comp_assoc (C.id b) m b₂).symm rfl (C.comp_assoc m (C.id d) b₂).symm rfl rfl rfl
        (HEq.refl (D.idV t₁)) (HEq.symm (compH_assoc_heq D (Γ.plus m) (Γ.minus m) (D.idV b₂)))
      have hc4 := compH_heq D rfl (congrArg (fun x => C.comp x b₂) (C.id_comp m))
        rfl (congrArg (fun x => C.comp x b₂) (C.comp_id m)) rfl rfl rfl
        (HEq.refl (D.idV t₁)) (compH_heq D (C.id_comp m) rfl (C.comp_id m) rfl rfl rfl rfl (cancelH_heq Γ m) (HEq.refl (D.idV b₂)))
      have hc5 : D.compH (D.idV t₁) (D.compH (D.idV m) (D.idV b₂)) = D.idV (C.comp t₁ (C.comp m b₂)) := by
        rw [D.idV_compH, D.idV_compH]
      exact HEq.trans hc1 (HEq.trans hc2 (HEq.trans hc3 (HEq.trans hc4 (HEq.trans (heq_of_eq hc5) (idV_heq D (C.comp_assoc t₁ m b₂).symm)))))
    -- Row 3: compH B₁ (idV (id d ; b₂)) ≍ compH (Γ⁻ l) (idV (b₁;b₂))
    have hrow3 : HEq (D.compH B₁ (D.idV (C.comp (C.id d) b₂)))
        (D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂))) := by
      have hc1 := compH_heq D rfl (C.id_comp b₂) rfl (C.id_comp b₂) rfl rfl rfl (HEq.refl B₁) (idV_heq D (C.id_comp b₂))
      have hc2 := compH_assoc_heq D (Γ.minus l) (D.idV b₁) (D.idV b₂)
      have hc3 : D.compH (Γ.minus l) (D.compH (D.idV b₁) (D.idV b₂)) = D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂)) := by
        rw [D.idV_compH]
      exact HEq.trans hc1 (HEq.trans hc2 (heq_of_eq hc3))
    -- Combine Row 2 & Row 3: compV (Row 2) (Row 3) ≍ compH (Γ⁻ l) (idV (b₁;b₂))!
    have h23 : HEq (D.compV (D.compH A₁ B₂) (D.compH B₁ (D.idV (C.comp (C.id d) b₂))))
        (D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂))) := by
      have hmid_eq : C.comp (C.comp t₁ m) b₂ = C.comp l (C.comp b₁ b₂) := by
        rw [h₁, C.comp_assoc]
      have hrow2' := HEq.trans hrow2 (idV_heq D hmid_eq)
      have hc := compV_heq D (by rw [C.comp_id, ← C.comp_assoc, h₁, C.comp_assoc])
        (by rw [C.id_comp, C.comp_assoc]) (by rw [C.id_comp, C.id_comp, C.id_comp])
        rfl rfl rfl rfl hrow2' hrow3
      exact HEq.trans hc (idV_compV_heq D (D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂))))
    -- Combine Row 1 & (Row 2; Row 3):
    have htop_eq : C.comp (C.comp t₁ t₂) r = C.comp l (C.comp b₁ b₂) := by
      rw [C.comp_assoc, h₂, ← C.comp_assoc, h₁, C.comp_assoc]
    have h123 : HEq (D.compV (D.compH (D.idV (C.comp t₁ (C.id b))) A₂)
        (D.compV (D.compH A₁ B₂) (D.compH B₁ (D.idV (C.comp (C.id d) b₂)))))
        (connThinSq Γ htop_eq) := by
      have hrow1' : HEq (D.compH (D.idV (C.comp t₁ (C.id b))) A₂)
          (castSqCore rfl htop_eq rfl rfl (D.compH (D.idV (C.comp t₁ t₂)) (Γ.plus r))) :=
        HEq.trans hrow1 (HEq.symm (castSqCore_heq rfl htop_eq rfl rfl _))
      have hc := compV_heq D (by rw [C.comp_id, C.comp_id, C.comp_id])
        (by rw [C.comp_id, ← C.comp_assoc, h₁, C.comp_assoc])
        (by rw [C.id_comp, C.id_comp, C.id_comp])
        rfl (by rw [C.id_comp])
        rfl (by rw [C.comp_id])
        hrow1' h23
      exact HEq.trans hc (HEq.symm (connThinSq_heq Γ htop_eq))
    exact HEq.trans hH (HEq.trans (heq_of_eq hinter) h123)
  thin_compV {a b c d e f t m bt l₁ l₂ r₁ r₂} h₁ h₂ := by
    apply eq_of_heq
    -- Exact 90° transpose of thin_compH: 3-column horizontal composition!
    let A₁ := castSqCore rfl h₁ rfl rfl (D.compH (D.idV t) (Γ.plus r₁))
    let B₁ := D.compH (Γ.minus l₁) (D.idV m)
    let A₂ := castSqCore rfl h₂ rfl rfl (D.compH (D.idV m) (Γ.plus r₂))
    let B₂ := D.compH (Γ.minus l₂) (D.idV bt)
    -- Express α = compH (compV (idV t) (Γ⁻ l₁)) ... wait: we already have α = compV A₁ B₁!
    -- Even better: rewrite A₁ = compH (idV t) (Γ⁺ r₁) and B₁ = compH (Γ⁻ l₁) (idV m),
    -- and pad with idH l₁ / idH r₂ to get a 3-column grid!
    -- α = compH (idH l₁) (compV A₁ B₁) ... wait:
    -- Left col of α: idH (id a) | idV t | Γ⁺ r₁ (top), Γ⁻ l₁ | idV m | idH (id d) (bot)
    -- Wait: in α, top is (idV t | Γ⁺ r₁) (bottom edge t;r₁ = l₁;m), bot is (Γ⁻ l₁ | idV m).
    -- In β, top is (idV m | Γ⁺ r₂) (bottom edge m;r₂ = l₂;bt), bot is (Γ⁻ l₂ | idV bt).
    -- Notice: compV α β = compV (compV A₁ B₁) (compV A₂ B₂) ≍ compV A₁ (compV (compV B₁ A₂) B₂)!
    -- Look at compV B₁ A₂ = compV (Γ⁻ l₁ | idV m) (idV m | Γ⁺ r₂)!
    -- Pad B₁ on the right with idH (id d) and A₂ on the left with idH (id c)?
    -- NO! B₁ has bottom edge (id c ; m = m) and A₂ has top edge (m ; id d = m)!
    -- Pad B₁ on the right with idH (id d): (Γ⁻ l₁ | idV m | idH (id d)),
    -- Pad A₂ on the left with idH (id c): (idH (id c) | idV m | Γ⁺ r₂)!
    -- Now apply interchange to compV B₁ A₂:
    --   col 1: compV (Γ⁻ l₁) (idH (id c)) = Γ⁻ l₁ (top l₁, bot id c, left l₁, right id c)
    --   col 2: compV (idV m) (idV m) = idV m (top m, bot m, left id c, right id d)
    --   col 3: compV (idH (id d)) (Γ⁺ r₂) = Γ⁺ r₂ (top id d, bot r₂, left id d, right r₂)
    -- Wait: that gives (Γ⁻ l₁ | idV m | Γ⁺ r₂) = compH (Γ⁻ l₁) (compH (idV m) (Γ⁺ r₂))!
    -- Wait: then compV A₁ (Γ⁻ l₁ | idV m | Γ⁺ r₂) has A₁ = (idV t | Γ⁺ r₁) on top!
    -- Pad A₁ on the right with idH (id d)? No, Γ⁺ r₁ has right edge r₁!
    -- Even better: pad A₁ on the right with idV? No, use Γ.plus_comp and Γ.minus_comp directly!
    -- Look at Γ.plus_comp r₁ r₂:
    --   compV (Γ⁺ r₁) (idV r₁ | Γ⁺ r₂) = Γ⁺ (r₁;r₂)!
    -- Look at Γ.minus_comp l₁ l₂:
    --   compV (Γ⁻ l₁ | idV l₂) (Γ⁻ l₂) = Γ⁻ (l₁;l₂)!
    -- Let's check the 2-column vertical composition of:
    --   Row 1: (idV t | Γ⁺ r₁)           [top: t;id b, bot: t;r₁ = l₁;m, left: id a, right: r₁]
    --   Row 2: (Γ⁻ l₁ | idV m)           [top: l₁;m, bot: id c;m, left: l₁, right: id d]
    --   Row 3: (idV m | Γ⁺ r₂)           [top: m;id d, bot: m;r₂ = l₂;bt, left: id c, right: r₂]
    --   Row 4: (Γ⁻ l₂ | idV bt)          [top: l₂;bt, bot: id e;bt, left: l₂, right: id f]
    -- Wait: in Row 2 + Row 3, the horizontal decomposition is:
    --   Row 2 = compH (Γ⁻ l₁) (idV m)
    --   Row 3 = compH (idV (id c)) (compH (idV m) (Γ⁺ r₂))  (NO! idV (id c) = idH (id c) has left/right id c!)
    --   So compV (Row 2) (Row 3) = compH (compV (Γ⁻ l₁) (idV (id c))) (compV (idV m) (compH (idV m) (Γ⁺ r₂)))
    --                            = compH (Γ⁻ l₁) (compH (idV m) (Γ⁺ r₂))!
    -- Now combine Row 1 with Row 2+3:
    --   Row 1 has bottom l₁;m, and Row 2+3 has top l₁;m!
    --   Wait: Row 1 is (idV t | Γ⁺ r₁), whose bottom is t;r₁ = l₁;m.
    --   We want to combine Γ⁺ r₁ with Γ⁺ r₂ using Γ.plus_comp!
    --   Where does (idV r₁ | Γ⁺ r₂) come from?
    --   From Row 1 = (idV t | Γ⁺ r₁) over (idV t | idV r₁ | Γ⁺ r₂)?
    --   YES!! Look at Row 1 + Row 2 + Row 3 + Row 4:
    --   Let's check:
    --     (idV t | Γ⁺ r₁) has bot t;r₁.
    --     We can write:
    --     compV (idV t | Γ⁺ r₁) (idV t | idV r₁ | Γ⁺ r₂)
    --       = compH (compV (idV t) (idV t)) (compV (Γ⁺ r₁) (idV r₁ | Γ⁺ r₂))
    --       = compH (idV t) (Γ⁺ (r₁;r₂))!!
    --   AND on the bottom:
    --     compV (Γ⁻ l₁ | idV l₂ | idV bt) (Γ⁻ l₂ | idV bt)
    --       = compH (compV (Γ⁻ l₁ | idV l₂) (Γ⁻ l₂)) (compV (idV bt) (idV bt))
    --       = compH (Γ⁻ (l₁;l₂)) (idV bt)!!
    --   AND what is the middle between (idV t | Γ⁺ (r₁;r₂)) and (Γ⁻ (l₁;l₂) | idV bt)?
    --     Wait: (idV t | idV r₁ | Γ⁺ r₂) has top t;r₁ = l₁;m and bot t;r₁;r₂ = l₁;m;r₂ = l₁;l₂;bt!
    --     And (Γ⁻ l₁ | idV l₂ | idV bt) has top l₁;l₂;bt and bot l₂;bt!
    --     Wait: compare compV (idV (l₁;m) | Γ⁺ r₂) (Γ⁻ l₁ | idV (l₂;bt)) with
    --     compV (Γ⁻ l₁ | idV m) (idV m | Γ⁺ r₂)!!
    --     Let's check BOTH sides by interchange!
    --     Side A: compV (Γ⁻ l₁ | idV m) (idV (id c) | idV m | Γ⁺ r₂)
    --           = compH (Γ⁻ l₁) (compH (idV m) (Γ⁺ r₂))!
    --     Side B: compV (idV l₁ | idV m | Γ⁺ r₂) (Γ⁻ l₁ | idV (l₂;bt))
    --           = compH (compV (idV l₁) (Γ⁻ l₁)) (compV (idV m | Γ⁺ r₂) (idV (m;r₂)))
    --           = compH (Γ⁻ l₁) (compH (idV m) (Γ⁺ r₂))!!
    --     THEY ARE IDENTICALLY EQUAL!!
    -- OH!! MY!! GOODNESS!!
    -- Let's verify that 3-step chain:
    -- Step 1: compV B₁ A₂ ≍ compH (Γ⁻ l₁) A₂  (since B₁ = compH (Γ⁻ l₁) (idV m) and A₂ ≍ compH (idH (id c)) A₂)
    -- Step 2: compH (Γ⁻ l₁) A₂ ≍ compV (compH (idV l₁) A₂) (compH (Γ⁻ l₁) (idV (C.comp l₂ bt)))
    --         (by interchange: compV (idV l₁) (Γ⁻ l₁) ≍ Γ⁻ l₁, and compV A₂ (idV (l₂;bt)) ≍ A₂!)
    -- Step 3: Now substitute into compV A₁ (compV (compV B₁ A₂) B₂):
    --         ≍ compV (compV A₁ (compH (idV l₁) A₂)) (compV (compH (Γ⁻ l₁) (idV (l₂;bt))) B₂)!
    --         Top half: compV (idV t | Γ⁺ r₁) (idV (t;r₁) | Γ⁺ r₂) = compH (idV t) (compV (Γ⁺ r₁) (idV r₁ | Γ⁺ r₂)) = compH (idV t) (Γ⁺ (r₁;r₂))!
    --         Bot half: compV (Γ⁻ l₁ | idV (l₂;bt)) (Γ⁻ l₂ | idV bt) = compH (compV (Γ⁻ l₁ | idV l₂) (Γ⁻ l₂)) (idV bt) = compH (Γ⁻ (l₁;l₂)) (idV bt)!
    -- THAT'S LITERALLY 100% RIGOROUS AND USES ONLY plus_comp, minus_comp, AND interchange!!
    have hcast : ∀ {a' b' c' d' : C.Obj} {t₁ t₂ : C.Hom a' b'} {b₁ b₂ : C.Hom c' d'}
        {l₁ l₂ : C.Hom a' c'} {r₁ r₂ : C.Hom b' d'}
        (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (α : D.Sq t₁ b₁ l₁ r₁),
        HEq (castSqCore ht hb hl hr α) α := fun ht hb hl hr _ => by subst ht; subst hb; subst hl; subst hr; rfl
    let B₁' := castSqCore rfl (by rw [C.id_comp, C.comp_id] : C.comp (C.id c) m = C.comp m (C.id d)) rfl rfl B₁
    have hB1'_heq : HEq B₁' B₁ := hcast _ _ _ _ B₁
    have hα : HEq (connThinSq Γ h₁) (D.compV A₁ B₁') :=
      HEq.trans (connThinSq_heq Γ h₁)
        (compV_heq D rfl rfl (by rw [C.id_comp, C.comp_id]) rfl rfl rfl rfl HEq.rfl (HEq.symm hB1'_heq))
    have hβ : HEq (connThinSq Γ h₂) (D.compV A₂ B₂) := connThinSq_heq Γ h₂
    have hV0 := compV_heq D (C.comp_id t).symm (C.comp_id m).symm (C.id_comp bt).symm
      (C.id_comp l₁).symm (C.id_comp l₂).symm (C.comp_id r₁).symm (C.comp_id r₂).symm hα hβ
    -- Reassociate: compV (compV A₁ B₁') (compV A₂ B₂) ≍ compV A₁ (compV (compV B₁' A₂) B₂)
    have hV1 := compV_assoc_heq D A₁ B₁' (D.compV A₂ B₂)
    have hV2 := compV_heq D rfl rfl rfl rfl (C.comp_assoc l₁ (C.id c) l₂).symm rfl (C.comp_assoc (C.id d) r₂ (C.id f)).symm
      (HEq.refl A₁) (HEq.symm (compV_assoc_heq D B₁' A₂ B₂))
    -- Step 1: compV B₁' A₂ ≍ compH (Γ⁻ l₁) A₂
    have hBA : HEq (D.compV B₁' A₂) (D.compH (Γ.minus l₁) A₂) := by
      have hB1_mid : HEq B₁' (D.compH (Γ.minus l₁) (D.idV (C.comp m (C.id d)))) :=
        HEq.trans (castSqCore_heq _ _ _ _ _)
          (compH_heq D rfl (C.comp_id m).symm rfl (C.comp_id m).symm rfl rfl rfl HEq.rfl (idV_heq D (C.comp_id m).symm))
      have hA2_mid : HEq A₂ (D.compH (D.idV (C.id c)) A₂) := by
        rw [← D.idH_idV]; exact HEq.symm (idH_compH_heq D A₂)
      have hc' := compV_heq D (by rw [C.comp_id]) (by rw [C.id_comp]) (by rw [C.id_comp])
        rfl rfl rfl rfl hB1_mid hA2_mid
      have hi' : D.compV (D.compH (Γ.minus l₁) (D.idV (C.comp m (C.id d)))) (D.compH (D.idV (C.id c)) A₂) =
          D.compH (D.compV (Γ.minus l₁) (D.idV (C.id c))) (D.compV (D.idV (C.comp m (C.id d))) A₂) :=
        D.interchange _ _ _ _
      have hL := compV_idV_heq D (Γ.minus l₁)
      have hR := idV_compV_heq D A₂
      exact HEq.trans hc' (HEq.trans (heq_of_eq hi') (compH_heq D rfl rfl rfl rfl (C.comp_id l₁) (C.id_comp (C.id c)) (C.id_comp r₂) hL hR))
    -- Step 2: compH (Γ⁻ l₁) A₂ ≍ compV (compH (idV l₁) A₂) (compH (Γ⁻ l₁) (idV (C.comp l₂ bt)))
    have hSwap : HEq (D.compH (Γ.minus l₁) A₂)
        (D.compV (D.compH (D.idV l₁) A₂) (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt)))) := by
      have hi : D.compV (D.compH (D.idV l₁) A₂) (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt))) =
          D.compH (D.compV (D.idV l₁) (Γ.minus l₁)) (D.compV A₂ (D.idV (C.comp l₂ bt))) :=
        D.interchange _ _ _ _
      have hL := idV_compV_heq D (Γ.minus l₁)
      have hR := compV_idV_heq D A₂
      exact HEq.symm (HEq.trans (heq_of_eq hi) (compH_heq D rfl rfl rfl rfl (C.id_comp l₁) (C.id_comp (C.id c)) (C.comp_id r₂) hL hR))
    -- Step 3: Substitute into compV A₁ (compV (compV B₁' A₂) B₂) and reassociate into
    --         compV (compV A₁ X) (compV Y B₂)!
    let X := castSqCore (by rw [C.comp_id] : C.comp l₁ (C.comp m (C.id d)) = C.comp l₁ m) rfl rfl rfl (D.compH (D.idV l₁) A₂)
    let Y := castSqCore rfl (C.id_comp (C.comp l₂ bt)) rfl rfl (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt)))
    have hX_heq : HEq X (D.compH (D.idV l₁) A₂) := hcast _ _ _ _ _
    have hY_heq : HEq Y (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt))) := hcast _ _ _ _ _
    have hXY : HEq (D.compV (D.compH (D.idV l₁) A₂) (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt)))) (D.compV X Y) :=
      compV_heq D (by rw [C.comp_id]) rfl (C.id_comp _) rfl rfl rfl rfl (HEq.symm hX_heq) (HEq.symm hY_heq)
    have hMid : HEq (D.compV A₁ (D.compV (D.compV B₁' A₂) B₂))
        (D.compV (D.compV A₁ X) (D.compV Y B₂)) := by
      have h1' := compV_heq D rfl rfl rfl rfl
        (by rw [C.comp_id, C.id_comp] : C.comp (C.comp l₁ (C.id c)) l₂ = C.comp (C.comp (C.id a) l₁) l₂) rfl
        (by rw [C.id_comp, C.comp_id, C.comp_id] : C.comp (C.comp (C.id d) r₂) (C.id f) = C.comp (C.comp r₂ (C.id f)) (C.id f))
        (HEq.refl A₁) (compV_heq D rfl rfl rfl
          (by rw [C.comp_id, C.id_comp]) rfl (by rw [C.id_comp, C.comp_id]) rfl
          (HEq.trans hBA (HEq.trans hSwap hXY)) (HEq.refl B₂))
      have h2' := compV_heq D rfl rfl rfl rfl (C.comp_assoc (C.id a) l₁ l₂) rfl (C.comp_assoc r₂ (C.id f) (C.id f))
        (HEq.refl A₁) (compV_assoc_heq D X Y B₂)
      have h3' := HEq.symm (compV_assoc_heq D A₁ X (D.compV Y B₂))
      exact HEq.trans h1' (HEq.trans h2' h3')
    -- Step 4: Top half: compV A₁ X ≍ compH (idV t) (Γ⁺ (r₁;r₂))
    have hTop : HEq (D.compV A₁ X)
        (D.compH (D.idV t) (Γ.plus (C.comp r₁ r₂))) := by
      have hA1' : HEq A₁ (D.compH (D.idV t) (Γ.plus r₁)) := castSqCore_heq _ _ _ _ _
      have hX1 : HEq X (D.compH (D.idV t) (castSqCore (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂)))) := by
        have hA2' : HEq A₂ (D.compH (D.idV m) (Γ.plus r₂)) := castSqCore_heq _ _ _ _ _
        have hc1 := compH_heq D rfl rfl rfl h₂.symm rfl rfl rfl (HEq.refl (D.idV l₁)) hA2'
        have hc2 := HEq.symm (compH_assoc_heq D (D.idV l₁) (D.idV m) (Γ.plus r₂))
        have hc3 : HEq (D.compH (D.compH (D.idV l₁) (D.idV m)) (Γ.plus r₂))
            (D.compH (D.compH (D.idV t) (D.idV r₁)) (Γ.plus r₂)) := by
          rw [D.idV_compH, D.idV_compH]
          exact compH_heq D h₁.symm rfl h₁.symm rfl rfl rfl rfl (idV_heq D h₁.symm) (HEq.refl (Γ.plus r₂))
        have hc4 := compH_assoc_heq D (D.idV t) (D.idV r₁) (Γ.plus r₂)
        have hc5 := compH_heq D rfl (C.comp_id r₁) rfl rfl rfl rfl rfl (HEq.refl (D.idV t))
          (HEq.symm (castSqCore_heq (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂))))
        exact HEq.trans hX_heq (HEq.trans hc1 (HEq.trans hc2 (HEq.trans hc3 (HEq.trans hc4 hc5))))
      have hbot_eq : C.comp l₁ (C.comp l₂ bt) = C.comp t (C.comp r₁ r₂) := by
        rw [← h₂, ← C.comp_assoc, ← h₁, C.comp_assoc]
      have hc := compV_heq D rfl h₁.symm hbot_eq rfl rfl rfl rfl hA1' hX1
      have hi : D.compV (D.compH (D.idV t) (Γ.plus r₁))
          (D.compH (D.idV t) (castSqCore (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂)))) =
          D.compH (D.compV (D.idV t) (D.idV t))
            (D.compV (Γ.plus r₁) (castSqCore (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂)))) :=
        D.interchange _ _ _ _
      have hL := idV_compV_heq D (D.idV t)
      have hR : HEq (D.compV (Γ.plus r₁) (castSqCore (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂))))
          (Γ.plus (C.comp r₁ r₂)) :=
        HEq.trans (HEq.symm (castSqCore_heq rfl rfl (C.id_comp (C.id b)) rfl _)) (heq_of_eq (Γ.plus_comp r₁ r₂))
      exact HEq.trans hc (HEq.trans (heq_of_eq hi) (compH_heq D rfl rfl rfl rfl (C.id_comp (C.id a)) (C.id_comp (C.id b)) rfl hL hR))
    -- Step 5: Bot half: compV Y B₂ ≍ compH (Γ⁻ (l₁;l₂)) (idV bt)
    have hBot : HEq (D.compV Y B₂)
        (D.compH (Γ.minus (C.comp l₁ l₂)) (D.idV bt)) := by
      have hY1 : HEq Y
          (D.compH (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂))) (D.idV bt)) := by
        have hc1 : D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt)) = D.compH (Γ.minus l₁) (D.compH (D.idV l₂) (D.idV bt)) := by
          rw [D.idV_compH]
        have hc2 := HEq.symm (compH_assoc_heq D (Γ.minus l₁) (D.idV l₂) (D.idV bt))
        have hc3 := compH_heq D rfl rfl (C.id_comp l₂) rfl rfl rfl rfl
          (HEq.symm (castSqCore_heq rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂)))) (HEq.refl (D.idV bt))
        exact HEq.trans hY_heq (HEq.trans (heq_of_eq hc1) (HEq.trans hc2 hc3))
      have hc := compV_heq D (C.comp_assoc l₁ l₂ bt).symm rfl rfl
        rfl rfl rfl rfl hY1 (HEq.refl B₂)
      have hi : D.compV (D.compH (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂))) (D.idV bt))
          (D.compH (Γ.minus l₂) (D.idV bt)) =
          D.compH (D.compV (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂))) (Γ.minus l₂))
            (D.compV (D.idV bt) (D.idV bt)) :=
        D.interchange _ _ _ _
      have hL : HEq (D.compV (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂))) (Γ.minus l₂))
          (Γ.minus (C.comp l₁ l₂)) :=
        HEq.trans (HEq.symm (castSqCore_heq rfl rfl rfl (C.comp_id (C.id e)) _)) (heq_of_eq (Γ.minus_comp l₁ l₂))
      have hR := idV_compV_heq D (D.idV bt)
      exact HEq.trans hc (HEq.trans (heq_of_eq hi) (compH_heq D rfl rfl rfl rfl rfl (C.comp_id (C.id e)) (C.id_comp (C.id f)) hL hR))
    -- Combine Step 4 & Step 5!
    have hcomp_eq : C.comp t (C.comp r₁ r₂) = C.comp (C.comp l₁ l₂) bt := by
      rw [← C.comp_assoc, h₁, C.comp_assoc, h₂, ← C.comp_assoc]
    have hTop' : HEq (D.compV A₁ X)
        (castSqCore rfl hcomp_eq rfl rfl (D.compH (D.idV t) (Γ.plus (C.comp r₁ r₂)))) :=
      HEq.trans hTop (HEq.symm (castSqCore_heq rfl hcomp_eq rfl rfl _))
    have hFinal := compV_heq D rfl (C.comp_assoc l₁ l₂ bt).symm rfl
      (C.comp_id (C.id a)) rfl rfl (C.comp_id (C.id f))
      hTop' hBot
    exact HEq.trans hV0 (HEq.trans hV1 (HEq.trans hV2 (HEq.trans hMid (HEq.trans hFinal (HEq.symm (connThinSq_heq Γ hcomp_eq))))))

private lemma connToThin_plus {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    (connToThin Γ).thin (rfl : C.comp (C.id a) f = C.comp (C.id a) f) = Γ.plus f := by
  apply eq_of_heq
  refine HEq.trans (connThinSq_heq Γ _) ?_
  have htop : HEq (castSqCore rfl rfl rfl rfl (D.compH (D.idV (C.id a)) (Γ.plus f))) (Γ.plus f) := by
    rw [← D.idH_idV]
    exact idH_compH_heq D (Γ.plus f)
  have hbot : HEq (D.compH (Γ.minus (C.id a)) (D.idV f)) (D.idV f) := by
    rw [Γ.minus_id, D.idV_compH]
    exact idV_heq D (C.id_comp f)
  have hV := compV_heq D (C.comp_id _) (C.id_comp f) (C.id_comp f) rfl rfl rfl rfl htop hbot
  exact HEq.trans hV (compV_idV_heq D (Γ.plus f))

private lemma connToThin_minus {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    (connToThin Γ).thin (rfl : C.comp f (C.id b) = C.comp f (C.id b)) = Γ.minus f := by
  apply eq_of_heq
  refine HEq.trans (connThinSq_heq Γ _) ?_
  have htop : HEq (castSqCore rfl rfl rfl rfl (D.compH (D.idV f) (Γ.plus (C.id b)))) (D.idV f) := by
    rw [Γ.plus_id, D.idV_compH]
    exact idV_heq D (C.comp_id f)
  have hbot : HEq (D.compH (Γ.minus f) (D.idV (C.id b))) (Γ.minus f) := by
    rw [← D.idH_idV]
    exact compH_idH_heq D (Γ.minus f)
  have hV := compV_heq D (C.comp_id f) (C.comp_id f) (C.id_comp _) rfl rfl rfl rfl htop hbot
  exact HEq.trans hV (idV_compV_heq D (Γ.minus f))

private def connEquivThin {C : SmallCat} (D : EdgeSymDoubleCat C) :
    ConnectionPair D ≃ ThinStructure D where
  toFun := connToThin
  invFun := thinToConn
  left_inv Γ := by
    cases Γ with | mk plus minus hp hm hpc hmc hcH hcV =>
    dsimp only [thinToConn]
    have h1 : (fun {a b} f => (connToThin ⟨plus, minus, hp, hm, hpc, hmc, hcH, hcV⟩).thin
        (rfl : C.comp (C.id a) f = C.comp (C.id a) f)) = @plus := by
      funext a b f; exact connToThin_plus _ f
    have h2 : (fun {a b} f => (connToThin ⟨plus, minus, hp, hm, hpc, hmc, hcH, hcV⟩).thin
        (rfl : C.comp f (C.id b) = C.comp f (C.id b))) = @minus := by
      funext a b f; exact connToThin_minus _ f
    congr
  right_inv Θ := by
    cases Θ with | mk thin hV hH hcH hcV =>
    dsimp only [connToThin, thinToConn]
    congr
    funext a b c d t bt l r h
    dsimp only [connThinSq]
    rw [← hV t, ← hV bt, hcH, hcH,
        thin_castSqCore ⟨thin, hV, hH, hcH, hcV⟩ rfl h rfl rfl _ (by rw [C.comp_id, C.id_comp, h]),
        hcV,
        thin_castSqCore ⟨thin, hV, hH, hcH, hcV⟩ (C.comp_id t) (C.id_comp bt) (C.id_comp l) (C.comp_id r) _ h]

-- ============================================================================
-- Section 2: Part (2) — Generated Double Subcategory = Thin Squares
-- ============================================================================

private lemma generatedByConn_castSqCore {C : SmallCat} {D : EdgeSymDoubleCat C}
    (Γ : ConnectionPair D) {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d}
    {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    {α : D.Sq t₁ b₁ l₁ r₁} (hα : GeneratedByConn D Γ α) :
    GeneratedByConn D Γ (castSqCore ht hb hl hr α) := by
  subst ht; subst hb; subst hl; subst hr; exact hα

private lemma part2 {C : SmallCat} (D : EdgeSymDoubleCat C) (Γ : ConnectionPair D) :
    ∃ Θ : ThinStructure D,
      (∀ {a b} (f : C.Hom a b),
        Θ.thin (rfl : C.comp (C.id a) f = C.comp (C.id a) f) = Γ.plus f) ∧
      (∀ {a b} (f : C.Hom a b),
        Θ.thin (rfl : C.comp f (C.id b) = C.comp f (C.id b)) = Γ.minus f) ∧
      (∀ {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d}
         {l : C.Hom a c} {r : C.Hom b d} (α : D.Sq t bt l r),
        GeneratedByConn D Γ α ↔ ∃ h : C.comp t r = C.comp l bt, α = Θ.thin h) := by
  let Θ := connToThin Γ
  refine ⟨Θ, fun f => connToThin_plus Γ f, fun f => connToThin_minus Γ f, ?_⟩
  intro a b c d t bt l r α
  constructor
  · intro hgen
    induction hgen with
    | idV f => exact ⟨by rw [C.comp_id, C.id_comp], (Θ.thin_idV f).symm⟩
    | idH u => exact ⟨by rw [C.id_comp, C.comp_id], (Θ.thin_idH u).symm⟩
    | plus f => exact ⟨rfl, (connToThin_plus Γ f).symm⟩
    | minus f => exact ⟨rfl, (connToThin_minus Γ f).symm⟩
    | compH _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, rfl⟩; rcases ih₂ with ⟨h₂, rfl⟩
      exact ⟨by rw [C.comp_assoc, h₂, ← C.comp_assoc, h₁, C.comp_assoc], Θ.thin_compH h₁ h₂⟩
    | compV _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, rfl⟩; rcases ih₂ with ⟨h₂, rfl⟩
      exact ⟨by rw [← C.comp_assoc, h₁, C.comp_assoc, h₂, ← C.comp_assoc], Θ.thin_compV h₁ h₂⟩
  · rintro ⟨h, rfl⟩
    dsimp only [Θ, connToThin, connThinSq]
    exact generatedByConn_castSqCore Γ _ _ _ _
      (GeneratedByConn.compV
        (generatedByConn_castSqCore Γ rfl h rfl rfl
          (GeneratedByConn.compH (GeneratedByConn.idV _) (GeneratedByConn.plus _)))
        (GeneratedByConn.compH (GeneratedByConn.minus _) (GeneratedByConn.idV _)))

-- ============================================================================
-- Section 3: Part (3a) & (3b) — Adjunction π ⊣ ℚ and Uniqueness
-- ============================================================================

private def evalCommSqPath (C : SmallCat) :
    {a b : (commSqDoubleCat C).Obj} → DblPath (commSqDoubleCat C) a b → C.Hom a b
  | _, _, .nil a => C.id a
  | _, _, .consH f p => C.comp f (evalCommSqPath C p)
  | _, _, .consV u p => C.comp u (evalCommSqPath C p)

private lemma evalCommSqPath_append (C : SmallCat) {a b c : (commSqDoubleCat C).Obj}
    (p : DblPath (commSqDoubleCat C) a b) (q : DblPath (commSqDoubleCat C) b c) :
    evalCommSqPath C (p.append q) = C.comp (evalCommSqPath C p) (evalCommSqPath C q) := by
  induction p with
  | nil _ => exact (C.id_comp _).symm
  | consH f p ih =>
    dsimp only [DblPath.append, evalCommSqPath]
    exact (congrArg (C.comp f) (ih q)).trans (C.comp_assoc f _ _).symm
  | consV u p ih =>
    dsimp only [DblPath.append, evalCommSqPath]
    exact (congrArg (C.comp u) (ih q)).trans (C.comp_assoc u _ _).symm

private def piCounit (C : SmallCat) : CatFunctor (piCat (commSqDoubleCat C)) C where
  obj a := a
  map := Quot.lift (evalCommSqPath C) (by
    intro p q h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | append_congr _ _ ih₁ ih₂ => rw [evalCommSqPath_append, evalCommSqPath_append, ih₁, ih₂]
    | hid_nil a => dsimp only [evalCommSqPath, commSqDoubleCat]; exact C.id_comp (C.id a)
    | vid_nil a => dsimp only [evalCommSqPath, commSqDoubleCat]; exact C.id_comp (C.id a)
    | hcomp_step f g =>
      dsimp only [evalCommSqPath, commSqDoubleCat]
      erw [C.comp_id, C.comp_id]
    | vcomp_step u v =>
      dsimp only [evalCommSqPath, commSqDoubleCat]
      erw [C.comp_id, C.comp_id]
    | sq_comm α =>
      dsimp only [evalCommSqPath, commSqDoubleCat]
      erw [C.comp_id, C.comp_id]
      exact α.down)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun p => Quot.inductionOn g fun q =>
    evalCommSqPath_append C p q

private lemma catFunctor_ext {A B : SmallCat} {F G : CatFunctor A B}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G; dsimp at hobj hmap; subst hobj
  congr; funext a b f; exact eq_of_heq (hmap f)

private lemma doubleFunctor_ext {A B : DoubleCat} {F G : DoubleFunctor A B}
    (hobj : F.obj = G.obj)
    (hH : ∀ {a b} (f : A.HHom a b), HEq (F.mapH f) (G.mapH f))
    (hV : ∀ {a b} (u : A.VHom a b), HEq (F.mapV u) (G.mapV u))
    (hSq : ∀ {a b c d} {t : A.HHom a b} {bt : A.HHom c d} {l : A.VHom a c} {r : A.VHom b d}
      (α : A.Sq t bt l r), HEq (F.mapSq α) (G.mapSq α)) : F = G := by
  cases F with | mk obj₁ mapH₁ _ _ mapV₁ _ _ mapSq₁ _ _ _ _ =>
  cases G with | mk obj₂ mapH₂ _ _ mapV₂ _ _ mapSq₂ _ _ _ _ =>
  dsimp at hobj hH hV hSq; subst hobj
  have hHeq : @mapH₁ = @mapH₂ := by
    funext a b f; exact eq_of_heq (hH f)
  have hVeq : @mapV₁ = @mapV₂ := by
    funext a b u; exact eq_of_heq (hV u)
  subst hHeq; subst hVeq
  congr
  funext a b c d t bt l r α
  exact eq_of_heq (hSq α)

private def piRightAdjointCommSq (C : SmallCat) :
    IsPiRightAdjointValue C (commSqDoubleCat C) where
  counit := piCounit C
  univ E G := by
    let F : DoubleFunctor E (commSqDoubleCat C) := {
      obj := G.obj
      mapH := fun f => G.map (Quot.mk _ (.consH f (.nil _)))
      mapH_id := fun a => by
        have h : Quot.mk (DblPathEq E) (.consH (E.hid a) (.nil a)) = (piCat E).id a :=
          Quot.sound (.hid_nil a)
        exact (congrArg G.map h).trans (G.map_id a)
      mapH_comp := fun {a b c} f g => by
        have h : Quot.mk (DblPathEq E) (.consH (E.hcomp f g) (.nil c)) =
            (piCat E).comp (Quot.mk _ (.consH f (.nil b))) (Quot.mk _ (.consH g (.nil c))) :=
          Quot.sound (.symm (.hcomp_step f g))
        exact (congrArg G.map h).trans (G.map_comp (Quot.mk _ (.consH f (.nil b))) (Quot.mk _ (.consH g (.nil c))))
      mapV := fun u => G.map (Quot.mk _ (.consV u (.nil _)))
      mapV_id := fun a => by
        have h : Quot.mk (DblPathEq E) (.consV (E.vid a) (.nil a)) = (piCat E).id a :=
          Quot.sound (.vid_nil a)
        exact (congrArg G.map h).trans (G.map_id a)
      mapV_comp := fun {a b c} u v => by
        have h : Quot.mk (DblPathEq E) (.consV (E.vcomp u v) (.nil c)) =
            (piCat E).comp (Quot.mk _ (.consV u (.nil b))) (Quot.mk _ (.consV v (.nil c))) :=
          Quot.sound (.symm (.vcomp_step u v))
        exact (congrArg G.map h).trans (G.map_comp (Quot.mk _ (.consV u (.nil b))) (Quot.mk _ (.consV v (.nil c))))
      mapSq := fun {a b c d t bt l r} α => ⟨by
        have h : (piCat E).comp (Quot.mk _ (.consH t (.nil b))) (Quot.mk _ (.consV r (.nil d))) =
            (piCat E).comp (Quot.mk _ (.consV l (.nil c))) (Quot.mk _ (.consH bt (.nil d))) :=
          Quot.sound (.sq_comm α)
        exact (G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_comp _ _))⟩
      mapSq_idV := fun _ => by dsimp only [commSqDoubleCat]
      mapSq_idH := fun _ => by dsimp only [commSqDoubleCat]
      mapSq_compH := fun _ _ => by dsimp only [commSqDoubleCat]
      mapSq_compV := fun _ _ => by dsimp only [commSqDoubleCat]
    }
    refine ⟨F, ?_, ?_⟩
    · refine catFunctor_ext rfl ?_
      intro a b q
      induction q using Quot.ind with
      | _ p =>
      apply heq_of_eq
      dsimp only [CatFunctor.comp, piMap, piCounit]
      induction p with
      | nil a => exact (G.map_id a).symm
      | consH f p ih =>
        dsimp only [piMapPath, evalCommSqPath]
        rw [ih]
        exact (G.map_comp (Quot.mk (DblPathEq E) (.consH f (.nil _))) (Quot.mk (DblPathEq E) p)).symm
      | consV u p ih =>
        dsimp only [piMapPath, evalCommSqPath]
        rw [ih]
        exact (G.map_comp (Quot.mk (DblPathEq E) (.consV u (.nil _))) (Quot.mk (DblPathEq E) p)).symm
    · intro F' hF'
      have hobj : F'.obj = G.obj := congrArg CatFunctor.obj hF'
      have hmap : ∀ {a b : E.Obj} (q : (piCat E).Hom a b),
          HEq ((CatFunctor.comp (piMap F') (piCounit C)).map q) (G.map q) := by
        intro a b q
        generalize hM : CatFunctor.comp (piMap F') (piCounit C) = M
        rw [hM] at hF'; subst hF'; rfl
      apply doubleFunctor_ext hobj
      · intro a b f
        have h1 := hmap (Quot.mk _ (.consH f (.nil b)))
        dsimp only [CatFunctor.comp, piMap, piCounit, piMapPath, evalCommSqPath] at h1
        exact HEq.trans (heq_of_eq (C.comp_id (F'.mapH f)).symm) h1
      · intro a b u
        have h1 := hmap (Quot.mk _ (.consV u (.nil b)))
        dsimp only [CatFunctor.comp, piMap, piCounit, piMapPath, evalCommSqPath] at h1
        exact HEq.trans (heq_of_eq (C.comp_id (F'.mapV u)).symm) h1
      · intro a b c d t bt l r α
        -- In commSqDoubleCat C, Sq is a Subsingleton!
        have hsub : ∀ {a' b' c' d' : C.Obj} {t' : C.Hom a' b'} {bt' : C.Hom c' d'}
            {l' : C.Hom a' c'} {r' : C.Hom b' d'}
            (ha : F'.obj a = a') (hb : F'.obj b = b') (hc : F'.obj c = c') (hd : F'.obj d = d')
            (ht : HEq (F'.mapH t) t') (hbt : HEq (F'.mapH bt) bt')
            (hl : HEq (F'.mapV l) l') (hr : HEq (F'.mapV r) r')
            (x : (commSqDoubleCat C).Sq (F'.mapH t) (F'.mapH bt) (F'.mapV l) (F'.mapV r))
            (y : (commSqDoubleCat C).Sq t' bt' l' r'), HEq x y := by
          intro a' b' c' d' t' bt' l' r' ha hb hc hd ht hbt hl hr x y
          subst ha; subst hb; subst hc; subst hd
          cases eq_of_heq ht; cases eq_of_heq hbt; cases eq_of_heq hl; cases eq_of_heq hr
          cases x; cases y; rfl
        refine hsub (congrFun hobj a) (congrFun hobj b) (congrFun hobj c) (congrFun hobj d) ?_ ?_ ?_ ?_ _ _
        · have h1 := hmap (Quot.mk _ (.consH t (.nil b)))
          dsimp only [CatFunctor.comp, piMap, piCounit, piMapPath, evalCommSqPath] at h1
          exact HEq.trans (heq_of_eq (C.comp_id (F'.mapH t)).symm) h1
        · have h1 := hmap (Quot.mk _ (.consH bt (.nil d)))
          dsimp only [CatFunctor.comp, piMap, piCounit, piMapPath, evalCommSqPath] at h1
          exact HEq.trans (heq_of_eq (C.comp_id (F'.mapH bt)).symm) h1
        · have h1 := hmap (Quot.mk _ (.consV l (.nil c)))
          dsimp only [CatFunctor.comp, piMap, piCounit, piMapPath, evalCommSqPath] at h1
          exact HEq.trans (heq_of_eq (C.comp_id (F'.mapV l)).symm) h1
        · have h1 := hmap (Quot.mk _ (.consV r (.nil d)))
          dsimp only [CatFunctor.comp, piMap, piCounit, piMapPath, evalCommSqPath] at h1
          exact HEq.trans (heq_of_eq (C.comp_id (F'.mapV r)).symm) h1

private lemma piMap_id (E : DoubleCat) : piMap (DoubleFunctor.id E) = {
    obj := fun a => a, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl } := by
  refine catFunctor_ext rfl ?_
  intro a b q
  induction q using Quot.ind with
  | _ p =>
  apply heq_of_eq
  dsimp only [piMap]
  apply congrArg (Quot.mk _)
  induction p with
  | nil _ => rfl
  | consH f p ih => exact congrArg (DblPath.consH f) ih
  | consV u p ih => exact congrArg (DblPath.consV u) ih

private lemma piMap_comp {A B C : DoubleCat} (F : DoubleFunctor A B) (G : DoubleFunctor B C) :
    piMap (DoubleFunctor.comp F G) = CatFunctor.comp (piMap F) (piMap G) := by
  refine catFunctor_ext rfl ?_
  intro a b q
  induction q using Quot.ind with
  | _ p =>
  apply heq_of_eq
  dsimp only [CatFunctor.comp, piMap]
  apply congrArg (Quot.mk _)
  induction p with
  | nil _ => rfl
  | consH f p ih => exact congrArg (DblPath.consH (G.mapH (F.mapH f))) ih
  | consV u p ih => exact congrArg (DblPath.consV (G.mapV (F.mapV u))) ih

private lemma catFunctor_comp_assoc {A B C D : SmallCat}
    (F : CatFunctor A B) (G : CatFunctor B C) (H : CatFunctor C D) :
    CatFunctor.comp (CatFunctor.comp F G) H = CatFunctor.comp F (CatFunctor.comp G H) :=
  catFunctor_ext rfl (fun _ => HEq.rfl)

private lemma piRightAdjoint_unique (C : SmallCat) (X : DoubleCat)
    (hX : IsPiRightAdjointValue C X) : Nonempty (DoubleIso X (commSqDoubleCat C)) := by
  let hQ := piRightAdjointCommSq C
  rcases hQ.univ X hX.counit with ⟨toFun, hto, hto_uniq⟩
  rcases hX.univ (commSqDoubleCat C) hQ.counit with ⟨invFun, hinv, hinv_uniq⟩
  have hcomp_id_X : CatFunctor.comp (piMap (DoubleFunctor.id X)) hX.counit = hX.counit := by
    rw [piMap_id]; exact catFunctor_ext rfl (fun _ => HEq.rfl)
  have hcomp_id_Q : CatFunctor.comp (piMap (DoubleFunctor.id (commSqDoubleCat C))) hQ.counit = hQ.counit := by
    rw [piMap_id]; exact catFunctor_ext rfl (fun _ => HEq.rfl)
  have hleft : DoubleFunctor.comp toFun invFun = DoubleFunctor.id X := by
    rcases hX.univ X hX.counit with ⟨u, _, hu⟩
    have h1 : DoubleFunctor.comp toFun invFun = u := hu _ (by
      dsimp only; rw [piMap_comp, catFunctor_comp_assoc, hinv, hto])
    have h2 : DoubleFunctor.id X = u := hu _ hcomp_id_X
    exact h1.trans h2.symm
  have hright : DoubleFunctor.comp invFun toFun = DoubleFunctor.id (commSqDoubleCat C) := by
    rcases hQ.univ (commSqDoubleCat C) hQ.counit with ⟨u, _, hu⟩
    have h1 : DoubleFunctor.comp invFun toFun = u := hu _ (by
      dsimp only; rw [piMap_comp, catFunctor_comp_assoc, hto, hinv])
    have h2 : DoubleFunctor.id (commSqDoubleCat C) = u := hu _ hcomp_id_Q
    exact h1.trans h2.symm
  exact ⟨⟨toFun, invFun, hleft, hright⟩⟩

-- ============================================================================
-- Section 4 & 5: Concrete Positive and Negative Witnesses
-- ============================================================================

private def quintetConn : ConnectionPair quintetBool where
  plus _ := (⟨rfl⟩, false)
  minus _ := (⟨rfl⟩, false)
  plus_id _ := rfl
  minus_id _ := rfl
  plus_comp f g := by cases f <;> cases g <;> rfl
  minus_comp f g := by cases f <;> cases g <;> rfl
  cancelH f := by cases f <;> rfl
  cancelV f := by cases f <;> rfl

private lemma quintet_gen_false {a b c d : boolXorCat.Obj}
    {t : boolXorCat.Hom a b} {bt : boolXorCat.Hom c d}
    {l : boolXorCat.Hom a c} {r : boolXorCat.Hom b d}
    (α : quintetBool.Sq t bt l r) (h : GeneratedByConn quintetBool quintetConn α) :
    α.2 = false := by
  induction h with
  | idV _ => rfl
  | idH _ => rfl
  | plus _ => rfl
  | minus _ => rfl
  | compH _ _ ih₁ ih₂ =>
    dsimp only [quintetBool]
    rw [ih₁, ih₂]; rfl
  | compV _ _ ih₁ ih₂ =>
    dsimp only [quintetBool]
    rw [ih₁, ih₂]; rfl

private lemma part4 :
    ∃ (Γ : ConnectionPair quintetBool)
      (α : quintetBool.Sq (a := ()) (b := ()) (c := ()) (d := ()) true true false false),
      ¬ GeneratedByConn quintetBool Γ α := by
  refine ⟨quintetConn, (⟨rfl⟩, true), fun h => ?_⟩
  have hf := quintet_gen_false _ h
  exact Bool.noConfusion hf

private lemma part5 : IsEmpty (ConnectionPair noConnDoubleCat) := by
  refine ⟨fun Γ => ?_⟩
  have h := (Γ.plus (a := false) (b := true) ⟨Or.inl rfl⟩).down
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Bool.noConfusion h2

end OMA_mo_44707

theorem OMA.solution : type_of% @OMA.S_mo_44707.main := by
  exact ⟨fun D => ⟨OMA_mo_44707.connEquivThin D⟩,
         fun D Γ => OMA_mo_44707.part2 D Γ,
         fun C => ⟨OMA_mo_44707.piRightAdjointCommSq C⟩,
         fun C X hX => OMA_mo_44707.piRightAdjoint_unique C X hX,
         OMA_mo_44707.part4,
         OMA_mo_44707.part5⟩
