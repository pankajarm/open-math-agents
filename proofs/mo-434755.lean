import OMAStatements.S_mo_434755

namespace OMA.S_mo_434755.Sol2

open CategoryTheory CategoryTheory.Limits Opposite

theorem hc {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X Y Z : St} (a : X ⟶ Y) (b : Y ⟶ Z) (x : H.obj (op Z)) :
    (H.map (a ≫ b).op).hom x = (H.map a.op).hom ((H.map b.op).hom x) := by
  rw [op_comp, Functor.map_comp]
  rfl

theorem hid {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X : St} (x : H.obj (op X)) : (H.map (𝟙 X).op).hom x = x := by
  rw [op_id, H.map_id]
  rfl

theorem surjI {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X Y : St} (a : X ⟶ Y) [IsIso a] (y : H.obj (op X)) :
    ∃ z, (H.map a.op).hom z = y :=
  ⟨(H.map (inv a).op).hom y, by rw [← hc, IsIso.hom_inv_id, hid]⟩

theorem injI {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X Y : St} (a : X ⟶ Y) [IsIso a] (y z : H.obj (op Y))
    (h : (H.map a.op).hom y = (H.map a.op).hom z) : y = z := by
  have := congrArg (H.map (inv a).op).hom h
  rwa [← hc, ← hc, IsIso.inv_hom_id, hid, hid] at this

theorem surj {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X Y Z : St} (a : X ⟶ Y) (b : Y ⟶ Z) [IsIso (a ≫ b)] (y : H.obj (op X)) :
    ∃ z, (H.map a.op).hom z = y := by
  obtain ⟨z, rfl⟩ := surjI H (a ≫ b) y
  exact ⟨_, (hc H a b z).symm⟩

theorem imc {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X Y Z : St} (a : X ⟶ Y) (b : Y ⟶ Z) (hb : ∀ y, ∃ z, (H.map b.op).hom z = y) :
    OMA.S_mo_434755.im H (a ≫ b) = OMA.S_mo_434755.im H a := by
  ext y; constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(H.map b.op).hom z, (hc H a b z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hb z
    exact ⟨w, hc H a b w⟩

theorem mapπ {St : Type*} [Category St] [HasZeroMorphisms St] {K : Type*} [DecidableEq K]
    (DC DE : K → St) [HasCoproduct DC] [HasCoproduct DE] (d : ∀ k, DC k ⟶ DE k) (k : K) :
    Limits.Sigma.map d ≫ Sigma.π DE k = Sigma.π DC k ≫ d k := by
  apply Sigma.hom_ext; intro j
  rw [Sigma.ι_map_assoc]
  by_cases h : j = k
  · subst h; simp
  · rw [Sigma.ι_π_of_ne _ h, Sigma.ι_π_of_ne_assoc _ h]; simp

end OMA.S_mo_434755.Sol2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_434755.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_434755.main := by
  intro Sp _ St _ _ L R adj F _ H K DC DE _ _ d C E i hC hE hnat isC isE
  classical
  rw [Adjunction.homEquiv_counit] at isC isE
  have h2 : OMA.S_mo_434755.im H (L.map (i ≫ hE)) = OMA.S_mo_434755.im H (L.map i) := by
    rw [L.map_comp]; exact imc H _ _ (fun y => surj H _ (adj.counit.app _) y)
  refine ⟨?_, h2, ?_⟩
  · rw [eq_top_iff]; intro y _
    obtain ⟨z, hz⟩ := surj H (L.map hE) (adj.counit.app _) y
    exact ⟨z, hz⟩
  intro k x
  rw [Adjunction.homEquiv_counit]
  have h3 : OMA.S_mo_434755.im H (L.map (i ≫ hE)) =
      OMA.S_mo_434755.im H ((L.map hC ≫ adj.counit.app _) ≫ Limits.Sigma.map d) := by
    rw [h2, ← imc H (L.map i) (L.map hE ≫ adj.counit.app _) (fun y => surjI H _ y),
      ← Category.assoc, ← L.map_comp, ← hnat, L.map_comp, Category.assoc,
      Category.assoc]
    congr 1
    congr 1
    exact adj.counit.naturality _
  rw [h3]
  unfold OMA.S_mo_434755.ext
  constructor
  · rintro ⟨w, hw⟩
    rw [hc, hc H _ (Sigma.π DC k)] at hw
    have hw' := injI H _ _ _ hw
    refine ⟨(H.map (Sigma.ι DE k).op).hom w, ?_⟩
    rw [← hc, ← Sigma.ι_map, hc, hw', ← hc, Sigma.ι_π_eq_id, hid]
  · rintro ⟨y, rfl⟩
    refine ⟨(H.map (Sigma.π DE k).op).hom y, ?_⟩
    rw [hc H _ (Limits.Sigma.map d), ← hc H (Limits.Sigma.map d), mapπ, ← hc]
    simp only [Category.assoc]
    rw [← hc]
    simp only [Category.assoc]
