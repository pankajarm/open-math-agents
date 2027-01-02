import OMAStatements.S_mo_499151_c2

open OMA.S_mo_499151_c2

namespace WallParity
variable {R A B : Type} [Ring R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B]

private lemma transport (e : A ≃ₗ[R] B) (hb : based R B) : based R A := by
  obtain ⟨I, hI, ⟨u⟩⟩ := hb
  exact ⟨I, hI, ⟨e.trans u⟩⟩

private lemma joinFree (a : based R A) (b : based R B) : based R (A × B) := by
  obtain ⟨I, hI, ⟨u⟩⟩ := a
  obtain ⟨J, hJ, ⟨v⟩⟩ := b
  exact ⟨I ⊕ J, inferInstance,
    ⟨(u.prodCongr v).trans (LinearEquiv.sumArrowLequivProdArrow I J R R).symm⟩⟩

private lemma joinProj (a : summand R A) (b : summand R B) : summand R (A × B) := by
  obtain ⟨U, _, _, hu⟩ := a
  obtain ⟨V, _, _, hv⟩ := b
  refine ⟨U × V, inferInstance, inferInstance, ?_⟩
  exact transport (LinearEquiv.prodProdProdComm R A B U V) (joinFree hu hv)

private lemma cancelProjective (h : reducedEq R A B) : stablyIso R A B := by
  obtain ⟨F,G,P,_,_,_,_,_,_,hf,hg,⟨Q,_,_,hp⟩,⟨e⟩⟩ := h
  refine ⟨F × (P × Q), G × (P × Q), inferInstance, inferInstance,
    inferInstance, inferInstance, joinFree hf hp, joinFree hg hp, ⟨?_⟩⟩
  exact (LinearEquiv.prodAssoc R A F (P × Q)).symm.trans <|
    (LinearEquiv.prodAssoc R (A × F) P Q).symm.trans <|
    (e.prodCongr (LinearEquiv.refl R Q)).trans <|
    (LinearEquiv.prodAssoc R (B × G) P Q).trans <|
    LinearEquiv.prodAssoc R B G (P × Q)

private lemma disk (b : summand R B) (h : stablyIso R A B) :
    freeAfterDisk R A B := by
  obtain ⟨F,G,_,_,_,_,hf,hg,⟨e⟩⟩ := h
  obtain ⟨Q,_,_,hq⟩ := b
  have ff : based R (B × (F × Q)) :=
    transport ((LinearEquiv.refl R B).prodCongr (LinearEquiv.prodComm R F Q) |>.trans
      (LinearEquiv.prodAssoc R B Q F).symm) (joinFree hq hf)
  refine ⟨F × Q, inferInstance, inferInstance,
    ⟨B, inferInstance, inferInstance, transport (LinearEquiv.prodComm R _ _) ff⟩, ?_, ff⟩
  apply transport _ (joinFree hq hg)
  exact (LinearEquiv.prodAssoc R A F Q).symm.trans <|
    (e.prodCongr (LinearEquiv.refl R Q)).trans <|
    (LinearEquiv.prodAssoc R B G Q).trans <|
    ((LinearEquiv.refl R B).prodCongr (LinearEquiv.prodComm R G Q)).trans <|
    (LinearEquiv.prodAssoc R B Q G).symm

private lemma fromDisk (h : freeAfterDisk R A B) : reducedEq R A B := by
  obtain ⟨P,_,_,hp,hf,hg⟩ := h
  refine ⟨B × P, A × P, P, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hg, hf, hp, ⟨?_⟩⟩
  have e : (A × (B × P)) ≃ₗ[R] (B × (A × P)) :=
    (LinearEquiv.prodAssoc R A B P).symm.trans <|
    ((LinearEquiv.prodComm R A B).prodCongr (LinearEquiv.refl R P)).trans <|
    LinearEquiv.prodAssoc R B A P
  exact e.prodCongr (LinearEquiv.refl R P)
end WallParity

open WallParity

theorem OMA.solution : type_of% @OMA.S_mo_499151_c2.main := by
  intro π _ S E O E' O' _ _ _ _ _ _ _ _ _ hO hE' _ L N
  have b : summand S N := joinProj hE' hO
  exact ⟨⟨cancelProjective, fun h => fromDisk (disk b h)⟩,
    ⟨fun h => disk b (cancelProjective h), fromDisk⟩⟩
