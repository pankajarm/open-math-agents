import OMAStatements.S_mo_281899

namespace OMA.S_mo_281899

private lemma leVal_trans {a b c : Option Int} (hab : leVal a b) (hbc : leVal b c) :
    leVal a c := by
  cases a <;> cases b <;> cases c <;> simp only [leVal] at *
  exact Int.le_trans hab hbc

private def affWeylAction : BuildingAction (Int × Bool) Int where
  one := (0, false)
  mul := affMul
  inv := affInv
  act := affAct
  mul_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases b <;> cases d <;> cases f <;> simp [affMul] <;> omega
  one_mul := by
    rintro ⟨a, b⟩
    cases b <;> simp [affMul]
  mul_left_inv := by
    rintro ⟨a, b⟩
    cases b <;> simp [affMul, affInv] <;> omega
  act_one := by
    intro x
    simp [affAct]
  act_mul := by
    rintro ⟨a, b⟩ ⟨c, d⟩ x
    cases b <;> cases d <;> simp [affMul, affAct] <;> omega

private lemma part1 :
    ((∀ (G1 B1 G2 B2 : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
        (f : G1 → G2) (fhat : B1 → B2),
      isEquivariantMap A1 A2 f fhat →
      (∀ x g, ptStab A1 x g → ptStab A2 (fhat x) (f g)) ∧
      (∀ (F : B1 → Prop) g, facetStab A1 F g →
        facetStab A2 (fun y => ∃ x, F x ∧ fhat x = y) (f g)) ∧
      (∀ (F1 F2 : B1 → Prop) g, (∀ x, F1 x → F2 x) → facetStab A1 F2 g → facetStab A1 F1 g)) ∧
      (∀ (G1 B1 G2 B2 G3 B3 : Type)
        (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2) (A3 : BuildingAction G3 B3)
        (f1 : G1 → G2) (f2 : G2 → G3) (fhat1 : B1 → B2) (fhat2 : B2 → B3),
      isEquivariantMap A1 A2 f1 fhat1 →
      isEquivariantMap A2 A3 f2 fhat2 →
      isEquivariantMap A1 A3 (fun g => f2 (f1 g)) (fun x => fhat2 (fhat1 x))) ∧
      (∀ (G1 B1 G2 B2 K1 K2 : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
        (f : G1 → G2) (fhat : B1 → B2)
        (k1 : G1 → K1) (k2 : G2 → K2) (kOne1 : K1) (kOne2 : K2) (fbar : K1 → K2),
      isEquivariantMap A1 A2 f fhat →
      fbar kOne1 = kOne2 →
      (∀ g, k2 (f g) = fbar (k1 g)) →
      ∀ x g, parahoricSub A1 k1 kOne1 x g → parahoricSub A2 k2 kOne2 (fhat x) (f g))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G1 B1 G2 B2 A1 A2 f fhat heq
    refine ⟨?_, ?_, ?_⟩
    · intro x g hstab
      unfold ptStab at *
      rw [← heq g x, hstab]
    · intro F g hstab y ⟨x, hxF, hxy⟩
      subst hxy
      rw [← heq g x, hstab x hxF]
    · intro F1 F2 g hsub hstab x hx
      exact hstab x (hsub x hx)
  · intro G1 B1 G2 B2 G3 B3 A1 A2 A3 f1 f2 fhat1 fhat2 h1 h2 g x
    dsimp only
    rw [h1 g x, h2 (f1 g) (fhat1 x)]
  · intro G1 B1 G2 B2 K1 K2 A1 A2 f fhat k1 k2 kOne1 kOne2 fbar heq hbar1 hcomm x g ⟨hstab, hk⟩
    refine ⟨?_, ?_⟩
    · unfold ptStab at *
      rw [← heq g x, hstab]
    · rw [hcomm g, hk, hbar1]

private lemma part2 :
    ((∀ (U : Type) (V : ValuatedRootGroup U) (r : Int),
        mpSub V r V.zero ∧
        (∀ u v, mpSub V r u → mpSub V r v → mpSub V r (V.add u v)) ∧
        (∀ u, mpSub V r u → mpSub V r (V.neg u))) ∧
      (∀ (U : Type) (V : ValuatedRootGroup U) (r1 r2 : Int) (u : U),
        r1 ≤ r2 → mpSub V r2 u → mpSub V r1 u) ∧
      (∀ (U1 U2 : Type) (V1 : ValuatedRootGroup U1) (V2 : ValuatedRootGroup U2)
        (phi : U1 → U2) (r : Int) (u : U1),
        (∀ x, leVal (V1.val x) (V2.val (phi x))) →
        mpSub V1 r u → mpSub V2 r (phi u))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V r
    refine ⟨?_, ?_, ?_⟩
    · unfold mpSub
      rw [V.val_zero]
      trivial
    · intro u v hu hv
      exact V.val_add_ge r u v hu hv
    · intro u hu
      unfold mpSub at *
      rw [V.val_neg]
      exact hu
  · intro U V r1 r2 u hle hu
    exact leVal_trans (b := some r2) hle hu
  · intro U1 U2 V1 V2 phi r u hphi hu
    exact leVal_trans hu (hphi u)

private lemma part3 :
    (∃ (W : BuildingAction (Int × Bool) Int),
      W.one = (0, false) ∧
      W.mul = affMul ∧
      W.inv = affInv ∧
      W.act = affAct ∧
      (∀ p, ptStab W 0 p ↔ p = (0, false) ∨ p = (0, true)) ∧
      (∀ p, facetStab W (fun x => x = 0 ∨ x = 1) p ↔ p = (0, false)) ∧
      isGroupHom W (prodBuildingAction W W) (fun p => (p, p)) ∧
      isEquivariantMap W (prodBuildingAction W W) (fun p => (p, p)) (fun x => (x, x))) := by
  refine ⟨affWeylAction, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, b⟩
    cases b <;> simp [ptStab, affWeylAction, affAct] <;> omega
  · rintro ⟨t, b⟩
    constructor
    · intro h
      have h0 := h 0 (Or.inl rfl)
      have h1 := h 1 (Or.inr rfl)
      cases b <;> simp [affWeylAction, affAct] at h0 h1 ⊢ <;> omega
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      intro x hx
      rcases hx with rfl | rfl <;> simp [affWeylAction, affAct]
  · refine ⟨rfl, ?_, ?_⟩
    · intro g h; rfl
    · intro g; rfl
  · intro g x; rfl

private lemma part4 :
    (∀ (G1 B1 G2 B2 T : Type) (A1 : BuildingAction G1 B1) (A2 : BuildingAction G2 B2)
        (f : G1 → G2) (fhat : B1 → B2) (c : T),
      isEquivariantMap A1 A2 f fhat →
      isEquivariantMap A1 (enlargedAction A2) f (fun x => (fhat x, c)) ∧
      ∀ y h, ptStab (enlargedAction A2) (y, c) h ↔ ptStab A2 y h) := by
  intro G1 B1 G2 B2 T A1 A2 f fhat c heq
  refine ⟨?_, ?_⟩
  · intro g x
    simp only [enlargedAction, heq g x]
  · intro y h
    simp only [ptStab, enlargedAction, Prod.mk.injEq, and_true]

end OMA.S_mo_281899

theorem OMA.solution : type_of% @OMA.S_mo_281899.main :=
  ⟨OMA.S_mo_281899.part1,
   OMA.S_mo_281899.part2,
   OMA.S_mo_281899.part3,
   OMA.S_mo_281899.part4⟩
