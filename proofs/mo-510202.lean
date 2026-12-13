import OMAStatements.S_mo_510202
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_510202
namespace OMA.S_mo_510202.Pf

theorem catAx {Ob : Type} {Hom : Ob → Ob → Type}
    {cid : ∀ x : Ob, Hom x x}
    {ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z}
    (hC : IsCategory Hom cid ccomp) :
    (∀ {x y : Ob} (f : Hom x y), ccomp (cid y) f = f) ∧
    (∀ {x y : Ob} (f : Hom x y), ccomp f (cid x) = f) ∧
    (∀ {w x y z : Ob} (h : Hom y z) (g : Hom x y) (f : Hom w x),
      ccomp (ccomp h g) f = ccomp h (ccomp g f)) :=
  ⟨fun f => hC.1 f, fun f => hC.2.1 f, fun h g f => hC.2.2 h g f⟩

theorem part1 : ∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u : Ob),
      IsCategory Hom cid ccomp →
      (∀ a b : Hom u u, ccomp a b = ccomp b a) →
      (∀ c : Ob, IsEndModule Hom cid ccomp u (homAct Hom ccomp u c)) ∧
      (∀ {c1 c2 : Ob} (f : Hom c1 c2),
        IsEndModHom (homAct Hom ccomp u c1) (homAct Hom ccomp u c2)
          (fun h => ccomp f h)) ∧
      (∀ {M : Type} (actM : Hom u u → M → M),
        IsEndModule Hom cid ccomp u actM →
        (∀ m : M, IsEndModHom (fun a b => ccomp a b) actM (fun a => actM a m)) ∧
        (∀ φ : Hom u u → M,
          IsEndModHom (fun a b => ccomp a b) actM φ →
          (∀ a : Hom u u, actM a (φ (cid u)) = φ a) ∧
          (∀ a : Hom u u, φ (rightMul Hom ccomp u a (cid u)) = actM a (φ (cid u))))) := by
  intro Ob Hom cid ccomp u hC hcomm
  obtain ⟨hl, hr, ha⟩ := catAx hC
  refine ⟨fun c => ⟨fun m => hr m, fun a b m => ?_⟩, fun f a h => ?_, fun actM hM => ⟨?_, ?_⟩⟩
  · show ccomp m (ccomp a b) = ccomp (ccomp m b) a
    rw [ha, hcomm]
  · show ccomp f (ccomp h a) = ccomp (ccomp f h) a
    rw [ha]
  · intro m a b
    exact hM.2 a b m
  · intro φ hφ
    have k : ∀ a, actM a (φ (cid u)) = φ a := by
      intro a
      rw [← hφ a (cid u)]
      exact congrArg φ (hr a)
    refine ⟨k, fun a => ?_⟩
    show φ (ccomp (cid u) a) = _
    rw [hl, k]

theorem part2 : ∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u c : Ob) {Gc : Type} (actG : Hom u u → Gc → Gc)
      (toHom : { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } → Hom u c)
      (ofHom : Hom u c → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ }),
      IsCategory Hom cid ccomp →
      IsEndModule Hom cid ccomp u actG →
      IsRightAdjointAt Hom ccomp u c actG toHom ofHom →
      ∃ (psi : Gc → Hom u c) (psiInv : Hom u c → Gc),
        (∀ g : Gc, psiInv (psi g) = g) ∧
        (∀ h : Hom u c, psi (psiInv h) = h) ∧
        IsEndModHom actG (homAct Hom ccomp u c) psi ∧
        IsEndModHom (homAct Hom ccomp u c) actG psiInv := by
  intro Ob Hom cid ccomp u c Gc actG toHom ofHom hC hM hA
  obtain ⟨hl, hr, ha⟩ := catAx hC
  obtain ⟨A1, A2, A3⟩ := hA
  let phiOf : Gc → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } :=
    fun g => ⟨fun a => actG a g, fun a b => hM.2 a b g⟩
  let psi : Gc → Hom u c := fun g => toHom (phiOf g)
  let psiInv : Hom u c → Gc := fun h => (ofHom h).1 (cid u)
  have e1 : ∀ g, psiInv (psi g) = g := by
    intro g
    show (ofHom (toHom (phiOf g))).1 (cid u) = g
    rw [A1]
    exact hM.1 g
  have e2 : ∀ h, psi (psiInv h) = h := by
    intro h
    have : phiOf (psiInv h) = ofHom h := by
      apply Subtype.ext
      funext a
      show actG a ((ofHom h).1 (cid u)) = (ofHom h).1 a
      rw [← (ofHom h).2 a (cid u)]
      show (ofHom h).1 (ccomp a (cid u)) = _
      rw [hr]
    show toHom (phiOf (psiInv h)) = h
    rw [this, A2]
  have e3 : IsEndModHom actG (homAct Hom ccomp u c) psi := by
    intro a g
    show toHom (phiOf (actG a g)) = ccomp (toHom (phiOf g)) a
    have hφa : IsEndModHom (fun r x => ccomp r x) actG
        (fun x => (phiOf g).1 (rightMul Hom ccomp u a x)) := by
      intro r x
      show actG (ccomp (ccomp r x) a) g = actG r (actG (ccomp x a) g)
      rw [ha, hM.2]
    refine Eq.trans (congrArg toHom ?_) (A3 (phiOf g) a hφa)
    apply Subtype.ext
    funext x
    show actG x (actG a g) = actG (ccomp x a) g
    rw [hM.2]
  refine ⟨psi, psiInv, e1, e2, e3, fun a h => ?_⟩
  have := e3 a (psiInv h)
  rw [e2] at this
  rw [← this, e1]

theorem part3a : ∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u c : Ob) {G1 G2 : Type}
      (act1 : Hom u u → G1 → G1) (act2 : Hom u u → G2 → G2)
      (to1 : { φ : Hom u u → G1 // IsEndModHom (fun a b => ccomp a b) act1 φ } → Hom u c)
      (of1 : Hom u c → { φ : Hom u u → G1 // IsEndModHom (fun a b => ccomp a b) act1 φ })
      (to2 : { φ : Hom u u → G2 // IsEndModHom (fun a b => ccomp a b) act2 φ } → Hom u c)
      (of2 : Hom u c → { φ : Hom u u → G2 // IsEndModHom (fun a b => ccomp a b) act2 φ }),
      IsCategory Hom cid ccomp →
      IsEndModule Hom cid ccomp u act1 →
      IsEndModule Hom cid ccomp u act2 →
      IsRightAdjointAt Hom ccomp u c act1 to1 of1 →
      IsRightAdjointAt Hom ccomp u c act2 to2 of2 →
      ∃ (iso : G1 → G2) (isoInv : G2 → G1),
        (∀ g : G1, isoInv (iso g) = g) ∧
        (∀ g : G2, iso (isoInv g) = g) ∧
        IsEndModHom act1 act2 iso ∧
        IsEndModHom act2 act1 isoInv := by
  intro Ob Hom cid ccomp u c G1 G2 act1 act2 to1 of1 to2 of2 hC hM1 hM2 hA1 hA2
  obtain ⟨p1, q1, a1, b1, c1, d1⟩ := part2 Hom cid ccomp u c act1 to1 of1 hC hM1 hA1
  obtain ⟨p2, q2, a2, b2, c2, d2⟩ := part2 Hom cid ccomp u c act2 to2 of2 hC hM2 hA2
  refine ⟨fun g => q2 (p1 g), fun g => q1 (p2 g), fun g => ?_, fun g => ?_,
    fun a g => ?_, fun a g => ?_⟩
  · show q1 (p2 (q2 (p1 g))) = g
    rw [b2, a1]
  · show q2 (p1 (q1 (p2 g))) = g
    rw [b1, a2]
  · show q2 (p1 (act1 a g)) = act2 a (q2 (p1 g))
    rw [c1, d2]
  · show q1 (p2 (act2 a g)) = act1 a (q1 (p2 g))
    rw [c2, d1]

theorem part3b : ∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (x1 x2 : Ob)
      (e : ∀ c : Ob, Hom x1 c → Hom x2 c)
      (eInv : ∀ c : Ob, Hom x2 c → Hom x1 c),
      IsCategory Hom cid ccomp →
      (∀ (c : Ob) (h : Hom x1 c), eInv c (e c h) = h) →
      (∀ (c : Ob) (h : Hom x2 c), e c (eInv c h) = h) →
      (∀ {c1 c2 : Ob} (f : Hom c1 c2) (h : Hom x1 c1), e c2 (ccomp f h) = ccomp f (e c1 h)) →
      (∀ {c1 c2 : Ob} (f : Hom c1 c2) (h : Hom x2 c1), eInv c2 (ccomp f h) = ccomp f (eInv c1 h)) →
      ∃ (iso : Hom x1 x2) (isoInv : Hom x2 x1),
        ccomp isoInv iso = cid x1 ∧ ccomp iso isoInv = cid x2 := by
  intro Ob Hom cid ccomp x1 x2 e eInv hC h1 h2 n1 n2
  obtain ⟨hl, hr, ha⟩ := catAx hC
  refine ⟨eInv x2 (cid x2), e x1 (cid x1), ?_, ?_⟩
  · rw [← n2, hr, h1]
  · rw [← n1, hr, h2]

theorem part4 : ∀ {Ob : Type} (Hom : Ob → Ob → Type)
      (cid : ∀ x : Ob, Hom x x)
      (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
      (u : Ob),
      IsCategory Hom cid ccomp →
      (∀ a b : Hom u u, ccomp a b = ccomp b a) →
      (∀ (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x),
        IsPresheaf Hom cid ccomp P Pmap →
        IsEndModule Hom cid ccomp u (fun a s => Pmap a s)) ∧
      (∀ c0 : Ob,
        IsPresheaf Hom cid ccomp (fun x => Hom x c0) (fun f h => ccomp h f) ∧
        ∀ (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x)
          (eta : ∀ x : Ob, Hom x c0 → P x),
          (∀ {x y : Ob} (f : Hom x y) (h : Hom y c0), eta x (ccomp h f) = Pmap f (eta y h)) →
          IsEndModHom (homAct Hom ccomp u c0) (fun a s => Pmap a s) (eta u)) := by
  intro Ob Hom cid ccomp u hC hcomm
  obtain ⟨hl, hr, ha⟩ := catAx hC
  refine ⟨fun P Pmap hP => ⟨fun s => hP.1 u s, fun a b s => ?_⟩, fun c0 => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · show Pmap (ccomp a b) s = Pmap a (Pmap b s)
    rw [hcomm]
    exact hP.2 b a s
  · intro x s
    exact hr s
  · intro x y z g f s
    exact (ha s g f).symm
  · intro P Pmap eta hn a h
    exact hn a h

end OMA.S_mo_510202.Pf

theorem OMA.solution : type_of% @OMA.S_mo_510202.main :=
  ⟨OMA.S_mo_510202.Pf.part1, OMA.S_mo_510202.Pf.part2, OMA.S_mo_510202.Pf.part3a,
    OMA.S_mo_510202.Pf.part3b, OMA.S_mo_510202.Pf.part4⟩
