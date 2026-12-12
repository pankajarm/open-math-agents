import OMAStatements.S_mo_434779
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_434779.Pf

open OMA.S_mo_434779

/-- An additive commutative group structure from the concrete data. -/
def acg {A : Type} (G : AbGroupData A) (h : IsAbGroup G) : AddCommGroup A :=
  letI : Zero A := ⟨G.zero⟩
  letI : Add A := ⟨G.add⟩
  letI : Neg A := ⟨G.neg⟩
  { add_assoc := h.1
    zero_add := h.2.1
    add_zero := h.2.2.1
    add_comm := h.2.2.2.1
    neg_add_cancel := fun a => by
      show G.add (G.neg a) a = G.zero
      rw [h.2.2.2.1]
      exact h.2.2.2.2 a
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- The additive group data underlying a ring. -/
def ringGroup {R : Type} (Rg : RingData R) : AbGroupData R := ⟨Rg.zero, Rg.add, Rg.neg⟩

lemma ringGroup_isAbGroup {R : Type} (Rg : RingData R) (h : IsCommRing Rg) :
    IsAbGroup (ringGroup Rg) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- A commutative ring structure from the concrete data. -/
def crg {R : Type} (Rg : RingData R) (h : IsCommRing Rg) : CommRing R :=
  letI G : AddCommGroup R := acg (ringGroup Rg) (ringGroup_isAbGroup Rg h)
  { G with
    mul := Rg.mul
    one := Rg.one
    mul_assoc := h.2.2.2.2.2.1
    one_mul := h.2.2.2.2.2.2.1
    mul_one := fun a => by
      show Rg.mul a Rg.one = a
      rw [h.2.2.2.2.2.2.2.1]
      exact h.2.2.2.2.2.2.1 a
    mul_comm := h.2.2.2.2.2.2.2.1
    right_distrib := h.2.2.2.2.2.2.2.2
    left_distrib := fun a b c => by
      show Rg.mul a (Rg.add b c) = Rg.add (Rg.mul a b) (Rg.mul a c)
      rw [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.1 b,
        h.2.2.2.2.2.2.2.1 c]
    zero_mul := fun a => by
      have h1 : Rg.mul (Rg.add Rg.zero Rg.zero) a =
          Rg.add (Rg.mul Rg.zero a) (Rg.mul Rg.zero a) := h.2.2.2.2.2.2.2.2 _ _ _
      rw [h.2.1] at h1
      have h2 : (Rg.mul Rg.zero a : R) = Rg.mul Rg.zero a + Rg.mul Rg.zero a := h1
      exact (left_eq_add.mp h2 : _)
    mul_zero := fun a => by
      have h1 : Rg.mul (Rg.add Rg.zero Rg.zero) a =
          Rg.add (Rg.mul Rg.zero a) (Rg.mul Rg.zero a) := h.2.2.2.2.2.2.2.2 _ _ _
      rw [h.2.1] at h1
      have h2 : (Rg.mul Rg.zero a : R) = Rg.mul Rg.zero a + Rg.mul Rg.zero a := h1
      show Rg.mul a Rg.zero = Rg.zero
      rw [h.2.2.2.2.2.2.2.1]
      exact (left_eq_add.mp h2 : _) }

lemma part1 : ∀ {A B C AU BU CU : Type}
      (GA : AbGroupData A) (GB : AbGroupData B) (GC : AbGroupData C)
      (GAU : AbGroupData AU) (GBU : AbGroupData BU) (GCU : AbGroupData CU)
      (i : A → B) (p : B → C) (iU : AU → BU) (pU : BU → CU)
      (rA : A → AU) (rB : B → BU) (rC : C → CU),
      IsAbGroup GA → IsAbGroup GB → IsAbGroup GC →
      IsAbGroup GAU → IsAbGroup GBU → IsAbGroup GCU →
      IsGroupHom GA GB i → IsGroupHom GB GC p →
      IsGroupHom GAU GBU iU → IsGroupHom GBU GCU pU →
      IsGroupHom GA GAU rA → IsGroupHom GB GBU rB → IsGroupHom GC GCU rC →
      (∀ c : C, ∃ b : B, p b = c) →
      (∀ b : B, p b = GC.zero ↔ ∃ a : A, i a = b) →
      (∀ a1 a2 : AU, iU a1 = iU a2 → a1 = a2) →
      (∀ bU : BU, pU bU = GCU.zero ↔ ∃ aU : AU, iU aU = bU) →
      (∀ a : A, rB (i a) = iU (rA a)) →
      (∀ b : B, rC (p b) = pU (rB b)) →
      (∀ a1 a2 : A, rA a1 = rA a2 → a1 = a2) →
      (∀ aU : AU, ∃ a : A, rA a = aU) →
      (∀ c1 c2 : C, rC c1 = rC c2 → c1 = c2) →
      (∀ cU : CU, ∃ c : C, rC c = cU) →
      (∀ b1 b2 : B, rB b1 = rB b2 → b1 = b2) ∧ (∀ bU : BU, ∃ b : B, rB b = bU) := by
  intro A B C AU BU CU GA GB GC GAU GBU GCU i p iU pU rA rB rC hA hB hC hAU hBU hCU
    hi hp hiU hpU hrA hrB hrC psurj pex iUinj pUex comm1 comm2 rAinj rAsurj rCinj rCsurj
  letI := acg GA hA
  letI := acg GB hB
  letI := acg GC hC
  letI := acg GAU hAU
  letI := acg GBU hBU
  letI := acg GCU hCU
  let fi : A →+ B := AddMonoidHom.mk' i hi.2.1
  let fp : B →+ C := AddMonoidHom.mk' p hp.2.1
  let fiU : AU →+ BU := AddMonoidHom.mk' iU hiU.2.1
  let fpU : BU →+ CU := AddMonoidHom.mk' pU hpU.2.1
  let frA : A →+ AU := AddMonoidHom.mk' rA hrA.2.1
  let frB : B →+ BU := AddMonoidHom.mk' rB hrB.2.1
  let frC : C →+ CU := AddMonoidHom.mk' rC hrC.2.1
  have pex' : ∀ b : B, p b = 0 ↔ ∃ a : A, i a = b := pex
  have pUex' : ∀ bU : BU, pU bU = 0 ↔ ∃ aU : AU, iU aU = bU := pUex
  refine ⟨fun b1 b2 hb => ?_, fun bU => ?_⟩
  · have h1 : rB (b1 - b2) = 0 := by
      have e : rB (b1 - b2) = rB b1 - rB b2 := frB.map_sub b1 b2
      rw [e, hb, sub_self]
    have h2 : p (b1 - b2) = 0 := by
      apply rCinj
      rw [comm2, h1]
      have e1 : pU 0 = 0 := fpU.map_zero
      have e2 : rC 0 = 0 := frC.map_zero
      rw [e1, e2]
    obtain ⟨a, ha⟩ := (pex' _).mp h2
    have h3 : rA a = 0 := by
      apply iUinj
      rw [← comm1, ha, h1]
      have e1 : iU 0 = 0 := fiU.map_zero
      rw [e1]
    have h4 : a = 0 := by
      apply rAinj
      rw [h3]
      have e1 : rA 0 = 0 := frA.map_zero
      rw [e1]
    have h5 : b1 - b2 = 0 := by
      rw [← ha, h4]
      exact fi.map_zero
    exact sub_eq_zero.mp h5
  · obtain ⟨c, hc⟩ := rCsurj (pU bU)
    obtain ⟨b, hb⟩ := psurj c
    have h1 : pU (bU - rB b) = 0 := by
      have e : pU (bU - rB b) = pU bU - pU (rB b) := fpU.map_sub bU (rB b)
      rw [e, ← comm2, hb, hc, sub_self]
    obtain ⟨aU, haU⟩ := (pUex' _).mp h1
    obtain ⟨a, ha⟩ := rAsurj aU
    refine ⟨b + i a, ?_⟩
    have e : rB (b + i a) = rB b + rB (i a) := frB.map_add b (i a)
    rw [e, comm1, ha, haU]
    abel

lemma part2 : ∀ {R M : Type} (Rg : RingData R) (GM : AbGroupData M)
      (smul : R → M → M) (D : R → R),
      IsCommRing Rg → IsModule Rg GM smul → IsDerivation Rg D →
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.mul r s) p = p1Smul GM smul D r (p1Smul GM smul D s p)) ∧
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.add r s) p =
          (GM.add (p1Smul GM smul D r p).1 (p1Smul GM smul D s p).1,
           GM.add (p1Smul GM smul D r p).2 (p1Smul GM smul D s p).2)) ∧
      (∀ r : R, ∀ m : M, p1Smul GM smul D r (GM.zero, m) = (GM.zero, smul r m)) ∧
      (∀ r : R, ∀ p : M × M, (p1Smul GM smul D r p).1 = smul r p.1) ∧
      (∀ p : M × M, p.1 = GM.zero ↔ ∃ m : M, (GM.zero, m) = p) ∧
      (∀ r : R, ∀ p : R × R,
        p1Triv Rg D (p1Smul ⟨Rg.zero, Rg.add, Rg.neg⟩ Rg.mul D r p) =
          (Rg.mul r (p1Triv Rg D p).1, Rg.mul r (p1Triv Rg D p).2)) ∧
      (∀ q : R × R, ∃ p : R × R, p1Triv Rg D p = q ∧
        ∀ p' : R × R, p1Triv Rg D p' = q → p' = p) := by
  intro R M Rg GM smul D hR hM hD
  obtain ⟨hG, hone, hmul, hsadd, hmadd⟩ := hM
  have key1 : ∀ a b c : M, GM.add a (GM.neg (GM.add b c)) =
      GM.add (GM.add a (GM.neg c)) (GM.neg b) := by
    intro a b c
    letI := acg GM hG
    exact (by abel : a + -(b + c) = a + -c + -b)
  have key2 : ∀ a b c d : M, GM.add (GM.add a b) (GM.neg (GM.add c d)) =
      GM.add (GM.add a (GM.neg c)) (GM.add b (GM.neg d)) := by
    intro a b c d
    letI := acg GM hG
    exact (by abel : a + b + -(c + d) = a + -c + (b + -d))
  have smul_neg : ∀ (r : R) (x : M), smul r (GM.neg x) = GM.neg (smul r x) := by
    intro r x
    letI := acg GM hG
    exact (AddMonoidHom.mk' (smul r) (hmadd r)).map_neg x
  have smul_zero : ∀ (r : R), smul r GM.zero = GM.zero := by
    intro r
    letI := acg GM hG
    exact (AddMonoidHom.mk' (smul r) (hmadd r)).map_zero
  have neg_zero' : GM.neg GM.zero = GM.zero := by
    letI := acg GM hG
    exact (neg_zero : -(0 : M) = 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s p
    simp only [p1Smul]
    rw [hD.2, hsadd, hmul, hmul, hmul, hmul, hmadd, smul_neg, key1]
  · intro r s p
    simp only [p1Smul]
    rw [hD.1, hsadd, hsadd, hsadd, key2]
  · intro r m
    simp only [p1Smul]
    rw [smul_zero, smul_zero, neg_zero', hG.2.2.1]
  · intro r p
    rfl
  · intro p
    constructor
    · intro h
      exact ⟨p.2, by rw [← h]⟩
    · rintro ⟨m, rfl⟩
      rfl
  · intro r p
    letI := crg Rg hR
    simp only [p1Triv, p1Smul]
    rw [hD.2]
    show (r * p.1, r * p.2 + -(D r * p.1) + (D r * p.1 + r * D p.1)) =
      (r * p.1, r * (p.2 + D p.1))
    congr 1
    ring
  · intro q
    letI := crg Rg hR
    refine ⟨(q.1, q.2 + -D q.1), ?_, ?_⟩
    · show (q.1, q.2 + -D q.1 + D q.1) = q
      ext
      · rfl
      · show q.2 + -D q.1 + D q.1 = q.2
        abel
    · rintro ⟨a, b⟩ h
      have h' : (a, b + D a) = q := h
      subst h'
      show (a, b) = (a, b + D a + -D a)
      congr 1
      abel

lemma mulX_zero : mulX psZero = psZero := by
  funext i j
  cases i <;> rfl

lemma mulY_zero : mulY psZero = psZero := by
  funext i j
  cases j <;> rfl

lemma part3 :
    ((∀ phi : PS2 → PS2,
        (∀ f : PS2, InMax f → phi (mulX f) = mulX (phi f)) →
        (∀ f : PS2, InMax f → phi (mulY f) = mulY (phi f)) →
        mulX (shiftX (phi (mulX psOne))) = phi (mulX psOne)) ∧
      shiftX (mulX psOne) = psOne ∧
      (∀ m : PS2, InMax m → m ≠ psOne)) ∧
      ((∀ psi : PS2 × PS2 × PS2 → PS2,
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulX t.1, mulX t.2.1, mulX t.2.2) = mulX (psi t)) →
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulY t.1, mulY t.2.1, mulY t.2.2) = mulY (psi t)) →
        mulX (mulX (shiftX2 (psi (mulX (mulX psOne), psZero, psZero)))) =
          psi (mulX (mulX psOne), psZero, psZero)) ∧
      shiftX2 (Prod.fst (mulX (mulX psOne), psZero, psZero)) = psOne ∧
      (∀ t : PS2 × PS2 × PS2, InP1Max t → Prod.fst t ≠ psOne)) := by
  have hne : ∀ m : PS2, m 0 0 = 0 → m ≠ psOne := by
    intro m hm h
    rw [h] at hm
    simp [psOne] at hm
  refine ⟨⟨?_, ?_, fun m hm => hne m hm⟩, ⟨?_, ?_, fun t ht => hne t.1 ht⟩⟩
  · intro phi hX hY
    have hxy : mulY (mulX psOne) = mulX (mulY psOne) := by
      funext i j
      cases i <;> cases j <;> rfl
    have e1 := hY (mulX psOne) rfl
    have e2 := hX (mulY psOne) rfl
    rw [hxy, e2] at e1
    funext i j
    cases i with
    | zero =>
      have h' : phi (mulX psOne) 0 j = 0 := (congrFun (congrFun e1 0) (j + 1)).symm
      show 0 = _
      exact h'.symm
    | succ i => rfl
  · funext i j
    rfl
  · intro psi hX hY
    have hxy : mulY (mulX (mulX psOne)) = mulX (mulX (mulY psOne)) := by
      funext i j
      rcases i with _ | _ | i <;> cases j <;> rfl
    have e1 := hY (mulX (mulX psOne), psZero, psZero) rfl
    have e2 := hX (mulX (mulY psOne), psZero, psZero) rfl
    have e3 := hX (mulY psOne, psZero, psZero) rfl
    simp only [mulX_zero, mulY_zero] at e1 e2 e3
    rw [hxy, e2, e3] at e1
    funext i j
    rcases i with _ | _ | i
    · have h' : psi (mulX (mulX psOne), psZero, psZero) 0 j = 0 := (congrFun (congrFun e1 0) (j + 1)).symm
      show 0 = _
      exact h'.symm
    · have h' : psi (mulX (mulX psOne), psZero, psZero) 1 j = 0 := (congrFun (congrFun e1 1) (j + 1)).symm
      show 0 = _
      exact h'.symm
    · rfl
  · funext i j
    rfl

end OMA.S_mo_434779.Pf

theorem OMA.solution : type_of% @OMA.S_mo_434779.main :=
  ⟨OMA.S_mo_434779.Pf.part1, OMA.S_mo_434779.Pf.part2, OMA.S_mo_434779.Pf.part3⟩
