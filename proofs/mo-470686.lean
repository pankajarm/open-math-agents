import OMAStatements.S_mo_470686

namespace Mo470686Proof

open OMA.S_mo_470686

/-! ## Helper lemmas for AbGrp and AbHom -/

def abCast {A B : AbGrp} (h : A = B) : AbHom A B := h ▸ abId A

theorem abCast_iso {A B : AbGrp} (h : A = B) : IsAbIso (abCast h) := by
  subst h; exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

theorem abCast_zero_iff {A B : AbGrp} (h : A = B) (a : A.Carrier) :
    (abCast h).toFun a = B.zero ↔ a = A.zero := by
  subst h; rfl

def abZeroHom (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm
  map_neg _ := by
    have h : B.add B.zero (B.neg B.zero) = B.zero := B.add_neg B.zero
    rw [B.zero_add] at h
    exact h.symm

theorem abZero_iso {A B : AbGrp} (hA : IsAbZero A) (hB : IsAbZero B) :
    IsAbIso (abZeroHom A B) :=
  ⟨fun a1 a2 _ => by rw [hA a1, hA a2], fun b => ⟨A.zero, (hB b).symm⟩⟩

theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem ab_sub_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    calc a = A.add a A.zero := (ab_add_zero A a).symm
      _ = A.add a (A.add (A.neg b) b) := by rw [A.add_comm (A.neg b) b, A.add_neg]
      _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
      _ = A.add A.zero b := by rw [h]
      _ = b := A.zero_add b
  · intro h; subst h; exact A.add_neg a

theorem isAbIso_id (A : AbGrp) : IsAbIso (abId A) :=
  ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

theorem isAbIso_comp {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbIso g) (hf : IsAbIso f) : IsAbIso (abComp g f) := by
  refine ⟨fun a1 a2 h => hf.1 a1 a2 (hg.1 _ _ h), fun c => ?_⟩
  rcases hg.2 c with ⟨b, hb⟩
  rcases hf.2 b with ⟨a, ha⟩
  exact ⟨a, by simp only [abComp, ha, hb]⟩

theorem isAbSurj_comp {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbSurj g) (hf : IsAbSurj f) : IsAbSurj (abComp g f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  exact ⟨a, by simp only [abComp, ha, hb]⟩

theorem isAbIso_of_exact_zero {A B C : AbGrp} {f : AbHom A B} {g : AbHom B C}
    (hex : IsExactAt f g) (hsurj : IsAbSurj g) (hA : IsAbZero A) : IsAbIso g := by
  refine ⟨fun b1 b2 heq => ?_, hsurj⟩
  have h0 : g.toFun (B.add b1 (B.neg b2)) = C.zero := by
    rw [g.map_add, g.map_neg, heq, C.add_neg]
  rcases (hex _).mp h0 with ⟨a, ha⟩
  have ha0 : a = A.zero := hA a
  rw [ha0, f.map_zero] at ha
  exact (ab_sub_eq_zero_iff B b1 b2).mp ha.symm

/-! ## Part 1: Whitehead tower connectivity -/

theorem part1 :
    (∀ k : Nat, k ≤ 7 → IsAbZero (whiteheadPiBO 8 k)) ∧
    ¬ IsAbZero (whiteheadPiBO 8 8) ∧
    (∀ k : Nat, k ≤ 8 → IsAbZero (whiteheadPiBO 9 k)) ∧
    ¬ IsAbZero (whiteheadPiBO 9 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hlt : k < 8 := by omega
    unfold whiteheadPiBO
    rw [if_pos hlt]
    intro a; cases a; rfl
  · intro h
    have h1 : (1 : Int) = 0 := h (1 : Int)
    omega
  · intro k hk
    have hlt : k < 9 := by omega
    unfold whiteheadPiBO
    rw [if_pos hlt]
    intro a; cases a; rfl
  · intro h
    have h1 : true = false := h true
    cases h1

/-! ## Part 2: General AHSS Connectivity Edge Isomorphism & Transgression -/

theorem col0Iter_iso (SS : FirstQuadSS) (N : Nat) (hstrip : HasZeroStrip SS N)
    (q r : Nat) (hr : r + 1 ≤ N) : IsAbIso (col0Iter SS q r) := by
  induction r with
  | zero => exact isAbIso_id _
  | succ r ih =>
    have hr' : r + 1 ≤ N := by omega
    have hstep : IsAbIso (SS.pageStep r q) := by
      by_cases hlt : q < r + 1
      · exact SS.pageStep_iso_high r q hlt
      · have hge : r + 1 ≤ q := by omega
        let m := q - (r + 1)
        have hq : r + 1 + m = q := by omega
        have hzero0 : IsAbZero (SS.E 0 (r + 2 + 0) m) :=
          hstrip (r + 2 + 0) m (by omega) (by omega)
        have hzeror : IsAbZero (SS.E r (r + 2 + 0) m) :=
          SS.zero_persists r (r + 2 + 0) m hzero0
        have hstep_aux : ∀ q', r + 1 + m = q' → IsAbIso (SS.pageStep r q') := by
          intro q' hq'
          subst hq'
          exact isAbIso_of_exact_zero (SS.pageStep_exact r m) (SS.pageStep_surj r _) hzeror
        exact hstep_aux q hq
    exact isAbIso_comp hstep (ih hr')

theorem part2 (SS : FirstQuadSS) (N : Nat) (hstrip : HasZeroStrip SS N) :
    (∀ d : Nat, d + 1 ≤ N → IsAbIso (edgeHom SS d)) ∧
    (∀ m : Nat, N = m + 1 →
      ∃ (φ : AbHom (SS.E 0 0 (m + 1)) (SS.E m 0 (m + 1)))
        (π : AbHom (SS.E m 0 (m + 1)) (SS.A (m + 1))),
        IsAbIso φ ∧
        IsAbSurj π ∧
        IsExactAt (SS.d m 0 0) π ∧
        (∀ x, (edgeHom SS (m + 1)).toFun x = π.toFun (φ.toFun x))) := by
  constructor
  · intro d hd
    have hcol : IsAbIso (col0Iter SS d d) := col0Iter_iso SS N hstrip d d hd
    have hstab : IsAbIso (SS.stabilize_col0 d) := SS.stabilize_col0_iso d
    have hedge : IsAbIso (SS.edgeToA d) := by
      apply SS.edgeToA_iso_of_strip_zero d
      intro p hp1 hpd
      exact SS.zero_persists_inf p (d - p) (hstrip p (d - p) hp1 (by omega))
    exact isAbIso_comp hedge (isAbIso_comp hstab hcol)
  · intro m hN
    refine ⟨col0Iter SS (m + 1) m,
            abComp (SS.edgeToA (m + 1)) (abComp (SS.stabilize_col0 (m + 1)) (SS.pageStep m (m + 1))),
            ?_, ?_, ?_, ?_⟩
    · exact col0Iter_iso SS N hstrip (m + 1) m (by omega)
    · have hstab : IsAbIso (SS.stabilize_col0 (m + 1)) := SS.stabilize_col0_iso (m + 1)
      have hedge : IsAbIso (SS.edgeToA (m + 1)) := by
        apply SS.edgeToA_iso_of_strip_zero (m + 1)
        intro p hp1 hpd
        exact SS.zero_persists_inf p (m + 1 - p) (hstrip p (m + 1 - p) hp1 (by omega))
      exact isAbSurj_comp hedge.2 (isAbSurj_comp hstab.2 (SS.pageStep_surj m (m + 1)))
    · intro b
      have hstab : IsAbIso (SS.stabilize_col0 (m + 1)) := SS.stabilize_col0_iso (m + 1)
      have hedge : IsAbIso (SS.edgeToA (m + 1)) := by
        apply SS.edgeToA_iso_of_strip_zero (m + 1)
        intro p hp1 hpd
        exact SS.zero_persists_inf p (m + 1 - p) (hstrip p (m + 1 - p) hp1 (by omega))
      have hinj : IsAbInj (abComp (SS.edgeToA (m + 1)) (SS.stabilize_col0 (m + 1))) :=
        (isAbIso_comp hedge hstab).1
      have hiff : (abComp (SS.edgeToA (m + 1)) (abComp (SS.stabilize_col0 (m + 1)) (SS.pageStep m (m + 1)))).toFun b = (SS.A (m + 1)).zero ↔
          (SS.pageStep m (m + 1)).toFun b = (SS.E (m + 1) 0 (m + 1)).zero := by
        constructor
        · intro h
          apply hinj
          simp only [abComp] at h ⊢
          rw [h, (SS.stabilize_col0 (m + 1)).map_zero, (SS.edgeToA (m + 1)).map_zero]
        · intro h
          simp only [abComp]
          rw [h, (SS.stabilize_col0 (m + 1)).map_zero, (SS.edgeToA (m + 1)).map_zero]
      rw [hiff]
      exact SS.pageStep_exact m 0 b
    · intro x; rfl

/-! ## Part 3: Fivebrane (N = 8) vs String (N = 7) -/

theorem no_surj_bool_to_pair (f : Bool → Bool × Bool) :
    ¬ (∀ p : Bool × Bool, ∃ b : Bool, f b = p) := by
  intro hsurj
  rcases hsurj (false, false) with ⟨b00, h00⟩
  rcases hsurj (false, true) with ⟨b01, h01⟩
  rcases hsurj (true, false) with ⟨b10, h10⟩
  cases b00 <;> cases b01 <;> cases b10
  · rw [h00] at h01; cases h01
  · rw [h00] at h01; cases h01
  · rw [h00] at h10; cases h10
  · rw [h01] at h10; cases h10
  · rw [h01] at h10; cases h10
  · rw [h00] at h10; cases h10
  · rw [h00] at h01; cases h01
  · rw [h00] at h01; cases h01

theorem part3 :
    ((∀ (SS : FirstQuadSS), HasZeroStrip SS 8 →
        (∀ d : Nat, d ≤ 7 → IsAbIso (edgeHom SS d)) ∧
        (AbIso (SS.E 7 9 0) Z2Grp →
         AbIso (SS.E 0 0 8) (abSum Z2Grp Z2Grp) →
         ¬ IsAbZero (SS.A 8))) ∧
     (∀ (SS : FirstQuadSS), HasZeroStrip SS 7 →
        ∀ d : Nat, d ≤ 6 → IsAbIso (edgeHom SS d))) := by
  constructor
  · intro SS hstrip
    have hp2 := part2 SS 8 hstrip
    constructor
    · intro d hd
      exact hp2.1 d (by omega)
    · intro ⟨f9, hf9⟩ ⟨f0, hf0⟩ hA8
      rcases hp2.2 7 rfl with ⟨φ, π, hφ, _, hex, _⟩
      -- Every element of E 7 0 8 is in the image of d 7 0 0 because A 8 is zero
      have hdsurj : IsAbSurj (SS.d 7 0 0) := by
        intro b
        exact (hex b).mp (hA8 (π.toFun b))
      -- Build a surjection Bool → Bool × Bool
      let g : Bool → Bool × Bool := fun b =>
        let x := Classical.choose (hf9.2 b)
        let y := (SS.d 7 0 0).toFun x
        let z := Classical.choose (hφ.2 y)
        f0.toFun z
      apply no_surj_bool_to_pair g
      intro p
      rcases hf0.2 p with ⟨z, hz⟩
      rcases hdsurj (φ.toFun z) with ⟨x, hx⟩
      refine ⟨f9.toFun x, ?_⟩
      dsimp only [g]
      have hx' : Classical.choose (hf9.2 (f9.toFun x)) = x :=
        hf9.1 _ _ (Classical.choose_spec (hf9.2 (f9.toFun x)))
      rw [hx', hx]
      have hz' : Classical.choose (hφ.2 (φ.toFun z)) = z :=
        hφ.1 _ _ (Classical.choose_spec (hφ.2 (φ.toFun z)))
      rw [hz', hz]
  · intro SS hstrip d hd
    exact (part2 SS 7 hstrip).1 d (by omega)

/-! ## Part 4: Concrete spectral sequence witnesses -/

def Z240 : AbGrp := ZModGrp 240 (by decide)

def stringE (r p q : Nat) : AbGrp :=
  if r ≤ 6 ∧ ((p = 0 ∧ q = 7) ∨ (p = 8 ∧ q = 0)) then Z240 else ZeroGrp

def stringSS : FirstQuadSS where
  E := stringE
  d r p q :=
    if h : r = 6 ∧ p = 0 ∧ q = 0 then
      abCast (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else
      abZeroHom _ _
  pageStep r q :=
    if h : r < 6 ∧ q = 7 then
      abCast (by
        rcases h with ⟨hr, rfl⟩
        unfold stringE
        have h1 : r ≤ 6 ∧ ((0 = 0 ∧ 7 = 7) ∨ (0 = 8 ∧ 7 = 0)) := ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
        have h2 : r + 1 ≤ 6 ∧ ((0 = 0 ∧ 7 = 7) ∨ (0 = 8 ∧ 7 = 0)) := ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
        rw [if_pos h1, if_pos h2])
    else
      abZeroHom _ _
  pageStep_surj r q := by
    by_cases h : r < 6 ∧ q = 7
    · simp only [h]
      exact (abCast_iso _).2
    · simp only [h, ↓reduceDIte]
      have h2 : IsAbZero (stringE (r + 1) 0 q) := by
        unfold stringE; rw [if_neg (by omega)]; intro a; cases a; rfl
      intro b
      exact ⟨(stringE r 0 q).zero, (h2 b).symm⟩
  pageStep_exact r m := by
    by_cases h6 : r = 6 ∧ m = 0
    · rcases h6 with ⟨rfl, rfl⟩
      intro b
      have hnot : ¬ (6 < 6 ∧ 6 + 1 + 0 = 7) := by omega
      simp only [and_self, ↓reduceDIte]
      constructor
      · intro _; exact ⟨b, rfl⟩
      · intro _; rfl
    · intro b
      by_cases h7 : r < 6 ∧ r + 1 + m = 7
      · have hnot6 : ¬ (r = 6 ∧ (0 : Nat) = 0 ∧ m = 0) := by omega
        rw [dif_neg hnot6, dif_pos h7, abCast_zero_iff]
        constructor
        · intro hb; exact ⟨(stringE r (r + 2 + 0) m).zero, hb.symm⟩
        · intro ⟨_, ha⟩; exact ha.symm
      · have hnot6 : ¬ (r = 6 ∧ (0 : Nat) = 0 ∧ m = 0) := by omega
        rw [dif_neg hnot6, dif_neg h7]
        have h1 : IsAbZero (stringE r 0 (r + 1 + m)) := by
          unfold stringE; rw [if_neg (by omega)]; intro a; cases a; rfl
        constructor
        · intro _; exact ⟨(stringE r (r + 2 + 0) m).zero, (h1 b).symm⟩
        · intro _; rfl
  pageStep_iso_high r q hq := by
    have hnot : ¬ (r < 6 ∧ q = 7) := by intro ⟨hr, hq7⟩; omega
    simp only [hnot, ↓reduceDIte]
    have h1 : IsAbZero (stringE r 0 q) := by
      unfold stringE; rw [if_neg (by omega)]; intro a; cases a; rfl
    have h2 : IsAbZero (stringE (r + 1) 0 q) := by
      unfold stringE; rw [if_neg (by omega)]; intro a; cases a; rfl
    exact abZero_iso h1 h2
  zero_persists r p q h0 := by
    unfold stringE at h0 ⊢
    by_cases hc : r ≤ 6 ∧ ((p = 0 ∧ q = 7) ∨ (p = 8 ∧ q = 0))
    · have hc0 : 0 ≤ 6 ∧ ((p = 0 ∧ q = 7) ∨ (p = 8 ∧ q = 0)) := ⟨by omega, hc.2⟩
      rw [if_pos hc0] at h0
      rw [if_pos hc]
      exact h0
    · rw [if_neg hc]; intro a; cases a; rfl
  EInf _ _ := ZeroGrp
  stabilize_col0 q := abCast (by unfold stringE; rw [if_neg (by omega)])
  stabilize_col0_iso q := abCast_iso _
  zero_persists_inf _ _ _ a := by cases a; rfl
  A _ := ZeroGrp
  edgeToA _ := abId ZeroGrp
  edgeToA_iso_of_strip_zero _ _ := isAbIso_id ZeroGrp

def fiveE (r p q : Nat) : AbGrp :=
  if p = 0 ∧ q = 7 then Z240
  else if p = 0 ∧ q = 8 then (if r ≤ 7 then abSum Z2Grp Z2Grp else Z2Grp)
  else if p = 9 ∧ q = 0 ∧ r ≤ 7 then Z2Grp
  else ZeroGrp

def fiveD7 : AbHom Z2Grp (abSum Z2Grp Z2Grp) where
  toFun b := (b, false)
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def fiveStep7 : AbHom (abSum Z2Grp Z2Grp) Z2Grp where
  toFun p := p.2
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def fiveEInf (p q : Nat) : AbGrp :=
  if p = 0 ∧ q = 7 then Z240
  else if p = 0 ∧ q = 8 then Z2Grp
  else ZeroGrp

def fiveA (d : Nat) : AbGrp :=
  if d = 7 then Z240
  else if d = 8 then Z2Grp
  else ZeroGrp

def fivebraneSS : FirstQuadSS where
  E := fiveE
  d r p q :=
    if h : r = 7 ∧ p = 0 ∧ q = 0 then
      by
        rcases h with ⟨rfl, rfl, rfl⟩
        exact fiveD7
    else
      abZeroHom _ _
  pageStep r q :=
    if h : r = 7 ∧ q = 8 then
      by
        rcases h with ⟨rfl, rfl⟩
        exact fiveStep7
    else
      abCast (by
        unfold fiveE
        by_cases h7 : q = 7
        · subst h7; rfl
        · by_cases h8 : q = 8
          · subst h8
            have hr : r ≠ 7 := fun hr7 => h ⟨hr7, rfl⟩
            by_cases hle : r ≤ 7
            · have hle1 : r + 1 ≤ 7 := by omega
              simp [hle, hle1]
            · have hle1 : ¬ (r + 1 ≤ 7) := by omega
              simp [hle, hle1]
          · simp [h7, h8])
  pageStep_surj r q := by
    by_cases h : r = 7 ∧ q = 8
    · rcases h with ⟨rfl, rfl⟩
      intro b; exact ⟨(false, b), rfl⟩
    · simp only [h]
      exact (abCast_iso _).2
  pageStep_exact r m := by
    by_cases h7 : r = 7 ∧ m = 0
    · rcases h7 with ⟨rfl, rfl⟩
      intro p
      rcases p with ⟨a, b⟩
      constructor
      · intro hb
        exact ⟨a, Prod.ext rfl hb.symm⟩
      · intro ⟨x, hx⟩
        exact (congrArg Prod.snd hx).symm
    · intro b
      have hnotd : ¬ (r = 7 ∧ (0 : Nat) = 0 ∧ m = 0) := by omega
      have hnots : ¬ (r = 7 ∧ r + 1 + m = 8) := by omega
      rw [dif_neg hnotd, dif_neg hnots, abCast_zero_iff]
      constructor
      · intro hb; exact ⟨(fiveE r (r + 2 + 0) m).zero, hb.symm⟩
      · intro ⟨_, ha⟩; exact ha.symm
  pageStep_iso_high r q hq := by
    have hnot : ¬ (r = 7 ∧ q = 8) := by omega
    simp only [hnot, ↓reduceDIte]
    exact abCast_iso _
  zero_persists r p q h0 := by
    unfold fiveE at h0 ⊢
    by_cases h7 : p = 0 ∧ q = 7
    · simp only [h7, and_self, ↓reduceIte] at h0 ⊢; exact h0
    · by_cases h8 : p = 0 ∧ q = 8
      · simp only [h8, and_self, ↓reduceIte] at h0 ⊢
        have hfalse : False := by
          have := h0 (true, false)
          cases this
        exact hfalse.elim
      · by_cases h9 : p = 9 ∧ q = 0 ∧ r ≤ 7
        · rcases h9 with ⟨hp, hq, hr⟩
          simp only [hp, hq, hr, and_self, ↓reduceIte, show (0 : Nat) ≤ 7 by omega] at h0 ⊢
          exact h0
        · simp only [h7, h8, h9, ↓reduceIte]
          intro a; cases a; rfl
  EInf := fiveEInf
  stabilize_col0 q := abCast (by
    unfold fiveE fiveEInf
    by_cases h7 : q = 7
    · subst h7; rfl
    · by_cases h8 : q = 8
      · subst h8; rfl
      · simp [h7, h8])
  stabilize_col0_iso q := abCast_iso _
  zero_persists_inf p q h0 := by
    unfold fiveE at h0
    unfold fiveEInf
    by_cases h7 : p = 0 ∧ q = 7
    · simp only [h7, and_self, ↓reduceIte] at h0 ⊢; exact h0
    · by_cases h8 : p = 0 ∧ q = 8
      · simp only [h8, and_self, ↓reduceIte] at h0 ⊢
        have hfalse : False := by
          have := h0 (true, false)
          cases this
        exact hfalse.elim
      · simp only [h7, h8, ↓reduceIte]
        intro a; cases a; rfl
  A := fiveA
  edgeToA d := abCast (by
    unfold fiveEInf fiveA
    by_cases h7 : d = 7
    · subst h7; rfl
    · by_cases h8 : d = 8
      · subst h8; rfl
      · simp [h7, h8])
  edgeToA_iso_of_strip_zero d _ := abCast_iso _

theorem part4 :
    (∃ SS : FirstQuadSS,
      HasZeroStrip SS 7 ∧
      AbIso (SS.E 0 0 7) (ZModGrp 240 (by decide)) ∧
      IsAbZero (SS.A 7)) ∧
    (∃ SS : FirstQuadSS,
      HasZeroStrip SS 8 ∧
      AbIso (SS.E 0 0 7) (ZModGrp 240 (by decide)) ∧
      AbIso (SS.E 0 0 8) (abSum Z2Grp Z2Grp) ∧
      AbIso (SS.E 0 9 0) Z2Grp ∧
      AbIso (SS.A 7) (ZModGrp 240 (by decide)) ∧
      AbIso (SS.A 8) Z2Grp) := by
  constructor
  · refine ⟨stringSS, ?_, ⟨abId Z240, isAbIso_id Z240⟩, fun a => by cases a; rfl⟩
    intro p q hp1 hp7
    change IsAbZero (stringE 0 p q)
    unfold stringE
    rw [if_neg (by omega)]
    intro a; cases a; rfl
  · refine ⟨fivebraneSS, ?_,
            ⟨abId Z240, isAbIso_id Z240⟩,
            ⟨abId (abSum Z2Grp Z2Grp), isAbIso_id _⟩,
            ⟨abId Z2Grp, isAbIso_id Z2Grp⟩,
            ⟨abId Z240, isAbIso_id Z240⟩,
            ⟨abId Z2Grp, isAbIso_id Z2Grp⟩⟩
    intro p q hp1 hp8
    change IsAbZero (fiveE 0 p q)
    unfold fiveE
    have h1 : ¬ (p = 0 ∧ q = 7) := by omega
    have h2 : ¬ (p = 0 ∧ q = 8) := by omega
    have h3 : ¬ (p = 9 ∧ q = 0 ∧ (0 : Nat) ≤ 7) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    intro a; cases a; rfl

end Mo470686Proof

theorem OMA.solution : type_of% @OMA.S_mo_470686.main :=
  ⟨Mo470686Proof.part1, Mo470686Proof.part2, Mo470686Proof.part3, Mo470686Proof.part4⟩
