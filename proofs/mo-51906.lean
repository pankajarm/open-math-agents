import OMAStatements.S_mo_51906

namespace OMA.S_mo_51906

/-! ### Helper lemmas for `RMod` and `IsRLinear` -/

private lemma rmod_add_left_cancel {R : Type} [CommRing R] (M : RMod R) {a b c : M.carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 : M.add (M.neg a) (M.add a b) = M.add (M.neg a) (M.add a c) := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg a) a, M.add_neg_cancel,
    M.zero_add, M.zero_add] at h1
  exact h1

private lemma rmod_zero_smul {R : Type} [CommRing R] (M : RMod R) (a : M.carrier) :
    M.smul (0 : R) a = M.zero := by
  have h : M.add (M.smul 0 a) (M.smul 0 a) = M.add (M.smul 0 a) M.zero := by
    rw [← M.add_smul, zero_add, M.add_zero]
  exact rmod_add_left_cancel M h

private lemma isRLinear_zero {R : Type} [CommRing R] {M N : RMod R} {f : M.carrier → N.carrier}
    (hf : IsRLinear M N f) : f M.zero = N.zero := by
  have h : N.add (f M.zero) (f M.zero) = N.add (f M.zero) N.zero := by
    rw [← hf.1, M.add_zero, N.add_zero]
  exact rmod_add_left_cancel N h

private lemma isRLinear_neg {R : Type} [CommRing R] {M N : RMod R} {f : M.carrier → N.carrier}
    (hf : IsRLinear M N f) (a : M.carrier) : f (M.neg a) = N.neg (f a) := by
  have h : N.add (f a) (f (M.neg a)) = N.add (f a) (N.neg (f a)) := by
    rw [← hf.1, M.add_neg_cancel, isRLinear_zero hf, N.add_neg_cancel]
  exact rmod_add_left_cancel N h

private lemma isRBilinear_zero_left {R : Type} [CommRing R] {M N P : RMod R}
    {Φ : M.carrier → N.carrier → P.carrier} (hΦ : IsRBilinear M N P Φ) (b : N.carrier) :
    Φ M.zero b = P.zero :=
  @isRLinear_zero R _ M P (fun a => Φ a b) ⟨fun a1 a2 => hΦ.1 a1 a2 b, fun r a => hΦ.2.1 r a b⟩

private lemma isRBilinear_zero_right {R : Type} [CommRing R] {M N P : RMod R}
    {Φ : M.carrier → N.carrier → P.carrier} (hΦ : IsRBilinear M N P Φ) (a : M.carrier) :
    Φ a N.zero = P.zero :=
  @isRLinear_zero R _ N P (fun b => Φ a b) ⟨fun b1 b2 => hΦ.2.2.1 a b1 b2, fun r b => hΦ.2.2.2 r a b⟩

/-! ### Part 1: Bigraded Algebra & Core Exact Sequence -/

private lemma modSum_append {R : Type} [CommRing R] (M : RMod R) (l1 l2 : List M.carrier) :
    modSum M (l1 ++ l2) = M.add (modSum M l1) (modSum M l2) := by
  induction l1 with
  | nil => simp [modSum, M.zero_add]
  | cons x xs ih => simp [modSum, ih, M.add_assoc]

private lemma modSum_smul {R : Type} [CommRing R] (M : RMod R) (r : R) (l : List M.carrier) :
    M.smul r (modSum M l) = modSum M (l.map (M.smul r)) := by
  induction l with
  | nil =>
    simp only [modSum, List.map_nil]
    have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
      rw [← M.smul_add, M.add_zero, M.add_zero]
    exact rmod_add_left_cancel M h
  | cons x xs ih =>
    simp only [modSum, List.map_cons, M.smul_add, ih]

private lemma part1 (R : Type) [CommRing R] (B : BigradedAlg R) (C : RMod R)
    (π : B.alg.toMod.carrier → C.carrier) (hπ : IsCoreProj B C π) :
    (∀ x y, Decomp11 B x → Decomp11 B y → Decomp11 B (B.alg.toMod.add x y)) ∧
    (∀ r x, Decomp11 B x → Decomp11 B (B.alg.toMod.smul r x)) ∧
    (∀ s1 s2, IsCoreSection B C π s1 → IsCoreSection B C π s2 →
      ∀ c, B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) ∧
           Decomp11 B (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c)))) ∧
    (∀ s d, IsCoreSection B C π s → IsRLinear C B.alg.toMod d →
      (∀ c, B.H 1 1 (d c) ∧ Decomp11 B (d c)) →
      IsCoreSection B C π (fun c => B.alg.toMod.add (s c) (d c))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y ⟨p1, hp1, hx⟩ ⟨p2, hp2, hy⟩
    refine ⟨p1 ++ p2, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hp1 p h
      · exact hp2 p h
    · rw [hx, hy, List.map_append, modSum_append]
  · intro r x ⟨pairs, hpairs, hx⟩
    refine ⟨pairs.map (fun p => (B.alg.toMod.smul r p.1, p.2)), ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact ⟨B.H_smul 1 0 r q.1 (hpairs q hq).1, (hpairs q hq).2⟩
    · rw [hx, modSum_smul, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro q _
      exact (B.alg.smul_mul_assoc r q.1 q.2).symm
  · intro s1 s2 hs1 hs2 c
    have hH : B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) :=
      B.H_add 1 1 _ _ (hs2.2.1 c) (B.H_neg 1 1 _ (hs1.2.1 c))
    refine ⟨hH, (hπ.2 _ hH).mp ?_⟩
    rw [hπ.1.1, isRLinear_neg hπ.1, hs2.2.2 c, hs1.2.2 c, C.add_neg_cancel]
  · intro s d hs hd hdec
    refine ⟨⟨fun c1 c2 => ?_, fun r c => ?_⟩, fun c => ?_, fun c => ?_⟩
    · dsimp only; rw [hs.1.1, hd.1, B.alg.toMod.add_assoc, B.alg.toMod.add_assoc]
      congr 1
      rw [← B.alg.toMod.add_assoc, B.alg.toMod.add_comm (s c2), B.alg.toMod.add_assoc]
    · dsimp only; rw [hs.1.2, hd.2, B.alg.toMod.smul_add]
    · exact B.H_add 1 1 _ _ (hs.2.1 c) (hdec c).1
    · rw [hπ.1.1, hs.2.2 c, (hπ.2 _ (hdec c).1).mpr (hdec c).2, C.add_zero]

/-! ### Part 2: Interchange law and bi-scaling -/

private lemma part2 (R : Type) [CommRing R] (A B C : RMod R) :
    (∀ x y z w, x.1 = y.1 → z.1 = w.1 → x.2.1 = z.2.1 → y.2.1 = w.2.1 →
      hAdd A B C (vAdd A B C x y) (vAdd A B C z w) =
        vAdd A B C (hAdd A B C x z) (hAdd A B C y w)) ∧
    (∀ t s x, biScale A B C t s x = hSmul A B C t (vSmul A B C s x) ∧
              biScale A B C t s x = vSmul A B C s (hSmul A B C t x)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ ⟨a4, b4, c4⟩ h1 h2 h3 h4
    dsimp only [hAdd, vAdd]
    congr 1; congr 1
    rw [C.add_assoc, C.add_assoc]
    congr 1
    rw [← C.add_assoc, C.add_comm c2 c3, C.add_assoc]
  · intro t s ⟨a, b, c⟩
    refine ⟨?_, ?_⟩
    · dsimp only [biScale, hSmul, vSmul]
      rw [C.mul_smul]
    · dsimp only [biScale, hSmul, vSmul]
      rw [mul_comm t s, C.mul_smul]

/-! ### Part 3: DVB Morphism Classification -/

private lemma part3 (R : Type) [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier) :
    IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F ↔
      ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
        d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x) := by
  constructor
  · intro hF
    rcases hF with ⟨h1, h2, hv0, hvA, hvS, hh0, hhA, hhS⟩
    have hfA_lin : IsRLinear A1 A2 fA := by
      refine ⟨fun a1 a2 => ?_, fun r a => ?_⟩
      · have h := congrArg Prod.fst (hhA (a1, B1.zero, C1.zero) (a2, B1.zero, C1.zero) rfl)
        simpa only [hAdd, h1] using h
      · have h := congrArg Prod.fst (hhS r (a, B1.zero, C1.zero))
        simpa only [hSmul, h1] using h
    have hfB_lin : IsRLinear B1 B2 fB := by
      refine ⟨fun b1 b2 => ?_, fun r b => ?_⟩
      · have h := congrArg (fun p => p.2.1) (hvA (A1.zero, b1, C1.zero) (A1.zero, b2, C1.zero) rfl)
        simpa only [vAdd, h2] using h
      · have h := congrArg (fun p => p.2.1) (hvS r (A1.zero, b, C1.zero))
        simpa only [vSmul, h2] using h
    let fC : C1.carrier → C2.carrier := fun c => (F (A1.zero, B1.zero, c)).2.2
    let twist : A1.carrier → B1.carrier → C2.carrier := fun a b => (F (a, b, C1.zero)).2.2
    have hfC_lin : IsRLinear C1 C2 fC := by
      refine ⟨fun c1 c2 => ?_, fun r c => ?_⟩
      · have h := congrArg (fun p => p.2.2) (hvA (A1.zero, B1.zero, c1) (A1.zero, B1.zero, c2) rfl)
        dsimp only [vAdd] at h
        rw [B1.add_zero] at h
        exact h
      · have h := congrArg (fun p => p.2.2) (hvS r (A1.zero, B1.zero, c))
        dsimp only [vSmul] at h
        have hb : B1.smul r B1.zero = B1.zero := by
          have h0 : B1.add (B1.smul r B1.zero) (B1.smul r B1.zero) = B1.add (B1.smul r B1.zero) B1.zero := by
            rw [← B1.smul_add, B1.add_zero, B1.add_zero]
          exact rmod_add_left_cancel B1 h0
        rw [hb] at h
        exact h
    have htwist_bilin : IsRBilinear A1 B1 C2 twist := by
      refine ⟨fun a1 a2 b => ?_, fun r a b => ?_, fun a b1 b2 => ?_, fun r a b => ?_⟩
      · have h := congrArg (fun p => p.2.2) (hhA (a1, b, C1.zero) (a2, b, C1.zero) rfl)
        dsimp only [hAdd] at h
        rw [C1.add_zero] at h
        exact h
      · have h := congrArg (fun p => p.2.2) (hhS r (a, b, C1.zero))
        dsimp only [hSmul] at h
        have hc : C1.smul r C1.zero = C1.zero := by
          have h0 : C1.add (C1.smul r C1.zero) (C1.smul r C1.zero) = C1.add (C1.smul r C1.zero) C1.zero := by
            rw [← C1.smul_add, C1.add_zero, C1.add_zero]
          exact rmod_add_left_cancel C1 h0
        rw [hc] at h
        exact h
      · have h := congrArg (fun p => p.2.2) (hvA (a, b1, C1.zero) (a, b2, C1.zero) rfl)
        dsimp only [vAdd] at h
        rw [C1.add_zero] at h
        exact h
      · have h := congrArg (fun p => p.2.2) (hvS r (a, b, C1.zero))
        dsimp only [vSmul] at h
        have hc : C1.smul r C1.zero = C1.zero := by
          have h0 : C1.add (C1.smul r C1.zero) (C1.smul r C1.zero) = C1.add (C1.smul r C1.zero) C1.zero := by
            rw [← C1.smul_add, C1.add_zero, C1.add_zero]
          exact rmod_add_left_cancel C1 h0
        rw [hc] at h
        exact h
    refine ⟨⟨fA, fB, fC, twist, hfA_lin, hfB_lin, hfC_lin, htwist_bilin⟩, rfl, rfl, ?_⟩
    intro ⟨a, b, c⟩
    dsimp only [evalDVBMorph]
    apply Prod.ext
    · exact h1 (a, b, c)
    · apply Prod.ext
      · exact h2 (a, b, c)
      · have hstep1 : (F (a, B1.zero, c)).2.2 = fC c := by
          have h := congrArg (fun p => p.2.2) (hhA (A1.zero, B1.zero, c) (a, B1.zero, C1.zero) rfl)
          dsimp only [hAdd] at h
          rw [A1.zero_add, C1.add_zero] at h
          have hvz : (F (a, B1.zero, C1.zero)).2.2 = C2.zero :=
            congrArg (fun p => p.2.2) (hv0 a)
          rw [hvz, C2.add_zero] at h
          exact h
        have hstep2 := congrArg (fun p => p.2.2) (hvA (a, B1.zero, c) (a, b, C1.zero) rfl)
        dsimp only [vAdd] at hstep2
        rw [B1.zero_add, C1.add_zero, hstep1] at hstep2
        exact hstep2
  · rintro ⟨d, rfl, rfl, hF⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; rw [hF x]; rfl
    · intro x; rw [hF x]; rfl
    · intro a; rw [hF]; dsimp only [evalDVBMorph, vZero]
      rw [isRLinear_zero d.fB_lin, isRLinear_zero d.fC_lin, isRBilinear_zero_right d.twist_bilin,
        C2.add_zero]
    · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
      dsimp only at h; subst h
      rw [hF, hF, hF]; dsimp only [evalDVBMorph, vAdd]
      rw [d.fB_lin.1, d.fC_lin.1, d.twist_bilin.2.2.1, C2.add_assoc, C2.add_assoc]
      congr 1; congr 1; congr 1
      rw [← C2.add_assoc, C2.add_comm (d.fC c2), C2.add_assoc]
    · intro r ⟨a, b, c⟩
      rw [hF, hF]; dsimp only [evalDVBMorph, vSmul]
      rw [d.fB_lin.2, d.fC_lin.2, d.twist_bilin.2.2.2, C2.smul_add]
    · intro b; rw [hF]; dsimp only [evalDVBMorph, hZero]
      rw [isRLinear_zero d.fA_lin, isRLinear_zero d.fC_lin, isRBilinear_zero_left d.twist_bilin,
        C2.add_zero]
    · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
      dsimp only at h; subst h
      rw [hF, hF, hF]; dsimp only [evalDVBMorph, hAdd]
      rw [d.fA_lin.1, d.fC_lin.1, d.twist_bilin.1, C2.add_assoc, C2.add_assoc]
      congr 1; congr 1; congr 1
      rw [← C2.add_assoc, C2.add_comm (d.fC c2), C2.add_assoc]
    · intro r ⟨a, b, c⟩
      rw [hF, hF]; dsimp only [evalDVBMorph, hSmul]
      rw [d.fA_lin.2, d.fC_lin.2, d.twist_bilin.2.1, C2.smul_add]

/-! ### Part 5: Concrete Bigraded `ℤ`-Algebra Model -/

private abbrev T5 := Int × Int × Int × Int × Int

private def t5Mod : RMod Int where
  carrier := T5
  zero := (0, 0, 0, 0, 0)
  add a b := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
  neg a := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)
  smul r a := (r * a.1, r * a.2.1, r * a.2.2.1, r * a.2.2.2.1, r * a.2.2.2.2)
  add_assoc a b c := by simp [Int.add_assoc]
  add_comm a b := by simp [Int.add_comm]
  zero_add a := by simp
  add_zero a := by simp
  add_neg_cancel a := by simp
  smul_add r a b := by simp [Int.mul_add]
  add_smul r s a := by simp [Int.add_mul]
  mul_smul r s a := by simp [Int.mul_assoc]
  one_smul a := by simp

private def t5Mul (a b : T5) : T5 :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2.1 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2.1 * b.1,
   a.1 * b.2.2.2.2 + a.2.2.2.2 * b.1)

private def t5Alg : CAlg Int where
  toMod := t5Mod
  one := (1, 0, 0, 0, 0)
  mul := t5Mul
  mul_assoc a b c := by
    rcases a with ⟨a0, ax, ay, axy, az⟩
    rcases b with ⟨b0, bx, by_, bxy, bz⟩
    rcases c with ⟨c0, cx, cy, cxy, cz⟩
    dsimp only [t5Mul]
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_comm, Int.add_left_comm]; rfl
  mul_comm a b := by
    rcases a with ⟨a0, ax, ay, axy, az⟩
    rcases b with ⟨b0, bx, by_, bxy, bz⟩
    dsimp only [t5Mul]
    simp only [Int.mul_comm, Int.add_comm, Int.add_assoc]; rfl
  one_mul a := by
    rcases a with ⟨a0, ax, ay, axy, az⟩
    simp [t5Mul]; rfl
  left_distrib a b c := by
    rcases a with ⟨a0, ax, ay, axy, az⟩
    rcases b with ⟨b0, bx, by_, bxy, bz⟩
    rcases c with ⟨c0, cx, cy, cxy, cz⟩
    dsimp only [t5Mul, t5Mod]
    simp only [Prod.mk.injEq, Int.mul_add, Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  smul_mul_assoc r a b := by
    rcases a with ⟨a0, ax, ay, axy, az⟩
    rcases b with ⟨b0, bx, by_, bxy, bz⟩
    dsimp only [t5Mul, t5Mod]
    simp only [Prod.mk.injEq, Int.mul_add, Int.mul_assoc]

private def t5E1 (a : T5) : T5 := (0, a.2.1, 0, a.2.2.2.1, a.2.2.2.2)
private def t5E2 (a : T5) : T5 := (0, 0, a.2.2.1, a.2.2.2.1, a.2.2.2.2)

private def t5H (p q : Nat) (a : T5) : Prop :=
  match p, q with
  | 0, 0 => a.2.1 = 0 ∧ a.2.2.1 = 0 ∧ a.2.2.2.1 = 0 ∧ a.2.2.2.2 = 0
  | 1, 0 => a.1 = 0 ∧ a.2.2.1 = 0 ∧ a.2.2.2.1 = 0 ∧ a.2.2.2.2 = 0
  | 0, 1 => a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2.2.1 = 0 ∧ a.2.2.2.2 = 0
  | 1, 1 => a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2.1 = 0
  | _, _ => a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2.1 = 0 ∧ a.2.2.2.1 = 0 ∧ a.2.2.2.2 = 0

private def t5Bigraded : BigradedAlg Int where
  alg := t5Alg
  E1 := t5E1
  E2 := t5E2
  H := t5H
  E1_der := ⟨⟨fun a b => by simp [t5E1, t5Alg, t5Mod], fun r a => by simp [t5E1, t5Alg, t5Mod]⟩,
    fun a b => by
      rcases a with ⟨a0, ax, ay, axy, az⟩
      rcases b with ⟨b0, bx, by_, bxy, bz⟩
      dsimp only [t5E1, t5Alg, t5Mod, t5Mul]
      simp only [Prod.mk.injEq, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero,
        Int.add_assoc, Int.add_comm, Int.add_left_comm]⟩
  E2_der := ⟨⟨fun a b => by simp [t5E2, t5Alg, t5Mod], fun r a => by simp [t5E2, t5Alg, t5Mod]⟩,
    fun a b => by
      rcases a with ⟨a0, ax, ay, axy, az⟩
      rcases b with ⟨b0, bx, by_, bxy, bz⟩
      dsimp only [t5E2, t5Alg, t5Mod, t5Mul]
      simp only [Prod.mk.injEq, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero,
        Int.add_assoc, Int.add_comm, Int.add_left_comm]⟩
  E1_E2_comm a := rfl
  H_zero p q := by
    cases p with
    | zero => cases q with | zero => simp [t5H, t5Alg, t5Mod] | succ q' => cases q' <;> simp [t5H, t5Alg, t5Mod]
    | succ p' => cases p' with
      | zero => cases q with | zero => simp [t5H, t5Alg, t5Mod] | succ q' => cases q' <;> simp [t5H, t5Alg, t5Mod]
      | succ p'' => simp [t5H, t5Alg, t5Mod]
  H_add p q x y hx hy := by
    cases p with
    | zero => cases q with
      | zero => rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4, g1, g2, g3, g4]
      | succ q' => cases q' with
        | zero => rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4, g1, g2, g3, g4]
        | succ q'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; rcases hy with ⟨g0, g1, g2, g3, g4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]
    | succ p' => cases p' with
      | zero => cases q with
        | zero => rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4, g1, g2, g3, g4]
        | succ q' => cases q' with
          | zero => rcases hx with ⟨h1, h2, h3⟩; rcases hy with ⟨g1, g2, g3⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, g1, g2, g3]
          | succ q'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; rcases hy with ⟨g0, g1, g2, g3, g4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]
      | succ p'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; rcases hy with ⟨g0, g1, g2, g3, g4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]
  H_neg p q x hx := by
    cases p with
    | zero => cases q with
      | zero => rcases hx with ⟨h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4]
      | succ q' => cases q' with
        | zero => rcases hx with ⟨h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4]
        | succ q'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4]
    | succ p' => cases p' with
      | zero => cases q with
        | zero => rcases hx with ⟨h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4]
        | succ q' => cases q' with
          | zero => rcases hx with ⟨h1, h2, h3⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3]
          | succ q'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4]
      | succ p'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4]
  H_smul p q r x hx := by
    cases p with
    | zero => cases q with
      | zero => rcases hx with ⟨h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4]
      | succ q' => cases q' with
        | zero => rcases hx with ⟨h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4]
        | succ q'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4]
    | succ p' => cases p' with
      | zero => cases q with
        | zero => rcases hx with ⟨h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3, h4]
        | succ q' => cases q' with
          | zero => rcases hx with ⟨h1, h2, h3⟩; simp [t5H, t5Alg, t5Mod, h1, h2, h3]
          | succ q'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4]
      | succ p'' => rcases hx with ⟨h0, h1, h2, h3, h4⟩; simp [t5H, t5Alg, t5Mod, h0, h1, h2, h3, h4]
  H_one := by simp [t5H, t5Alg]
  H_mul p1 q1 p2 q2 x y hx hy := by
    have h0 : ∀ p q, t5H p q (0, 0, 0, 0, 0) := fun p q => by
      cases p with
      | zero => cases q with | zero => simp [t5H] | succ q' => cases q' <;> simp [t5H]
      | succ p' => cases p' with
        | zero => cases q with | zero => simp [t5H] | succ q' => cases q' <;> simp [t5H]
        | succ p'' => simp [t5H]
    have hzero : ∀ p q (u : T5), (p ≥ 2 ∨ q ≥ 2) → t5H p q u → u = (0, 0, 0, 0, 0) := by
      intro p q ⟨u0, ux, uy, uxy, uz⟩ hge hu
      cases p with
      | zero => cases q with
        | zero => omega
        | succ q' => cases q' with | zero => omega | succ q'' => simp_all [t5H]
      | succ p' => cases p' with
        | zero => cases q with
          | zero => omega
          | succ q' => cases q' with | zero => omega | succ q'' => simp_all [t5H]
        | succ p'' => simp_all [t5H]
    cases Decidable.em (p1 ≥ 2 ∨ q1 ≥ 2) with
    | inl h1 =>
      rw [hzero p1 q1 x h1 hx]
      rcases y with ⟨b0, bx, by_, bxy, bz⟩
      have hm : t5Alg.mul (0, 0, 0, 0, 0) (b0, bx, by_, bxy, bz) = (0, 0, 0, 0, 0) := by
        simp [t5Alg, t5Mul]; rfl
      rw [hm]; exact h0 _ _
    | inr h1 =>
      cases Decidable.em (p2 ≥ 2 ∨ q2 ≥ 2) with
      | inl h2 =>
        rw [hzero p2 q2 y h2 hy]
        rcases x with ⟨a0, ax, ay, axy, az⟩
        have hm : t5Alg.mul (a0, ax, ay, axy, az) (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by
          simp [t5Alg, t5Mul]; rfl
        rw [hm]; exact h0 _ _
      | inr h2 =>
        rcases x with ⟨a0, ax, ay, axy, az⟩
        rcases y with ⟨b0, bx, by_, bxy, bz⟩
        have hp1 : p1 = 0 ∨ p1 = 1 := by omega
        have hq1 : q1 = 0 ∨ q1 = 1 := by omega
        have hp2 : p2 = 0 ∨ p2 = 1 := by omega
        have hq2 : q2 = 0 ∨ q2 = 1 := by omega
        clear h0 hzero h1 h2
        rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl <;>
          rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
          simp_all [t5H, t5Alg, t5Mul]
  H_E1 p q x hx := by
    rcases x with ⟨a0, ax, ay, axy, az⟩
    match p, q with
    | 0, 0 => simp_all [t5H, t5E1, t5Alg, t5Mod]
    | 1, 0 => simp_all [t5H, t5E1, t5Alg, t5Mod]
    | 0, 1 => simp_all [t5H, t5E1, t5Alg, t5Mod]
    | 1, 1 => simp_all [t5H, t5E1, t5Alg, t5Mod]
    | p + 2, q => simp_all [t5H, t5E1, t5Alg, t5Mod]
    | p, q + 2 =>
      cases p with
      | zero => simp_all [t5H, t5E1, t5Alg, t5Mod]
      | succ p' => cases p' <;> simp_all [t5H, t5E1, t5Alg, t5Mod]
  H_E2 p q x hx := by
    rcases x with ⟨a0, ax, ay, axy, az⟩
    match p, q with
    | 0, 0 => simp_all [t5H, t5E2, t5Alg, t5Mod]
    | 1, 0 => simp_all [t5H, t5E2, t5Alg, t5Mod]
    | 0, 1 => simp_all [t5H, t5E2, t5Alg, t5Mod]
    | 1, 1 => simp_all [t5H, t5E2, t5Alg, t5Mod]
    | p + 2, q => simp_all [t5H, t5E2, t5Alg, t5Mod]
    | p, q + 2 =>
      cases p with
      | zero => simp_all [t5H, t5E2, t5Alg, t5Mod]
      | succ p' => cases p' <;> simp_all [t5H, t5E2, t5Alg, t5Mod]

private lemma part5 :
    ∃ (B : BigradedAlg Int) (π : B.alg.toMod.carrier → Int) (s0 s1 : Int → B.alg.toMod.carrier),
      IsCoreProj B intMod π ∧
      IsCoreSection B intMod π s0 ∧
      IsCoreSection B intMod π s1 ∧
      s1 1 ≠ s0 1 ∧
      Decomp11 B (B.alg.toMod.add (s1 1) (B.alg.toMod.neg (s0 1))) := by
  let π : T5 → Int := fun a => a.2.2.2.2
  let s0 : Int → T5 := fun k => (0, 0, 0, 0, k)
  let s1 : Int → T5 := fun k => (0, 0, 0, k, k)
  have hmodSum_z : ∀ (pairs : List (T5 × T5)),
      (∀ p, p ∈ pairs → t5H 1 0 p.1 ∧ t5H 0 1 p.2) →
      (modSum t5Mod (pairs.map (fun p => t5Mul p.1 p.2))).2.2.2.2 = 0 := by
    intro pairs hpairs
    induction pairs with
    | nil => rfl
    | cons p ps ih =>
      have hp := hpairs p List.mem_cons_self
      have hps := ih (fun q hq => hpairs q (List.mem_cons_of_mem _ hq))
      change (p.1.1 * p.2.2.2.2.2 + p.1.2.2.2.2 * p.2.1) +
        (modSum t5Mod (ps.map (fun p => t5Mul p.1 p.2))).2.2.2.2 = 0
      rw [hp.1.1, hp.1.2.2.2, hp.2.1, hp.2.2.2.2, hps]
      rfl
  refine ⟨t5Bigraded, π, s0, s1, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun a b => rfl, fun r a => rfl⟩, fun x hx => ?_⟩
    rcases x with ⟨a0, ax, ay, axy, az⟩
    rcases hx with ⟨ha0, hax, hay⟩
    dsimp only at ha0 hax hay
    constructor
    · intro haz
      dsimp only [π, intMod] at haz
      refine ⟨[((0, axy, 0, 0, 0), (0, 0, 1, 0, 0))], ?_, ?_⟩
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        simp [t5Bigraded, t5H]
      · simp [t5Bigraded, t5Alg, t5Mod, modSum, t5Mul, ha0, hax, hay, haz]
    · rintro ⟨pairs, hpairs, hx⟩
      have h := hmodSum_z pairs hpairs
      change (modSum t5Bigraded.alg.toMod (pairs.map (fun p => t5Bigraded.alg.mul p.1 p.2))).2.2.2.2 = 0 at h
      rw [← hx] at h
      exact h
  · refine ⟨⟨fun a b => by simp [s0, t5Bigraded, t5Alg, t5Mod, intMod],
      fun r a => by simp [s0, t5Bigraded, t5Alg, t5Mod, intMod]⟩,
      fun c => ⟨rfl, rfl, rfl⟩, fun c => rfl⟩
  · refine ⟨⟨fun a b => by simp [s1, t5Bigraded, t5Alg, t5Mod, intMod],
      fun r a => by simp [s1, t5Bigraded, t5Alg, t5Mod, intMod]⟩,
      fun c => ⟨rfl, rfl, rfl⟩, fun c => rfl⟩
  · intro h
    have h4 : (1 : Int) = 0 := congrArg (fun p : T5 => p.2.2.2.1) h
    exact absurd h4 (by decide)
  · refine ⟨[((0, 1, 0, 0, 0), (0, 0, 1, 0, 0))], ?_, ?_⟩
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    · rfl

end OMA.S_mo_51906

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  refine ⟨OMA.S_mo_51906.part1, OMA.S_mo_51906.part2, OMA.S_mo_51906.part3, ?_, OMA.S_mo_51906.part5, ?_⟩
  · intro R _ A1 B1 C1 A2 B2 C2 A3 B3 C3 f g x
    dsimp only [OMA.S_mo_51906.evalDVBMorph, OMA.S_mo_51906.compDVBMorph]
    rw [g.fC_lin.1, C3.add_assoc]
  · intro R _ MA MB MC PA PB PC hPA hPB hPC _ _ _ d hA hB hC hT x hx1 hx2 hx3
    dsimp only [OMA.S_mo_51906.evalDVBMorph]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, hx1]
    · rw [hB, hx2]
    · rw [hPC.1, hC, hT, hx1, hx2, hx3]
