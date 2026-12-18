import OMAStatements.S_mo_242929

namespace OMA.S_mo_242929.Proof

open OMA.S_mo_242929

-- =========================================================================
-- Basic abelian group & hom lemmas from IsAbGroup / IsHom
-- =========================================================================

private lemma ab_add_zero {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (h : IsAbGroup A z add neg) (x : A) : add x z = x := by
  rw [h.2.1, h.2.2.1]

private lemma ab_add_neg {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (h : IsAbGroup A z add neg) (x : A) : add x (neg x) = z := by
  rw [h.2.1, h.2.2.2]

private lemma ab_neg_zero {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (h : IsAbGroup A z add neg) : neg z = z := by
  have h1 := h.2.2.2 z
  rwa [ab_add_zero h] at h1

private lemma ab_neg_neg {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (h : IsAbGroup A z add neg) (x : A) : neg (neg x) = x := by
  calc neg (neg x) = add (neg (neg x)) z := (ab_add_zero h _).symm
    _ = add (neg (neg x)) (add (neg x) x) := by rw [h.2.2.2]
    _ = add (add (neg (neg x)) (neg x)) x := (h.1 _ _ _).symm
    _ = add z x := by rw [h.2.2.2]
    _ = x := h.2.2.1 x

private lemma ab_neg_add {A : Type} {z : A} {add : A → A → A} {neg : A → A}
    (h : IsAbGroup A z add neg) (x y : A) : neg (add x y) = add (neg x) (neg y) := by
  calc neg (add x y) = add (neg (add x y)) z := (ab_add_zero h _).symm
    _ = add (neg (add x y)) (add (add x y) (add (neg x) (neg y))) := by
        have hcancel : add (add x y) (add (neg x) (neg y)) = z := by
          calc add (add x y) (add (neg x) (neg y))
              = add (add (add x y) (neg x)) (neg y) := (h.1 _ _ _).symm
            _ = add (add (add y x) (neg x)) (neg y) := by rw [h.2.1 x y]
            _ = add (add y (add x (neg x))) (neg y) := by rw [h.1 y x (neg x)]
            _ = add (add y z) (neg y) := by rw [ab_add_neg h]
            _ = add y (neg y) := by rw [ab_add_zero h]
            _ = z := ab_add_neg h y
        rw [hcancel]
    _ = add (add (neg (add x y)) (add x y)) (add (neg x) (neg y)) := (h.1 _ _ _).symm
    _ = add z (add (neg x) (neg y)) := by rw [h.2.2.2]
    _ = add (neg x) (neg y) := h.2.2.1 _

private lemma hom_zero {A B : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    {f : A → B} (hf : IsHom addA addB f) : f zA = zB := by
  have h1 : addB (f zA) (f zA) = f zA := by
    rw [← hf, hA.2.2.1]
  have h2 : f zA = addB (negB (f zA)) (addB (f zA) (f zA)) := by
    rw [← hB.1, hB.2.2.2, hB.2.2.1]
  rw [h1, hB.2.2.2] at h2
  exact h2

private lemma hom_neg {A B : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    {f : A → B} (hf : IsHom addA addB f) (x : A) : f (negA x) = negB (f x) := by
  have h1 : addB (f (negA x)) (f x) = zB := by
    rw [← hf, hA.2.2.2, hom_zero hA hB hf]
  calc f (negA x) = addB (f (negA x)) zB := (ab_add_zero hB _).symm
    _ = addB (f (negA x)) (addB (f x) (negB (f x))) := by rw [ab_add_neg hB]
    _ = addB (addB (f (negA x)) (f x)) (negB (f x)) := (hB.1 _ _ _).symm
    _ = addB zB (negB (f x)) := by rw [h1]
    _ = negB (f x) := hB.2.2.1 _

private lemma hom_nsmul {A B : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    {f : A → B} (hf : IsHom addA addB f) (n : Nat) (x : A) :
    f (nsmul zA addA n x) = nsmul zB addB n (f x) := by
  induction n with
  | zero => exact hom_zero hA hB hf
  | succ n ih =>
    simp only [nsmul]
    rw [hf, ih]

private lemma hom_zsmul {A B : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB)
    {f : A → B} (hf : IsHom addA addB f) (m : Int) (x : A) :
    f (zsmul zA addA negA m x) = zsmul zB addB negB m (f x) := by
  cases m with
  | ofNat n => exact hom_nsmul hA hB hf n x
  | negSucc n =>
    simp only [zsmul]
    rw [hom_neg hA hB hf, hom_nsmul hA hB hf]

private lemma prod_isAbGroup {A B : Type} {zA : A} {addA : A → A → A} {negA : A → A}
    {zB : B} {addB : B → B → B} {negB : B → B}
    (hA : IsAbGroup A zA addA negA) (hB : IsAbGroup B zB addB negB) :
    IsAbGroup (A × B) (zA, zB)
      (fun (x1, s1) (x2, s2) => (addA x1 x2, addB s1 s2))
      (fun (x, s) => (negA x, negB s)) := by
  refine ⟨fun (x1, s1) (x2, s2) (x3, s3) => ?_, fun (x1, s1) (x2, s2) => ?_,
    fun (x, s) => ?_, fun (x, s) => ?_⟩
  · exact Prod.ext (hA.1 x1 x2 x3) (hB.1 s1 s2 s3)
  · exact Prod.ext (hA.2.1 x1 x2) (hB.2.1 s1 s2)
  · exact Prod.ext (hA.2.2.1 x) (hB.2.2.1 s)
  · exact Prod.ext (hA.2.2.2 x) (hB.2.2.2 s)

private lemma unit_isAbGroup : IsAbGroup Unit () (fun _ _ => ()) (fun _ => ()) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

-- =========================================================================
-- Part 1: Exact Cofiber Triangle of Cone(c)
-- =========================================================================

private lemma part1
    (X S : Nat → Type)
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
    (dX : ∀ n, X (n + 1) → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
    (dS : ∀ n, S (n + 1) → S n)
    (c : ∀ n, S n → X n)
    (hX : IsChainComplex X zX addX negX dX)
    (hS : IsChainComplex S zS addS negS dS)
    (hc : IsChainMap addS addX dS dX c) :
    IsChainComplex (ConeObj X S) (coneZero zX zS) (coneAdd addX addS)
      (coneNeg negX negS) (coneDiff addX negS dX dS c) ∧
    IsChainMap addX (coneAdd addX addS) dX (coneDiff addX negS dX dS c) (coneIncl zS) ∧
    IsChainMap (coneAdd addX addS) (shiftAdd addS) (coneDiff addX negS dX dS c)
      (shiftDiff negS dS) (coneProj (X := X) (S := S)) ∧
    (∀ (n : Nat) (x : X n), coneProj n (coneIncl zS n x) = shiftZero zS n) ∧
    ChainHomotopic addS (coneAdd addX addS) (coneNeg negX negS)
      dS (coneDiff addX negS dX dS c)
      (fun n s => coneIncl zS n (c n s))
      (fun n _ => coneZero zX zS n) := by
  have hConeAb : ∀ n, IsAbGroup (ConeObj X S n) (coneZero zX zS n) (coneAdd addX addS n) (coneNeg negX negS n) := by
    intro n; cases n with
    | zero => exact hX.1 0
    | succ n => exact prod_isAbGroup (hX.1 (n + 1)) (hS.1 n)
  have h4way : ∀ (n : Nat) (a b u v : X n),
      addX n (addX n a b) (addX n u v) = addX n (addX n a u) (addX n b v) := by
    intro n a b u v
    have hA := hX.1 n
    calc addX n (addX n a b) (addX n u v)
        = addX n a (addX n b (addX n u v)) := hA.1 _ _ _
      _ = addX n a (addX n (addX n b u) v) := by rw [← hA.1 b u v]
      _ = addX n a (addX n (addX n u b) v) := by rw [hA.2.1 b u]
      _ = addX n a (addX n u (addX n b v)) := by rw [hA.1 u b v]
      _ = addX n (addX n a u) (addX n b v) := (hA.1 _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Cone(c) is a chain complex
    refine ⟨hConeAb, ?_, ?_⟩
    · intro n; cases n with
      | zero =>
        intro (x1, s1) (x2, s2)
        change addX 0 (dX 0 (addX 1 x1 x2)) (c 0 (addS 0 s1 s2)) =
          addX 0 (addX 0 (dX 0 x1) (c 0 s1)) (addX 0 (dX 0 x2) (c 0 s2))
        rw [hX.2.1 0, hc.1 0]
        exact h4way 0 _ _ _ _
      | succ n =>
        intro (x1, s1) (x2, s2)
        change (addX (n + 1) (dX (n + 1) (addX (n + 2) x1 x2)) (c (n + 1) (addS (n + 1) s1 s2)),
            negS n (dS n (addS (n + 1) s1 s2))) =
          (addX (n + 1) (addX (n + 1) (dX (n + 1) x1) (c (n + 1) s1))
              (addX (n + 1) (dX (n + 1) x2) (c (n + 1) s2)),
            addS n (negS n (dS n s1)) (negS n (dS n s2)))
        rw [hX.2.1 (n + 1), hc.1 (n + 1), hS.2.1 n]
        exact Prod.ext (h4way (n + 1) _ _ _ _) (ab_neg_add (hS.1 n) _ _)
    · intro n; cases n with
      | zero =>
        intro (x, s)
        change addX 0 (dX 0 (addX 1 (dX 1 x) (c 1 s))) (c 0 (negS 0 (dS 0 s))) = zX 0
        rw [hX.2.1 0, hX.2.2 0, (hX.1 0).2.2.1, hc.2 0, hom_neg (hS.1 0) (hX.1 0) (hc.1 0)]
        exact ab_add_neg (hX.1 0) _
      | succ n =>
        intro (x, s)
        change (addX (n + 1) (dX (n + 1) (addX (n + 2) (dX (n + 2) x) (c (n + 2) s)))
            (c (n + 1) (negS (n + 1) (dS (n + 1) s))),
          negS n (dS n (negS (n + 1) (dS (n + 1) s)))) = (zX (n + 1), zS n)
        rw [hX.2.1 (n + 1), hX.2.2 (n + 1), (hX.1 (n + 1)).2.2.1, hc.2 (n + 1),
          hom_neg (hS.1 (n + 1)) (hX.1 (n + 1)) (hc.1 (n + 1)),
          hom_neg (hS.1 (n + 1)) (hS.1 n) (hS.2.1 n), hS.2.2 n, ab_neg_zero (hS.1 n)]
        exact Prod.ext (ab_add_neg (hX.1 (n + 1)) _) (ab_neg_zero (hS.1 n))
  · -- coneIncl is a chain map
    refine ⟨?_, ?_⟩
    · intro n; cases n with
      | zero => intro x1 x2; rfl
      | succ n =>
        intro x1 x2
        simp only [coneIncl, coneAdd, (hS.1 n).2.2.1]; rfl
    · intro n; cases n with
      | zero =>
        intro x
        simp only [coneDiff, coneIncl, hom_zero (hS.1 0) (hX.1 0) (hc.1 0), ab_add_zero (hX.1 0)]; rfl
      | succ n =>
        intro x
        simp only [coneDiff, coneIncl, hom_zero (hS.1 (n + 1)) (hX.1 (n + 1)) (hc.1 (n + 1)),
          ab_add_zero (hX.1 (n + 1)), hom_zero (hS.1 (n + 1)) (hS.1 n) (hS.2.1 n), ab_neg_zero (hS.1 n)]; rfl
  · -- coneProj is a chain map
    refine ⟨?_, ?_⟩
    · intro n; cases n with
      | zero => intro _ _; rfl
      | succ n => intro (_, _) (_, _); rfl
    · intro n; cases n with
      | zero => intro (_, _); rfl
      | succ n => intro (_, _); rfl
  · -- coneProj ∘ coneIncl = 0
    intro n x; cases n <;> rfl
  · -- p ∘ c ~ 0 via h n s = (zX (n + 1), s)
    refine ⟨fun n s => (zX (n + 1), s), ?_, ?_, ?_⟩
    · intro n s1 s2
      simp only [coneAdd, (hX.1 (n + 1)).2.2.1]; rfl
    · intro s
      simp only [coneIncl, coneZero, coneAdd, coneNeg, coneDiff,
        ab_neg_zero (hX.1 0), ab_add_zero (hX.1 0),
        hom_zero (hX.1 1) (hX.1 0) (hX.2.1 0), (hX.1 0).2.2.1]; rfl
    · intro n s
      simp only [coneIncl, coneZero, coneAdd, coneNeg, coneDiff,
        ab_neg_zero (hX.1 (n + 1)), ab_add_zero (hX.1 (n + 1)),
        ab_neg_zero (hS.1 n), ab_add_zero (hS.1 n),
        hom_zero (hX.1 (n + 2)) (hX.1 (n + 1)) (hX.2.1 (n + 1)), (hX.1 (n + 1)).2.2.1]
      exact Prod.ext rfl ((hS.1 n).2.2.2 _).symm

-- =========================================================================
-- Part 2: General Transfer Obstruction
-- =========================================================================

private lemma coneProj_nsmul {X S : Nat → Type}
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n)
    (n : Nat) (k : Nat) (y : ConeObj X S n) :
    coneProj n (nsmul (coneZero zX zS n) (coneAdd addX addS n) k y) =
      nsmul (shiftZero zS n) (shiftAdd addS n) k (coneProj n y) := by
  induction k with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [nsmul]
      have h1 : ∀ (a b : ConeObj X S (n + 1)),
          coneProj (n + 1) (coneAdd addX addS (n + 1) a b) =
            shiftAdd addS (n + 1) (coneProj (n + 1) a) (coneProj (n + 1) b) := by
        intro (_, _) (_, _); rfl
      rw [h1, ih]

private lemma coneProj_zsmul {X S : Nat → Type}
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
    (n : Nat) (m : Int) (y : ConeObj X S n) :
    coneProj n (zsmul (coneZero zX zS n) (coneAdd addX addS n) (coneNeg negX negS n) m y) =
      zsmul (shiftZero zS n) (shiftAdd addS n) (shiftNeg negS n) m (coneProj n y) := by
  cases m with
  | ofNat k => exact coneProj_nsmul zX addX zS addS n k y
  | negSucc k =>
    simp only [zsmul]
    have hneg : ∀ (a : ConeObj X S n),
        coneProj n (coneNeg negX negS n a) = shiftNeg negS n (coneProj n a) := by
      cases n with
      | zero => intro _; rfl
      | succ n => intro (_, _); rfl
    rw [hneg, coneProj_nsmul]

private lemma part2
    (X S : Nat → Type)
    (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
    (dX : ∀ n, X (n + 1) → X n)
    (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
    (dS : ∀ n, S (n + 1) → S n)
    (c : ∀ n, S n → X n)
    (m : Int)
    (tau : ∀ n, ConeObj X S n → X n)
    (hS : IsChainComplex S zS addS negS dS)
    (hhtpy : ChainHomotopic (coneAdd addX addS) (coneAdd addX addS) (coneNeg negX negS)
      (coneDiff addX negS dX dS c) (coneDiff addX negS dX dS c)
      (fun n y => coneIncl zS n (tau n y))
      (fun n y => zsmul (coneZero zX zS n) (coneAdd addX addS n) (coneNeg negX negS n) m y)) :
    ChainHomotopic (coneAdd addX addS) (shiftAdd addS) (shiftNeg negS)
      (coneDiff addX negS dX dS c) (shiftDiff negS dS)
      (fun n y => zsmul (shiftZero zS n) (shiftAdd addS n) (shiftNeg negS n) m (coneProj n y))
      (fun n _ => shiftZero zS n) := by
  rcases hhtpy with ⟨h, hhom, h0, hsucc⟩
  have hShiftAb : ∀ n, IsAbGroup (ShiftObj S n) (shiftZero zS n) (shiftAdd addS n) (shiftNeg negS n) := by
    intro n; cases n with
    | zero => exact unit_isAbGroup
    | succ n => exact hS.1 n
  refine ⟨fun n y => shiftNeg negS (n + 1) (coneProj (n + 1) (h n y)), ?_, ?_, ?_⟩
  · intro n y1 y2
    have hproj_add : ∀ (a b : ConeObj X S (n + 1)),
        coneProj (n + 1) (coneAdd addX addS (n + 1) a b) =
          shiftAdd addS (n + 1) (coneProj (n + 1) a) (coneProj (n + 1) b) := by
      intro (_, _) (_, _); rfl
    dsimp only
    rw [hhom n y1 y2, hproj_add]
    exact ab_neg_add (hShiftAb (n + 1)) _ _
  · intro _; rfl
  · intro n y
    have hs := congrArg (coneProj (n + 1)) (hsucc n y)
    have hproj_add : ∀ (a b : ConeObj X S (n + 1)),
        coneProj (n + 1) (coneAdd addX addS (n + 1) a b) =
          shiftAdd addS (n + 1) (coneProj (n + 1) a) (coneProj (n + 1) b) := by
      intro (_, _) (_, _); rfl
    have hproj_neg : ∀ (a : ConeObj X S (n + 1)),
        coneProj (n + 1) (coneNeg negX negS (n + 1) a) =
          shiftNeg negS (n + 1) (coneProj (n + 1) a) := by
      intro (_, _); rfl
    have hproj_diff : ∀ (a : ConeObj X S (n + 2)),
        coneProj (n + 1) (coneDiff addX negS dX dS c (n + 1) a) =
          shiftDiff negS dS (n + 1) (coneProj (n + 2) a) := by
      intro (_, _); rfl
    rw [hproj_add, hproj_add, hproj_neg, hproj_diff, coneProj_zsmul] at hs
    have hpi : coneProj (n + 1) (coneIncl zS (n + 1) (tau (n + 1) y)) = shiftZero zS (n + 1) := rfl
    rw [hpi, (hShiftAb (n + 1)).2.2.1] at hs
    have hneg_eq := congrArg (shiftNeg negS (n + 1)) hs
    rw [ab_neg_neg (hShiftAb (n + 1)), ab_neg_add (hShiftAb (n + 1))] at hneg_eq
    have hd_neg : shiftNeg negS (n + 1) (shiftDiff negS dS (n + 1) (coneProj (n + 2) (h (n + 1) y))) =
        shiftDiff negS dS (n + 1) (shiftNeg negS (n + 2) (coneProj (n + 2) (h (n + 1) y))) := by
      let s0 : S (n + 1) := coneProj (n + 2) (h (n + 1) y)
      change negS n (negS n (dS n s0)) = negS n (dS n (negS (n + 1) s0))
      rw [hom_neg (hS.1 (n + 1)) (hS.1 n) (hS.2.1 n)]
    rw [hd_neg] at hneg_eq
    rw [ab_neg_zero (hShiftAb (n + 1)), ab_add_zero (hShiftAb (n + 1))]
    exact hneg_eq

-- =========================================================================
-- Part 3: Sharp q | m criterion on Moore complexes Cone(c_q : S^k -> S^k)
-- =========================================================================

private def toK (k : Nat) (a : Int) : SphereObj k k :=
  cast (show Int = SphereObj k k by simp [SphereObj]) a

private def fromK (k : Nat) (x : SphereObj k k) : Int :=
  cast (show SphereObj k k = Int by simp [SphereObj]) x

private lemma fromK_toK (k : Nat) (a : Int) : fromK k (toK k a) = a := by
  simp [fromK, toK]

private lemma toK_fromK (k : Nat) (x : SphereObj k k) : toK k (fromK k x) = x := by
  simp [fromK, toK]

private lemma fromK_inj {k : Nat} {x y : SphereObj k k} (h : fromK k x = fromK k y) : x = y := by
  rw [← toK_fromK k x, ← toK_fromK k y, h]

private lemma fromK_zero (k : Nat) : fromK k (sphereZero k k) = 0 := by
  unfold fromK sphereZero
  simp only [↓reduceDIte, eq_mpr_eq_cast, cast_cast, cast_eq]

private lemma fromK_add (k : Nat) (x y : SphereObj k k) :
    fromK k (sphereAdd k k x y) = fromK k x + fromK k y := by
  have h : ∀ (T : Type) (e : T = Int) (a b : T),
      cast e ((cast (by rw [e]) (fun u v : Int => u + v) : T → T → T) a b) = cast e a + cast e b := by
    rintro _ rfl a b; rfl
  unfold fromK sphereAdd
  simp only [↓reduceDIte, eq_mpr_eq_cast]
  exact h (SphereObj k k) (by simp [SphereObj]) x y

private lemma fromK_neg (k : Nat) (x : SphereObj k k) :
    fromK k (sphereNeg k k x) = -fromK k x := by
  have h : ∀ (T : Type) (e : T = Int) (a : T),
      cast e ((cast (by rw [e]) (fun u : Int => -u) : T → T) a) = -cast e a := by
    rintro _ rfl a; rfl
  unfold fromK sphereNeg
  simp only [↓reduceDIte, eq_mpr_eq_cast]
  exact h (SphereObj k k) (by simp [SphereObj]) x

private lemma fromK_degMap (k : Nat) (q : Int) (x : SphereObj k k) :
    fromK k (sphereDegMap k q k x) = q * fromK k x := by
  have h : ∀ (T : Type) (e : T = Int) (a : T),
      cast e ((cast (by rw [e]) (fun u : Int => q * u) : T → T) a) = q * cast e a := by
    rintro _ rfl a; rfl
  unfold fromK sphereDegMap
  simp only [↓reduceDIte, eq_mpr_eq_cast]
  exact h (SphereObj k k) (by simp [SphereObj]) x

private lemma fromK_zsmul (k : Nat) (m : Int) (x : SphereObj k k) :
    fromK k (zsmul (sphereZero k k) (sphereAdd k k) (sphereNeg k k) m x) = m * fromK k x := by
  have hns : ∀ (r : Nat), fromK k (nsmul (sphereZero k k) (sphereAdd k k) r x) = (r : Int) * fromK k x := by
    intro r; induction r with
    | zero => simp [nsmul, fromK_zero]
    | succ r ih =>
      simp only [nsmul, fromK_add, ih]
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.add_comm]
  cases m with
  | ofNat r => exact hns r
  | negSucc r =>
    simp only [zsmul, fromK_neg, hns]
    have : Int.negSucc r = -((r + 1 : Nat) : Int) := rfl
    rw [this, Int.neg_mul]

private lemma sphere_eq_unit {k n : Nat} (h : n ≠ k) (x y : SphereObj k n) : x = y := by
  have heq : SphereObj k n = Unit := by unfold SphereObj; rw [if_neg h]
  have h1 : ∀ (T : Type) (e : T = Unit) (a b : T), a = b := by
    rintro _ rfl ⟨⟩ ⟨⟩; rfl
  exact h1 (SphereObj k n) heq x y

private lemma sphere_isAbGroup (k n : Nat) :
    IsAbGroup (SphereObj k n) (sphereZero k n) (sphereAdd k n) (sphereNeg k n) := by
  by_cases h : n = k
  · subst h
    refine ⟨fun x y w => fromK_inj ?_, fun x y => fromK_inj ?_, fun x => fromK_inj ?_, fun x => fromK_inj ?_⟩
    · simp only [fromK_add, Int.add_assoc]
    · simp only [fromK_add, Int.add_comm]
    · simp only [fromK_add, fromK_zero, Int.zero_add]
    · simp only [fromK_add, fromK_neg, fromK_zero, Int.add_left_neg]
  · exact ⟨fun _ _ _ => sphere_eq_unit h _ _, fun _ _ => sphere_eq_unit h _ _,
      fun _ => sphere_eq_unit h _ _, fun _ => sphere_eq_unit h _ _⟩

private lemma sphere_isChainComplex (k : Nat) :
    IsChainComplex (SphereObj k) (sphereZero k) (sphereAdd k) (sphereNeg k) (sphereDiff k) := by
  refine ⟨sphere_isAbGroup k, ?_, ?_⟩
  · intro n _ _
    simp only [sphereDiff, (sphere_isAbGroup k n).2.2.1]
  · intro n _; rfl

private lemma int_hom_mul (f : Int → Int) (hf : ∀ x y, f (x + y) = f x + f y) (q : Int) :
    f q = q * f 1 := by
  have hf0 : f 0 = 0 := by
    have h := hf 0 0; simp only [Int.add_zero] at h; omega
  have hfneg : ∀ a, f (-a) = -f a := by
    intro a; have := hf a (-a); rw [Int.add_right_neg, hf0] at this; omega
  have hfnat : ∀ n : Nat, f (n : Int) = (n : Int) * f 1 := by
    intro n; induction n with
    | zero => simp [hf0]
    | succ n ih =>
      have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [this, hf, ih]
      have : ((n : Int) + 1) * f 1 = (n : Int) * f 1 + f 1 := by
        rw [Int.add_mul, Int.one_mul]
      omega
  cases q with
  | ofNat n => exact hfnat n
  | negSucc n =>
    have : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [this, hfneg, hfnat, Int.neg_mul]

private lemma part3 (k : Nat) (q m : Int) :
    (∃ tau : ∀ n, ConeObj (SphereObj k) (SphereObj k) n → SphereObj k n,
      IsChainMap (coneAdd (sphereAdd k) (sphereAdd k)) (sphereAdd k)
        (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
        (sphereDiff k) tau ∧
      ChainHomotopic
        (coneAdd (sphereAdd k) (sphereAdd k))
        (coneAdd (sphereAdd k) (sphereAdd k))
        (coneNeg (sphereNeg k) (sphereNeg k))
        (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
        (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
        (fun n y => coneIncl (sphereZero k) n (tau n y))
        (fun n y => zsmul
          (coneZero (sphereZero k) (sphereZero k) n)
          (coneAdd (sphereAdd k) (sphereAdd k) n)
          (coneNeg (sphereNeg k) (sphereNeg k) n) m y)) ↔
    (q ∣ m) := by
  constructor
  · rintro ⟨tau, _, hhtpy⟩
    have hobs := part2 (SphereObj k) (SphereObj k)
      (sphereZero k) (sphereAdd k) (sphereNeg k) (sphereDiff k)
      (sphereZero k) (sphereAdd k) (sphereNeg k) (sphereDiff k)
      (sphereDegMap k q) m tau (sphere_isChainComplex k) hhtpy
    rcases hobs with ⟨h, hhom, _, hsucc⟩
    let y : ConeObj (SphereObj k) (SphereObj k) (k + 1) := (sphereZero k (k + 1), toK k 1)
    have hs := congrArg (fromK k) (hsucc k y)
    have hdiff_y : coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k)
        (sphereDegMap k q) k y = coneIncl (sphereZero k) k (toK k q) := by
      cases k with
      | zero =>
        apply fromK_inj
        simp [coneDiff, coneIncl, y, sphereDiff, fromK_add, fromK_zero, fromK_degMap, fromK_toK]
      | succ k' =>
        simp only [coneDiff, coneIncl, y]
        refine Prod.ext ?_ (sphere_eq_unit (by omega) _ _)
        apply fromK_inj
        simp [sphereDiff, fromK_add, fromK_zero, fromK_degMap, fromK_toK]
    let g : Int → Int := fun a => fromK k (h k (coneIncl (sphereZero k) k (toK k a)))
    have hg_hom : ∀ a b : Int, g (a + b) = g a + g b := by
      intro a b
      have hincl : coneIncl (sphereZero k) k (toK k (a + b)) =
          coneAdd (sphereAdd k) (sphereAdd k) k
            (coneIncl (sphereZero k) k (toK k a)) (coneIncl (sphereZero k) k (toK k b)) := by
        cases k with
        | zero =>
          apply fromK_inj
          simp [coneIncl, coneAdd, fromK_add, fromK_toK]
        | succ k' =>
          simp only [coneIncl, coneAdd]
          refine Prod.ext ?_ (sphere_eq_unit (by omega) _ _)
          apply fromK_inj
          simp [fromK_add, fromK_toK]
      simp only [g, hincl]
      rw [hhom k]
      exact fromK_add k _ _
    have hm_eq : m = g q := by
      rw [hdiff_y] at hs
      let r0 : SphereObj k k := h k (coneIncl (sphereZero k) k (toK k q))
      change fromK k (sphereAdd k k
          (zsmul (sphereZero k k) (sphereAdd k k) (sphereNeg k k) m (toK k 1))
          (sphereNeg k k (sphereZero k k))) =
        fromK k (sphereAdd k k (sphereNeg k k (sphereZero k k)) r0) at hs
      simp only [fromK_add, fromK_neg, fromK_zero, fromK_zsmul, fromK_toK,
        Int.mul_one, Int.neg_zero, Int.add_zero, Int.zero_add] at hs
      exact hs
    rw [int_hom_mul g hg_hom q] at hm_eq
    exact ⟨g 1, hm_eq⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun n _ => sphereZero k n, ?_, ?_⟩
    · refine ⟨fun n _ _ => ?_, fun n _ => rfl⟩
      exact ((sphere_isAbGroup k n).2.2.1 _).symm
    · let h : ∀ n, ConeObj (SphereObj k) (SphereObj k) n → ConeObj (SphereObj k) (SphereObj k) (n + 1) :=
        fun n y =>
          if hn : n = k then
            match n, hn, y with
            | 0, rfl, x0 => (sphereZero 0 1, toK 0 (-t * fromK 0 x0))
            | n' + 1, rfl, (x1, _) => (sphereZero (n' + 1) (n' + 2), toK (n' + 1) (-t * fromK (n' + 1) x1))
          else
            coneZero (sphereZero k) (sphereZero k) (n + 1)
      have h_hom : ∀ n, IsHom (coneAdd (sphereAdd k) (sphereAdd k) n)
          (coneAdd (sphereAdd k) (sphereAdd k) (n + 1)) (h n) := by
        intro n y1 y2
        by_cases hn : n = k
        · subst hn
          cases n with
          | zero =>
            dsimp only [ConeObj] at y1 y2
            simp only [h, ↓reduceDIte, coneAdd]
            refine Prod.ext (sphere_eq_unit (by omega) _ _) ?_
            apply fromK_inj
            simp only [fromK_add, fromK_toK, Int.mul_add]
          | succ n' =>
            rcases y1 with ⟨x1, s1⟩
            rcases y2 with ⟨x2, s2⟩
            simp only [h, ↓reduceDIte, coneAdd]
            refine Prod.ext (sphere_eq_unit (by omega) _ _) ?_
            apply fromK_inj
            simp only [fromK_add, fromK_toK, Int.mul_add]
        · simp only [h, hn, ↓reduceDIte, coneZero, coneAdd]
          exact Prod.ext ((sphere_isAbGroup k (n + 1)).2.2.1 _).symm ((sphere_isAbGroup k n).2.2.1 _).symm
      refine ⟨h, h_hom, ?_, ?_⟩
      · intro x
        by_cases hk : k = 0
        · subst hk
          dsimp only [ConeObj] at x
          apply fromK_inj
          simp only [coneIncl, coneZero, coneAdd, coneNeg, coneDiff, h, ↓reduceDIte,
            sphereDiff, fromK_add, fromK_zero, fromK_degMap, fromK_toK, Int.zero_add, Int.mul_neg, Int.neg_mul]
          change fromK 0 (sphereNeg 0 0 (zsmul (sphereZero 0 0) (sphereAdd 0 0) (sphereNeg 0 0) (q * t) x)) = _
          rw [fromK_neg, fromK_zsmul, Int.mul_assoc]
        · exact sphere_eq_unit (Ne.symm hk) _ _
      · intro n y
        rcases y with ⟨x, s⟩
        have hpair_zsmul : ∀ (a : SphereObj k (n + 1)) (b : SphereObj k n),
            zsmul (coneZero (sphereZero k) (sphereZero k) (n + 1))
              (coneAdd (sphereAdd k) (sphereAdd k) (n + 1))
              (coneNeg (sphereNeg k) (sphereNeg k) (n + 1)) (q * t) (a, b) =
            (zsmul (sphereZero k (n + 1)) (sphereAdd k (n + 1)) (sphereNeg k (n + 1)) (q * t) a,
             zsmul (sphereZero k n) (sphereAdd k n) (sphereNeg k n) (q * t) b) := by
          intro a b
          have hns : ∀ (r : Nat),
              nsmul (coneZero (sphereZero k) (sphereZero k) (n + 1))
                (coneAdd (sphereAdd k) (sphereAdd k) (n + 1)) r (a, b) =
              (nsmul (sphereZero k (n + 1)) (sphereAdd k (n + 1)) r a,
               nsmul (sphereZero k n) (sphereAdd k n) r b) := by
            intro r; induction r with
            | zero => rfl
            | succ r ih => simp only [nsmul, ih, coneAdd]; rfl
          cases (q * t) with
          | ofNat r => exact hns r
          | negSucc r => simp only [zsmul, hns, coneNeg]; rfl
        dsimp only
        rw [hpair_zsmul]
        by_cases hn1 : n + 1 = k
        · subst hn1
          refine Prod.ext ?_ (sphere_eq_unit (by omega) _ _)
          apply fromK_inj
          simp only [coneIncl, coneAdd, coneNeg, coneDiff, h, ↓reduceDIte,
            show ¬(n = n + 1) by omega, coneZero, sphereDiff,
            fromK_add, fromK_neg, fromK_zero, fromK_zsmul, fromK_degMap, fromK_toK,
            Int.zero_add, Int.add_zero, Int.mul_neg, Int.neg_mul, Int.mul_assoc]
        · by_cases hn : n = k
          · subst hn
            refine Prod.ext (sphere_eq_unit (by omega) _ _) ?_
            apply fromK_inj
            simp only [coneIncl, coneAdd, coneNeg, coneDiff, h, ↓reduceDIte,
              show ¬(n + 1 = n) by omega, coneZero]
            cases n with
            | zero =>
              simp only [sphereDiff, fromK_add, fromK_neg, fromK_zero, fromK_zsmul, fromK_degMap, fromK_toK,
                Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_assoc]
              rw [Int.mul_left_comm]
            | succ n' =>
              simp only [sphereDiff, fromK_add, fromK_neg, fromK_zero, fromK_zsmul, fromK_degMap, fromK_toK,
                Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_assoc]
              rw [Int.mul_left_comm]
          · exact Prod.ext (sphere_eq_unit hn1 _ _) (sphere_eq_unit hn _ _)

end OMA.S_mo_242929.Proof

theorem OMA.solution : type_of% @OMA.S_mo_242929.main :=
  ⟨OMA.S_mo_242929.Proof.part1,
   OMA.S_mo_242929.Proof.part2,
   OMA.S_mo_242929.Proof.part3⟩
