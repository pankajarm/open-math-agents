import OMAStatements.S_mo_43259

namespace OMA.S_mo_43259

-- ============================================================================
-- Section 1: Barr–Beck Simplicial Identities
-- ============================================================================

private lemma face_face {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (faceMap T m i X) (faceMap T (m + 1) j.succ X) =
        C.comp (faceMap T m j X) (faceMap T (m + 1) i.castSucc X) := by
  intro m
  induction m with
  | zero =>
    intro i j _
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact (T.eps_nat (T.eps X)).symm
  | succ m ih =>
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨j, hj⟩ =>
      exact (T.eps_nat (faceMap T (m + 1) ⟨j, hj⟩ X)).symm
    | ⟨i + 1, hi⟩, ⟨0, _⟩ =>
      exact absurd hij (Nat.not_succ_le_zero i)
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      have hij' : i ≤ j := Nat.le_of_succ_le_succ hij
      change C.comp (T.G.map (faceMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ X))
          (T.G.map (faceMap T (m + 1) ⟨j + 1, hj⟩ X)) =
        C.comp (T.G.map (faceMap T m ⟨j, Nat.lt_of_succ_lt_succ hj⟩ X))
          (T.G.map (faceMap T (m + 1) ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt_succ hi) (Nat.lt_succ_self _)⟩ X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij')

private lemma degen_degen {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (degenMap T (m + 1) j.succ X) (degenMap T m i X) =
        C.comp (degenMap T (m + 1) i.castSucc X) (degenMap T m j X) := by
  intro m
  induction m with
  | zero =>
    intro i j _
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact (T.coassoc X).symm
  | succ m ih =>
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact (T.coassoc (iterObj T.G (m + 1) X)).symm
    | ⟨0, _⟩, ⟨j + 1, hj⟩ =>
      exact T.delta_nat (degenMap T m ⟨j, Nat.lt_of_succ_lt_succ hj⟩ X)
    | ⟨i + 1, hi⟩, ⟨0, _⟩ =>
      exact absurd hij (Nat.not_succ_le_zero i)
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      have hij' : i ≤ j := Nat.le_of_succ_le_succ hij
      change C.comp (T.G.map (degenMap T (m + 1) ⟨j + 1, hj⟩ X))
          (T.G.map (degenMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ X)) =
        C.comp (T.G.map (degenMap T (m + 1) ⟨i, Nat.lt_trans (Nat.lt_of_succ_lt_succ hi) (Nat.lt_succ_self _)⟩ X))
          (T.G.map (degenMap T m ⟨j, Nat.lt_of_succ_lt_succ hj⟩ X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij')

private lemma face_degen_id {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (j : Fin (m + 1)),
      C.comp (faceMap T (m + 1) j.castSucc X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) ∧
      C.comp (faceMap T (m + 1) j.succ X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) := by
  intro m
  induction m with
  | zero =>
    intro j
    match j with
    | ⟨0, _⟩ => exact ⟨T.left_counit X, T.right_counit X⟩
  | succ m ih =>
    intro j
    match j with
    | ⟨0, _⟩ => exact ⟨T.left_counit (iterObj T.G (m + 1) X), T.right_counit (iterObj T.G (m + 1) X)⟩
    | ⟨j + 1, hj⟩ =>
      have h := ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      constructor
      · exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map h.1).trans (T.G.map_id _))
      · exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map h.2).trans (T.G.map_id _))

private lemma face_degen_lt {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (faceMap T (m + 2) i.castSucc.castSucc X) (degenMap T (m + 1) j.succ X) =
        C.comp (degenMap T m j X) (faceMap T (m + 1) i.castSucc X) := by
  intro m
  induction m with
  | zero =>
    intro i j _
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact (T.eps_nat (T.delta X)).symm
  | succ m ih =>
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨j, hj⟩ =>
      exact (T.eps_nat (degenMap T (m + 1) ⟨j, hj⟩ X)).symm
    | ⟨i + 1, hi⟩, ⟨0, _⟩ =>
      exact absurd hij (Nat.not_succ_le_zero i)
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      have hij' : i ≤ j := Nat.le_of_succ_le_succ hij
      change C.comp (T.G.map (faceMap T (m + 2) ⟨i, _⟩ X)) (T.G.map (degenMap T (m + 1) ⟨j + 1, hj⟩ X)) =
        C.comp (T.G.map (degenMap T m ⟨j, _⟩ X)) (T.G.map (faceMap T (m + 1) ⟨i, _⟩ X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hij')

private lemma face_degen_gt {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i j : Fin (m + 1)), j.val ≤ i.val →
      C.comp (faceMap T (m + 2) i.succ.succ X) (degenMap T (m + 1) j.castSucc X) =
        C.comp (degenMap T m j X) (faceMap T (m + 1) i.succ X) := by
  intro m
  induction m with
  | zero =>
    intro i j _
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact T.delta_nat (T.eps X)
  | succ m ih =>
    intro i j hji
    match i, j with
    | ⟨i, hi⟩, ⟨0, _⟩ =>
      exact T.delta_nat (faceMap T (m + 1) ⟨i, hi⟩ X)
    | ⟨0, _⟩, ⟨j + 1, _⟩ =>
      exact absurd hji (Nat.not_succ_le_zero j)
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      have hji' : j ≤ i := Nat.le_of_succ_le_succ hji
      change C.comp (T.G.map (faceMap T (m + 2) ⟨i + 2, Nat.succ_lt_succ hj |> fun _ => Nat.succ_lt_succ hi⟩ X))
          (T.G.map (degenMap T (m + 1) ⟨j, _⟩ X)) =
        C.comp (T.G.map (degenMap T m ⟨j, _⟩ X)) (T.G.map (faceMap T (m + 1) ⟨i + 1, hi⟩ X))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hji')

private lemma faceMap_nat {C : Cat} (T : Comonad C) {X Y : C.Obj} (f : C.Hom X Y) :
    ∀ (m : Nat) (i : Fin (m + 1)),
      C.comp (iterMap T.G m f) (faceMap T m i X) =
        C.comp (faceMap T m i Y) (iterMap T.G (m + 1) f) := by
  intro m
  induction m with
  | zero =>
    intro i
    match i with
    | ⟨0, _⟩ => exact T.eps_nat f
  | succ m ih =>
    intro i
    match i with
    | ⟨0, _⟩ => exact T.eps_nat (iterMap T.G (m + 1) f)
    | ⟨i + 1, hi⟩ =>
      change C.comp (T.G.map (iterMap T.G m f)) (T.G.map (faceMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ X)) =
        C.comp (T.G.map (faceMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ Y)) (T.G.map (iterMap T.G (m + 1) f))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

-- ============================================================================
-- Section 2: Abelian Group Sums, Alternating Signs, and Cochain Complex
-- ============================================================================

private lemma ab_add_right_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h1 : A.add (A.neg (A.neg x)) (A.add (A.neg x) x) = A.add (A.neg (A.neg x)) A.zero := by
    rw [A.add_left_neg]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h1
  exact h1.symm

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private lemma ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) =
      A.add (A.neg (A.add x y)) A.zero := by
    congr 1
    calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
        = A.add x (A.add y (A.add (A.neg x) (A.neg y))) := A.add_assoc _ _ _
      _ = A.add x (A.add (A.neg x) (A.add y (A.neg y))) := by
          rw [← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc]
      _ = A.add x (A.add (A.neg x) A.zero) := by rw [ab_add_right_neg]
      _ = A.add x (A.neg x) := by rw [A.add_zero]
      _ = A.zero := ab_add_right_neg A x
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h
  exact h.symm

private lemma altSign_succ {A : AbGrp} (k : Nat) (x : A.Carrier) :
    altSign (k + 1) x = A.neg (altSign k x) := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

private lemma altSign_neg {A : AbGrp} (k : Nat) (x : A.Carrier) :
    altSign k (A.neg x) = A.neg (altSign k x) := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

private lemma altSign_add {A : AbGrp} (a b : Nat) (x : A.Carrier) :
    altSign a (altSign b x) = altSign (a + b) x := by
  induction a with
  | zero =>
    unfold altSign
    simp
  | succ a ih =>
    rw [altSign_succ, ih, Nat.succ_add, altSign_succ]

private lemma altSign_self {A : AbGrp} (k : Nat) (x : A.Carrier) :
    altSign k (altSign k x) = x := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, ab_neg_neg]

private lemma altSign_map {A B : AbGrp} (φ : AbHom A B) (k : Nat) (x : A.Carrier) :
    φ.toFun (altSign k x) = altSign k (φ.toFun x) := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, φ.map_neg]

private lemma abSum_congr {A : AbGrp} {k : Nat} (f g : Fin k → A.Carrier)
    (h : ∀ i, f i = g i) : abSum f = abSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [abSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private lemma abSum_zero {A : AbGrp} (k : Nat) :
    abSum (fun _ : Fin k => A.zero) = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [abSum]
    rw [ih, A.add_zero]

private lemma abSum_add {A : AbGrp} {k : Nat} (f g : Fin k → A.Carrier) :
    abSum (fun i => A.add (f i) (g i)) = A.add (abSum f) (abSum g) := by
  induction k with
  | zero => exact (A.add_zero A.zero).symm
  | succ k ih =>
    dsimp [abSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc A.add (A.add (abSum fun i : Fin k => f i.castSucc) (abSum fun i : Fin k => g i.castSucc))
          (A.add (f ⟨k, Nat.lt_succ_self k⟩) (g ⟨k, Nat.lt_succ_self k⟩))
        = A.add (abSum fun i : Fin k => f i.castSucc)
            (A.add (abSum fun i : Fin k => g i.castSucc)
              (A.add (f ⟨k, Nat.lt_succ_self k⟩) (g ⟨k, Nat.lt_succ_self k⟩))) := A.add_assoc _ _ _
      _ = A.add (abSum fun i : Fin k => f i.castSucc)
            (A.add (f ⟨k, Nat.lt_succ_self k⟩)
              (A.add (abSum fun i : Fin k => g i.castSucc) (g ⟨k, Nat.lt_succ_self k⟩))) := by
          rw [← A.add_assoc (abSum fun i : Fin k => g i.castSucc),
            A.add_comm (abSum fun i : Fin k => g i.castSucc) (f ⟨k, Nat.lt_succ_self k⟩), A.add_assoc]
      _ = A.add (A.add (abSum fun i : Fin k => f i.castSucc) (f ⟨k, Nat.lt_succ_self k⟩))
            (A.add (abSum fun i : Fin k => g i.castSucc) (g ⟨k, Nat.lt_succ_self k⟩)) := (A.add_assoc _ _ _).symm

private lemma abSum_neg {A : AbGrp} {k : Nat} (f : Fin k → A.Carrier) :
    abSum (fun i => A.neg (f i)) = A.neg (abSum f) := by
  induction k with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
    dsimp [abSum]
    rw [ih (fun i => f i.castSucc), ab_neg_add]

private lemma abSum_map {A B : AbGrp} (φ : AbHom A B) {k : Nat} (f : Fin k → A.Carrier) :
    φ.toFun (abSum f) = abSum (fun i => φ.toFun (f i)) := by
  induction k with
  | zero => exact φ.map_zero
  | succ k ih =>
    dsimp [abSum]
    rw [φ.map_add, ih (fun i => f i.castSucc)]

private lemma abSum_altSign {A : AbGrp} (c : Nat) {k : Nat} (f : Fin k → A.Carrier) :
    altSign c (abSum f) = abSum (fun i => altSign c (f i)) := by
  unfold altSign
  by_cases h : c % 2 = 0
  · rw [if_pos h]
    apply abSum_congr
    intro i; rw [if_pos h]
  · rw [if_neg h, ← abSum_neg]
    apply abSum_congr
    intro i; rw [if_neg h]

private lemma abSum_triangle_cancel {A : AbGrp} :
    ∀ (m : Nat) (F : Fin (m + 1) → Fin m → A.Carrier),
      (∀ (i j : Fin m), i.val ≤ j.val → F j.succ i = A.neg (F i.castSucc j)) →
      abSum (fun j : Fin (m + 1) => abSum (fun i : Fin m => F j i)) = A.zero := by
  intro m
  induction m with
  | zero =>
    intro F _
    dsimp [abSum]
    exact A.zero_add A.zero
  | succ m ih =>
    intro F hF
    have hstep : abSum (fun j : Fin (m + 2) => abSum (fun i : Fin (m + 1) => F j i)) =
        A.add
          (abSum fun j : Fin (m + 1) =>
            A.add (abSum fun i : Fin m => F j.castSucc i.castSucc) (F j.castSucc ⟨m, Nat.lt_succ_self m⟩))
          (abSum fun i : Fin (m + 1) => F ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i) := rfl
    rw [hstep]
    have hsplit : abSum (fun j : Fin (m + 1) =>
        A.add (abSum fun i : Fin m => F j.castSucc i.castSucc) (F j.castSucc ⟨m, Nat.lt_succ_self m⟩)) =
        A.add (abSum fun j : Fin (m + 1) => abSum fun i : Fin m => F j.castSucc i.castSucc)
          (abSum fun j : Fin (m + 1) => F j.castSucc ⟨m, Nat.lt_succ_self m⟩) :=
      abSum_add _ _
    rw [hsplit]
    have hih : abSum (fun j : Fin (m + 1) => abSum fun i : Fin m => F j.castSucc i.castSucc) = A.zero :=
      ih (fun j i => F j.castSucc i.castSucc) (fun i j hij => hF i.castSucc j.castSucc hij)
    rw [hih, A.zero_add]
    have hneg : abSum (fun i : Fin (m + 1) => F ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i) =
        A.neg (abSum fun i : Fin (m + 1) => F i.castSucc ⟨m, Nat.lt_succ_self m⟩) := by
      rw [← abSum_neg]
      apply abSum_congr
      intro i
      exact hF i ⟨m, Nat.lt_succ_self m⟩ (Nat.le_of_lt_succ i.isLt)
    rw [hneg, ab_add_right_neg]

private lemma cochainDiff_sq {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    (X : C.Obj) (n : Nat) (x : (E.obj (iterObj T.G (n + 1) X)).Carrier) :
    cochainDiff T E X (n + 1) (cochainDiff T E X n x) =
      (E.obj (iterObj T.G (n + 3) X)).zero := by
  unfold cochainDiff
  have h1 : abSum (fun j : Fin (n + 3) =>
      altSign j.val ((E.map (faceMap T (n + 2) j X)).toFun
        (abSum fun i : Fin (n + 2) => altSign i.val ((E.map (faceMap T (n + 1) i X)).toFun x)))) =
      abSum (fun j : Fin (n + 3) =>
        abSum fun i : Fin (n + 2) =>
          altSign (j.val + i.val)
            ((E.map (C.comp (faceMap T (n + 1) i X) (faceMap T (n + 2) j X))).toFun x)) := by
    apply abSum_congr
    intro j
    rw [abSum_map, abSum_altSign]
    apply abSum_congr
    intro i
    rw [altSign_map, altSign_add, E.map_comp]
  rw [h1]
  apply abSum_triangle_cancel (n + 2)
  intro i j hij
  have hff := face_face T X (n + 1) i j hij
  rw [hff]
  have hval : j.succ.val + i.val = (i.castSucc.val + j.val) + 1 := by
    change (j.val + 1) + i.val = (i.val + j.val) + 1
    omega
  rw [hval, altSign_succ]

private lemma cochainDiff_nat {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (y : (E.obj (iterObj T.G (n + 1) Y)).Carrier) :
    (E.map (iterMap T.G (n + 2) f)).toFun (cochainDiff T E Y n y) =
      cochainDiff T E X n ((E.map (iterMap T.G (n + 1) f)).toFun y) := by
  unfold cochainDiff
  rw [abSum_map]
  apply abSum_congr
  intro i
  rw [altSign_map, ← E.map_comp, ← E.map_comp, faceMap_nat T f (n + 1) i]

-- ============================================================================
-- Section 3: Acyclicity on T-Projective Objects (G X)
-- ============================================================================

private lemma face_extraDegen_lt {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat) (i : Fin (m + 1)),
      C.comp (faceMap T (m + 1) i.castSucc (T.G.obj X)) (extraDegen T (m + 1) X) =
        C.comp (extraDegen T m X) (faceMap T m i (T.G.obj X)) := by
  intro m
  induction m with
  | zero =>
    intro i
    match i with
    | ⟨0, _⟩ => exact (T.eps_nat (T.delta X)).symm
  | succ m ih =>
    intro i
    match i with
    | ⟨0, _⟩ => exact (T.eps_nat (extraDegen T (m + 1) X)).symm
    | ⟨i + 1, hi⟩ =>
      change C.comp (T.G.map (faceMap T (m + 1) ⟨i, _⟩ (T.G.obj X))) (T.G.map (extraDegen T (m + 1) X)) =
        C.comp (T.G.map (extraDegen T m X)) (T.G.map (faceMap T m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (T.G.obj X)))
      rw [← T.G.map_comp, ← T.G.map_comp]
      exact congrArg T.G.map (ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private lemma face_extraDegen_last {C : Cat} (T : Comonad C) (X : C.Obj) :
    ∀ (m : Nat),
      C.comp (faceMap T m ⟨m, Nat.lt_succ_self m⟩ (T.G.obj X)) (extraDegen T m X) =
        C.id (iterObj T.G m (T.G.obj X)) := by
  intro m
  induction m with
  | zero => exact T.left_counit X
  | succ m ih =>
    exact (T.G.map_comp _ _).symm.trans ((congrArg T.G.map ih).trans (T.G.map_id _))

private lemma contracting_homotopy_eq {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    (X : C.Obj) (n : Nat) (x : (E.obj (iterObj T.G (n + 2) (T.G.obj X))).Carrier) :
    (E.obj (iterObj T.G (n + 2) (T.G.obj X))).add
      (contractingHomotopy T E X (n + 1) (cochainDiff T E (T.G.obj X) (n + 1) x))
      (cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x)) = x := by
  let A := E.obj (iterObj T.G (n + 2) (T.G.obj X))
  unfold contractingHomotopy cochainDiff
  rw [abSum_map, abSum_altSign]
  have hexpand : abSum (fun i : Fin (n + 3) =>
      altSign (n + 2) ((E.map (extraDegen T (n + 2) X)).toFun
        (altSign i.val ((E.map (faceMap T (n + 2) i (T.G.obj X))).toFun x)))) =
      A.add
        (abSum fun i : Fin (n + 2) =>
          altSign (n + 2) ((E.map (extraDegen T (n + 2) X)).toFun
            (altSign i.val ((E.map (faceMap T (n + 2) i.castSucc (T.G.obj X))).toFun x))))
        (altSign (n + 2) ((E.map (extraDegen T (n + 2) X)).toFun
          (altSign (n + 2) ((E.map (faceMap T (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ (T.G.obj X))).toFun x)))) := rfl
  rw [hexpand]
  have hlast : altSign (n + 2)
      ((E.map (extraDegen T (n + 2) X)).toFun
        (altSign (n + 2) ((E.map (faceMap T (n + 2) ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ (T.G.obj X))).toFun x))) = x := by
    rw [altSign_map, altSign_self, ← E.map_comp, face_extraDegen_last T X (n + 2), E.map_id]
  rw [hlast]
  have hrest : abSum (fun i : Fin (n + 2) =>
      altSign (n + 2) ((E.map (extraDegen T (n + 2) X)).toFun
        (altSign i.val ((E.map (faceMap T (n + 2) i.castSucc (T.G.obj X))).toFun x)))) =
      A.neg (abSum fun i : Fin (n + 2) =>
        altSign i.val ((E.map (faceMap T (n + 1) i (T.G.obj X))).toFun
          (altSign (n + 1) ((E.map (extraDegen T (n + 1) X)).toFun x)))) := by
    rw [← abSum_neg]
    apply abSum_congr
    intro i
    rw [altSign_map, altSign_map, altSign_add, altSign_add, ← E.map_comp, ← E.map_comp,
      face_extraDegen_lt T X (n + 1) i]
    have hval : n + 2 + i.val = (i.val + (n + 1)) + 1 := by omega
    rw [hval, altSign_succ]
  rw [hrest, A.add_comm (A.neg _), A.add_assoc, A.add_left_neg, A.add_zero]

private lemma zero_cocycle_factor {C : Cat} (T : Comonad C) (E : ContraAbFunctor C)
    (X : C.Obj) (x : (E.obj (iterObj T.G 1 (T.G.obj X))).Carrier)
    (h0 : cochainDiff T E (T.G.obj X) 0 x = (E.obj (iterObj T.G 2 (T.G.obj X))).zero) :
    x = (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x) := by
  let A2 := E.obj (iterObj T.G 2 (T.G.obj X))
  have hdiff : A2.add ((E.map (faceMap T 1 ⟨0, by decide⟩ (T.G.obj X))).toFun x)
      (A2.neg ((E.map (faceMap T 1 ⟨1, by decide⟩ (T.G.obj X))).toFun x)) = A2.zero := by
    have h := h0
    dsimp [cochainDiff, abSum, altSign] at h
    rw [A2.zero_add] at h
    exact h
  have heq : (E.map (T.eps (T.G.obj (T.G.obj X)))).toFun x =
      (E.map (T.G.map (T.eps (T.G.obj X)))).toFun x := by
    have h1 := congrArg (fun z => A2.add z ((E.map (faceMap T 1 ⟨1, by decide⟩ (T.G.obj X))).toFun x)) hdiff
    rw [A2.add_assoc, A2.add_left_neg, A2.add_zero, A2.zero_add] at h1
    exact h1
  let x' : (E.obj (T.G.obj (T.G.obj X))).Carrier := x
  have hL : (E.map (T.G.map (T.delta X))).toFun ((E.map (T.eps (T.G.obj (T.G.obj X)))).toFun x') =
      (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x') := by
    rw [← E.map_comp, ← T.eps_nat (T.delta X), E.map_comp]
  have hR : (E.map (T.G.map (T.delta X))).toFun ((E.map (T.G.map (T.eps (T.G.obj X)))).toFun x') = x' := by
    rw [← E.map_comp, ← T.G.map_comp, T.left_counit X, T.G.map_id, E.map_id]
  exact hR.symm.trans ((congrArg (E.map (T.G.map (T.delta X))).toFun heq).symm.trans hL)

-- ============================================================================
-- Section 4: Canonical Embedding of Classical Beck Modules
-- ============================================================================

private lemma beck_embed (C : Cat) (A : C.Obj) (M : BeckMod C A) :
    ∃ E : ContraAbFunctor (SliceCat C A), ∀ X : SliceObj C A, E.obj X = M.homGrp X := by
  refine ⟨{
    obj := M.homGrp
    map := fun {X Y} f =>
      { toFun := fun u => cast (M.homCarrier_eq X).symm ((SliceCat C A).comp (cast (M.homCarrier_eq Y) u) f)
        map_zero := M.precomp_zero f
        map_add := M.precomp_add f
        map_neg := M.precomp_neg f }
    map_id := fun (X : SliceObj C A) x => by
      dsimp only
      have h1 : (SliceCat C A).comp (cast (M.homCarrier_eq X) x) ((SliceCat C A).id X) =
          cast (M.homCarrier_eq X) x := (SliceCat C A).comp_id _
      have hcast2 : ∀ {α β : Type} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
        intro α β h a; cases h; rfl
      exact (congrArg (cast (M.homCarrier_eq X).symm) h1).trans (hcast2 (M.homCarrier_eq X) x)
    map_comp := fun {X Y Z : SliceObj C A} g f z => by
      dsimp only
      have h1 : (SliceCat C A).comp (cast (M.homCarrier_eq Z) z) ((SliceCat C A).comp g f) =
          (SliceCat C A).comp ((SliceCat C A).comp (cast (M.homCarrier_eq Z) z) g) f :=
        ((SliceCat C A).assoc _ _ _).symm
      have hcast : ∀ {α β : Type} (h : α = β) (a : β), cast h (cast h.symm a) = a := by
        intro α β h a; cases h; rfl
      have h2 : (SliceCat C A).comp ((SliceCat C A).comp (cast (M.homCarrier_eq Z) z) g) f =
          (SliceCat C A).comp (cast (M.homCarrier_eq Y) (cast (M.homCarrier_eq Y).symm
            ((SliceCat C A).comp (cast (M.homCarrier_eq Z) z) g))) f :=
        congrArg (fun k => (SliceCat C A).comp k f) (hcast (M.homCarrier_eq Y) _).symm
      exact congrArg (cast (M.homCarrier_eq X).symm) (h1.trans h2)
  }, fun _ => rfl⟩

-- ============================================================================
-- Section 5: Non-Abelian Witness (VeeCat)
-- ============================================================================

private lemma vee_no_internal_abgrp : InternalAbGrp VeeCat → False := by
  intro I
  obtain ⟨u1, _⟩ := I.term_uniq (1 : Fin 3)
  obtain ⟨u2, _⟩ := I.term_uniq (2 : Fin 3)
  have h1 : (1 : Fin 3) = I.term := by
    cases u1.down with
    | inl h => exact h
    | inr h => exact absurd h (by decide)
  have h2 : (2 : Fin 3) = I.term := by
    cases u2.down with
    | inl h => exact h
    | inr h => exact absurd h (by decide)
  exact absurd (h1.trans h2.symm) (by decide)

end OMA.S_mo_43259

theorem OMA.solution : type_of% @OMA.S_mo_43259.main :=
  ⟨fun _ T X =>
    ⟨OMA.S_mo_43259.face_face T X,
     OMA.S_mo_43259.degen_degen T X,
     OMA.S_mo_43259.face_degen_id T X,
     OMA.S_mo_43259.face_degen_lt T X,
     OMA.S_mo_43259.face_degen_gt T X⟩,
   fun _ T E =>
    ⟨OMA.S_mo_43259.cochainDiff_sq T E,
     fun f n y => OMA.S_mo_43259.cochainDiff_nat T E f n y⟩,
   fun _ T E X =>
    ⟨OMA.S_mo_43259.contracting_homotopy_eq T E X,
     OMA.S_mo_43259.zero_cocycle_factor T E X⟩,
   OMA.S_mo_43259.beck_embed,
   ⟨OMA.S_mo_43259.vee_no_internal_abgrp,
    by intro h; exact absurd (congrArg Fin.val h) (by decide),
    by decide,
    rfl⟩⟩
