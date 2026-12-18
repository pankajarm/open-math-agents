import OMAStatements.S_mo_275245

namespace OMA.S_mo_275245

-- ============================================================================
-- Section 0: Basic AddCommGroup & evalFree helpers
-- ============================================================================

private lemma add_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by rw [← hf 0 0, add_zero, add_zero]
  exact add_left_cancel h

private lemma evalFree_append {Ob G : Type} [AddCommGroup G] (φ : Ob → G)
    (l1 l2 : List (Int × Ob)) :
    evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, evalFree, zero_add]
  | cons a as ih => simp only [List.cons_append, evalFree, ih, add_assoc]

private lemma my_neg_add {G : Type} [AddCommGroup G] (u v : G) : -(u + v) = -u + -v := by
  rw [neg_add_rev, add_comm]

private lemma my_neg_zero {G : Type} [AddCommGroup G] : -(0 : G) = 0 :=
  (eq_neg_of_add_eq_zero_left (add_zero (0 : G))).symm

private lemma zsmulGroup_neg {G : Type} [AddCommGroup G] (c : Int) (g : G) :
    zsmulGroup (-c) g = -zsmulGroup c g := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => exact my_neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change nsmulGroup (n + 1) g = -(-(nsmulGroup (n + 1) g))
    exact (neg_neg _).symm

private lemma evalFree_negFree {Ob G : Type} [AddCommGroup G] (φ : Ob → G)
    (l : List (Int × Ob)) :
    evalFree φ (negFree l) = -evalFree φ l := by
  induction l with
  | nil => exact my_neg_zero.symm
  | cons a as ih =>
    simp only [negFree, evalFree, ih, zsmulGroup_neg, my_neg_add]

-- ============================================================================
-- Section 1: Part (1) — Twisted-complex cones & contractibility of Cone(id_A)
-- ============================================================================

private lemma part1 :
    ((∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
        (dA : A → A) (dB : B → B) (f : A → B),
        (∀ x y, dA (x + y) = dA x + dA y) →
        (∀ x y, dB (x + y) = dB x + dB y) →
        (∀ x y, f (x + y) = f x + f y) →
        ((∀ p : A × B, coneDiff dA dB f (coneDiff dA dB f p) = (0, 0)) ↔
          ((∀ a, dA (dA a) = 0) ∧ (∀ b, dB (dB b) = 0) ∧ (∀ a, f (dA a) + dB (f a) = 0)))) ∧
     (∀ (A : Type) [AddCommGroup A] (dA : A → A),
        (∀ x y, dA (x + y) = dA x + dA y) →
        ∀ p : A × A,
          let δ := coneDiff (fun a => -dA a) dA (fun a => a)
          (δ (coneIdHomotopy p)).1 + (coneIdHomotopy (δ p)).1 = p.1 ∧
          (δ (coneIdHomotopy p)).2 + (coneIdHomotopy (δ p)).2 = p.2)) := by
  constructor
  · intro A B _ _ dA dB f hdA hdB hf
    have hdA0 : dA 0 = 0 := add_map_zero dA hdA
    have hdB0 : dB 0 = 0 := add_map_zero dB hdB
    have hf0 : f 0 = 0 := add_map_zero f hf
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro a
        have ha := h (a, 0)
        simp only [coneDiff, Prod.mk.injEq] at ha
        exact ha.1
      · intro b
        have hb := h (0, b)
        simp only [coneDiff, Prod.mk.injEq, hdA0, hf0, zero_add] at hb
        exact hb.2
      · intro a
        have ha := h (a, 0)
        simp only [coneDiff, Prod.mk.injEq, hdB0, add_zero] at ha
        exact ha.2
    · rintro ⟨hA, hB, hfAB⟩ ⟨a, b⟩
      simp only [coneDiff, Prod.mk.injEq, hdB, hA, hB, add_zero, hfAB, and_self]
  · intro A _ dA hdA ⟨a, b⟩
    have hdA0 : dA 0 = 0 := add_map_zero dA hdA
    simp only [coneDiff, coneIdHomotopy, hdA0, add_zero]
    constructor
    · rw [add_comm a (dA b), ← add_assoc, neg_add_cancel, zero_add]
    · trivial

-- ============================================================================
-- Section 2: Part (2) — Abelian group structure & universal property of K₀
-- ============================================================================

private lemma k0Add_assoc {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (x y z : K0 Ob Cone) : k0Add (k0Add x y) z = k0Add x (k0Add y z) := by
  induction x using Quot.ind with | _ lx =>
  induction y using Quot.ind with | _ ly =>
  induction z using Quot.ind with | _ lz =>
  exact Quot.sound (fun G _ φ _ => by
    simp only [evalFree_append, add_assoc])

private lemma k0Add_comm {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (x y : K0 Ob Cone) : k0Add x y = k0Add y x := by
  induction x using Quot.ind with | _ lx =>
  induction y using Quot.ind with | _ ly =>
  exact Quot.sound (fun G _ φ _ => by
    simp only [evalFree_append, add_comm])

private lemma k0Zero_add {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (x : K0 Ob Cone) : k0Add k0Zero x = x := by
  induction x using Quot.ind with | _ lx =>
  exact Quot.sound (fun G _ φ _ => by
    simp only [List.nil_append])

private lemma k0Add_zero {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (x : K0 Ob Cone) : k0Add x k0Zero = x := by
  rw [k0Add_comm, k0Zero_add]

private lemma k0Neg_add {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (x : K0 Ob Cone) : k0Add (k0Neg x) x = k0Zero := by
  induction x using Quot.ind with | _ lx =>
  exact Quot.sound (fun G _ φ _ => by
    simp only [evalFree_append, evalFree_negFree, neg_add_cancel, evalFree])

private lemma k0Class_cone {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (A B C : Ob) (h : Cone A B C) :
    k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B) := by
  exact Quot.sound (fun G _ φ hφ => by
    simp only [evalFree_append, evalFree, zsmulGroup, nsmulGroup, zero_add, add_zero, hφ A B C h])

private lemma k0Lift_class {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x : Ob) :
    k0Lift φ hφ (k0Class x) = φ x := by
  simp only [k0Lift, k0Class, evalFree, zsmulGroup, nsmulGroup, zero_add, add_zero]

private lemma k0Lift_add {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x y : K0 Ob Cone) :
    k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y := by
  induction x using Quot.ind with | _ lx =>
  induction y using Quot.ind with | _ ly =>
  exact evalFree_append φ lx ly

private lemma k0Lift_unique {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B)
    (ψ : K0 Ob Cone → G)
    (hcls : ∀ x : Ob, ψ (k0Class x) = φ x)
    (hadd : ∀ x y, ψ (k0Add x y) = ψ x + ψ y)
    (hneg : ∀ x, ψ (k0Neg x) = -ψ x)
    (hzero : ψ k0Zero = 0)
    (u : K0 Ob Cone) : ψ u = k0Lift φ hφ u := by
  let mk (l : List (Int × Ob)) : K0 Ob Cone := Quot.mk (K0Rel Ob Cone) l
  have hnsmul : ∀ (n : Nat) (x : Ob),
      ψ (mk [(Int.ofNat n, x)]) = nsmulGroup n (φ x) := by
    intro n x
    induction n with
    | zero =>
      have h0 : mk [(Int.ofNat 0, x)] = k0Zero :=
        Quot.sound (fun H _ f _ => by simp only [evalFree, zsmulGroup, nsmulGroup, add_zero])
      rw [h0, hzero]; rfl
    | succ n ih =>
      have h1 : mk [(Int.ofNat (n + 1), x)] = k0Add (mk [(Int.ofNat n, x)]) (k0Class x) :=
        Quot.sound (fun H _ f _ => by
          simp only [evalFree_append, evalFree, zsmulGroup, nsmulGroup, zero_add, add_zero])
      rw [h1, hadd, ih, hcls]; rfl
  have hzsmul : ∀ (c : Int) (x : Ob),
      ψ (mk [(c, x)]) = zsmulGroup c (φ x) := by
    intro c x
    cases c with
    | ofNat n => exact hnsmul n x
    | negSucc n =>
      have h1 : mk [(Int.negSucc n, x)] = k0Neg (mk [(Int.ofNat (n + 1), x)]) :=
        Quot.sound (fun H _ f _ => by
          simp only [evalFree, negFree, zsmulGroup, nsmulGroup, add_zero]; rfl)
      rw [h1, hneg, hnsmul]; rfl
  refine Quot.ind (β := fun v => ψ v = k0Lift φ hφ v) (fun l => ?_) u
  induction l with
  | nil => exact hzero
  | cons p ps ih =>
    rcases p with ⟨c, x⟩
    have hcons : mk ((c, x) :: ps) = k0Add (mk [(c, x)]) (mk ps) := rfl
    change ψ (mk ((c, x) :: ps)) = k0Lift φ hφ (mk ((c, x) :: ps))
    rw [hcons, hadd, hzsmul, ih]
    rfl

private lemma part2 (Ob : Type) (Cone : Ob → Ob → Ob → Prop) :
    (∀ x y z : K0 Ob Cone, k0Add (k0Add x y) z = k0Add x (k0Add y z)) ∧
    (∀ x y : K0 Ob Cone, k0Add x y = k0Add y x) ∧
    (∀ x : K0 Ob Cone, k0Add k0Zero x = x ∧ k0Add (k0Neg x) x = k0Zero) ∧
    (∀ A B C : Ob, Cone A B C → k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B)) ∧
    (∀ (shift : Ob → Ob) (Z : Ob),
      Cone Z Z Z → (∀ A, Cone A (shift A) Z) →
      ∀ A, k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A)) ∧
    (∀ (G : Type) [AddCommGroup G] (φ : Ob → G)
      (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B),
      (∀ x : Ob, k0Lift φ hφ (k0Class x) = φ x) ∧
      (∀ x y : K0 Ob Cone, k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y) ∧
      (∀ (ψ : K0 Ob Cone → G),
        (∀ x : Ob, ψ (k0Class x) = φ x) →
        (∀ x y, ψ (k0Add x y) = ψ x + ψ y) →
        (∀ x, ψ (k0Neg x) = -ψ x) →
        ψ k0Zero = 0 →
        ∀ u, ψ u = k0Lift φ hφ u)) := by
  refine ⟨k0Add_assoc, k0Add_comm, fun x => ⟨k0Zero_add x, k0Neg_add x⟩, k0Class_cone, ?_, ?_⟩
  · intro shift Z hZ hsh A
    have hZ0 : k0Class (Cone := Cone) Z = k0Zero :=
      Quot.sound (fun G _ φ hφ => by
        have h1 : φ Z = φ Z + φ Z := hφ Z Z Z hZ
        have h2 : φ Z + 0 = φ Z + φ Z := by rw [add_zero]; exact h1
        have h3 : φ Z = 0 := (add_left_cancel h2).symm
        simp only [evalFree, zsmulGroup, nsmulGroup, zero_add, add_zero, h3])
    have hsum : k0Add (k0Class (Cone := Cone) A) (k0Class (Cone := Cone) (shift A)) = k0Zero := by
      rw [← k0Class_cone A (shift A) Z (hsh A), hZ0]
    calc k0Class (Cone := Cone) (shift A)
        = k0Add k0Zero (k0Class (shift A)) := (k0Zero_add _).symm
      _ = k0Add (k0Add (k0Neg (k0Class A)) (k0Class A)) (k0Class (shift A)) := by rw [k0Neg_add]
      _ = k0Add (k0Neg (k0Class A)) (k0Add (k0Class A) (k0Class (shift A))) := k0Add_assoc _ _ _
      _ = k0Add (k0Neg (k0Class A)) k0Zero := by rw [hsum]
      _ = k0Neg (k0Class A) := k0Add_zero _
  · intro G _ φ hφ
    exact ⟨k0Lift_class φ hφ, k0Lift_add φ hφ, k0Lift_unique φ hφ⟩

-- ============================================================================
-- Section 3: Part (3) — Canonical unital ring homomorphism Φ
-- ============================================================================

local instance k0AddCommGroup (Ob : Type) (Cone : Ob → Ob → Ob → Prop) : AddCommGroup (K0 Ob Cone) where
  add := k0Add
  add_assoc := k0Add_assoc
  zero := k0Zero
  zero_add := k0Zero_add
  add_zero := k0Add_zero
  nsmul := k0Nsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := k0Neg
  zsmul := fun z x => match z with
    | Int.ofNat n => k0Nsmul n x
    | Int.negSucc n => k0Neg (k0Nsmul (n + 1) x)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := k0Neg_add
  add_comm := k0Add_comm

local instance funAddCommGroup (α G : Type) [AddCommGroup G] : AddCommGroup (α → G) where
  add f g x := f x + g x
  add_assoc f g h := funext fun x => add_assoc (f x) (g x) (h x)
  zero _ := 0
  zero_add f := funext fun x => zero_add (f x)
  add_zero f := funext fun x => add_zero (f x)
  nsmul n f x := nsmulGroup n (f x)
  nsmul_zero f := funext fun _ => rfl
  nsmul_succ n f := funext fun _ => rfl
  neg f x := -(f x)
  zsmul z f x := zsmulGroup z (f x)
  zsmul_zero' f := funext fun _ => rfl
  zsmul_succ' n f := funext fun _ => rfl
  zsmul_neg' n f := funext fun _ => rfl
  neg_add_cancel f := funext fun x => neg_add_cancel (f x)
  add_comm f g := funext fun x => add_comm (f x) (g x)

private lemma k0Lift_neg {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x : K0 Ob Cone) :
    k0Lift φ hφ (k0Neg x) = -k0Lift φ hφ x := by
  refine Quot.ind (β := fun v => k0Lift φ hφ (k0Neg v) = -k0Lift φ hφ v) (fun lx => ?_) x
  exact evalFree_negFree φ lx

private lemma k0_eq_of_hom {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (ψ : K0 Ob Cone → K0 Ob Cone)
    (hcls : ∀ x, ψ (k0Class x) = k0Class x)
    (hadd : ∀ x y, ψ (k0Add x y) = k0Add (ψ x) (ψ y))
    (hneg : ∀ x, ψ (k0Neg x) = k0Neg (ψ x))
    (hzero : ψ k0Zero = k0Zero)
    (u : K0 Ob Cone) : ψ u = u := by
  have h1 := k0Lift_unique (fun x => k0Class (Cone := Cone) x) (fun A B C h => k0Class_cone A B C h)
    ψ hcls hadd hneg hzero u
  have h2 := k0Lift_unique (fun x => k0Class (Cone := Cone) x) (fun A B C h => k0Class_cone A B C h)
    id (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl u
  exact h1.trans h2.symm

private lemma part3 (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
    (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb)
    (hsys : IsExactEndoSystem Cone FunCone apply idFun comp) :
    ∃ (act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone)
      (k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone),
      (∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X)) ∧
      (∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G)) ∧
      (∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y)) ∧
      (∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x)) ∧
      (∀ x, act (k0Class idFun) x = x) ∧
      (∀ α β x, act (k0Comp α β) x = act α (act β x)) ∧
      (∀ (shiftFun : FunOb) (Z : Ob),
        Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
        ∀ x, act (k0Class shiftFun) x = k0Neg x) ∧
      (∀ x : K0 Ob Cone,
        (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
        ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero) := by
  rcases hsys with ⟨h_exact, h_funCone, h_id, h_comp, h_compL, h_compR⟩
  -- Action of a single endofunctor F on K0 Ob Cone
  let applyK0 (F : FunOb) : K0 Ob Cone → K0 Ob Cone :=
    k0Lift (fun X => k0Class (Cone := Cone) (apply F X))
      (fun A B C h => k0Class_cone _ _ _ (h_exact F A B C h))
  have h_applyK0_cone : ∀ F G H, FunCone F G H → applyK0 H = applyK0 F + applyK0 G := by
    intro F G H hFGH
    funext x
    change applyK0 H x = k0Add (applyK0 F x) (applyK0 G x)
    refine (k0Lift_unique (fun X => k0Class (Cone := Cone) (apply H X))
      (fun A B C h => k0Class_cone _ _ _ (h_exact H A B C h))
      (fun u => k0Add (applyK0 F u) (applyK0 G u)) ?_ ?_ ?_ ?_ x).symm
    · intro X
      change k0Add (k0Class (apply F X)) (k0Class (apply G X)) = k0Class (apply H X)
      exact (k0Class_cone _ _ _ (h_funCone F G H hFGH X)).symm
    · intro u v
      change k0Add (applyK0 F (k0Add u v)) (applyK0 G (k0Add u v)) =
        k0Add (k0Add (applyK0 F u) (applyK0 G u)) (k0Add (applyK0 F v) (applyK0 G v))
      have hF : applyK0 F (k0Add u v) = k0Add (applyK0 F u) (applyK0 F v) := k0Lift_add _ _ u v
      have hG : applyK0 G (k0Add u v) = k0Add (applyK0 G u) (applyK0 G v) := k0Lift_add _ _ u v
      rw [hF, hG, k0Add_assoc, k0Add_assoc]
      congr 1
      rw [← k0Add_assoc (applyK0 F v), k0Add_comm (applyK0 F v) (applyK0 G u), k0Add_assoc]
    · intro u
      change k0Add (applyK0 F (k0Neg u)) (applyK0 G (k0Neg u)) =
        k0Neg (k0Add (applyK0 F u) (applyK0 G u))
      have hF : applyK0 F (k0Neg u) = k0Neg (applyK0 F u) := k0Lift_neg _ _ u
      have hG : applyK0 G (k0Neg u) = k0Neg (applyK0 G u) := k0Lift_neg _ _ u
      rw [hF, hG]
      exact (my_neg_add (G := K0 Ob Cone) (applyK0 F u) (applyK0 G u)).symm
    · change k0Add k0Zero k0Zero = k0Zero
      exact k0Zero_add k0Zero
  let act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone :=
    k0Lift applyK0 h_applyK0_cone
  -- Composition on K0 FunOb FunCone
  let compK0 (F : FunOb) : K0 FunOb FunCone → K0 FunOb FunCone :=
    k0Lift (fun G => k0Class (Cone := FunCone) (comp F G))
      (fun G1 G2 G3 h => k0Class_cone _ _ _ (h_compR F G1 G2 G3 h))
  have h_compK0_cone : ∀ F1 F2 F3, FunCone F1 F2 F3 → compK0 F3 = compK0 F1 + compK0 F2 := by
    intro F1 F2 F3 hF
    funext β
    change compK0 F3 β = k0Add (compK0 F1 β) (compK0 F2 β)
    refine (k0Lift_unique (fun G => k0Class (Cone := FunCone) (comp F3 G))
      (fun G1 G2 G3 h => k0Class_cone _ _ _ (h_compR F3 G1 G2 G3 h))
      (fun u => k0Add (compK0 F1 u) (compK0 F2 u)) ?_ ?_ ?_ ?_ β).symm
    · intro G
      change k0Add (k0Class (comp F1 G)) (k0Class (comp F2 G)) = k0Class (comp F3 G)
      exact (k0Class_cone _ _ _ (h_compL F1 F2 F3 G hF)).symm
    · intro u v
      change k0Add (compK0 F1 (k0Add u v)) (compK0 F2 (k0Add u v)) =
        k0Add (k0Add (compK0 F1 u) (compK0 F2 u)) (k0Add (compK0 F1 v) (compK0 F2 v))
      have h1 : compK0 F1 (k0Add u v) = k0Add (compK0 F1 u) (compK0 F1 v) := k0Lift_add _ _ u v
      have h2 : compK0 F2 (k0Add u v) = k0Add (compK0 F2 u) (compK0 F2 v) := k0Lift_add _ _ u v
      rw [h1, h2, k0Add_assoc, k0Add_assoc]
      congr 1
      rw [← k0Add_assoc (compK0 F1 v), k0Add_comm (compK0 F1 v) (compK0 F2 u), k0Add_assoc]
    · intro u
      change k0Add (compK0 F1 (k0Neg u)) (compK0 F2 (k0Neg u)) =
        k0Neg (k0Add (compK0 F1 u) (compK0 F2 u))
      have h1 : compK0 F1 (k0Neg u) = k0Neg (compK0 F1 u) := k0Lift_neg _ _ u
      have h2 : compK0 F2 (k0Neg u) = k0Neg (compK0 F2 u) := k0Lift_neg _ _ u
      rw [h1, h2]
      exact (my_neg_add (G := K0 FunOb FunCone) (compK0 F1 u) (compK0 F2 u)).symm
    · change k0Add k0Zero k0Zero = k0Zero
      exact k0Zero_add k0Zero
  let k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone :=
    k0Lift compK0 h_compK0_cone
  have hact_cls : ∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X) := by
    intro F X
    change (k0Lift applyK0 h_applyK0_cone (k0Class F)) (k0Class X) = k0Class (apply F X)
    rw [k0Lift_class]
    exact k0Lift_class _ _ X
  have hcomp_cls : ∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G) := by
    intro F G
    change (k0Lift compK0 h_compK0_cone (k0Class F)) (k0Class G) = k0Class (comp F G)
    rw [k0Lift_class]
    exact k0Lift_class _ _ G
  have hact_addR : ∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y) := by
    intro α x y
    have h1 : ∀ l : List (Int × FunOb),
        (evalFree applyK0 l) (k0Add x y) = k0Add ((evalFree applyK0 l) x) ((evalFree applyK0 l) y) := by
      intro l
      induction l with
      | nil => exact (k0Zero_add k0Zero).symm
      | cons p ps ih =>
        rcases p with ⟨c, F⟩
        change k0Add (zsmulGroup c (applyK0 F) (k0Add x y)) (evalFree applyK0 ps (k0Add x y)) =
          k0Add (k0Add (zsmulGroup c (applyK0 F) x) (evalFree applyK0 ps x))
            (k0Add (zsmulGroup c (applyK0 F) y) (evalFree applyK0 ps y))
        have hF : applyK0 F (k0Add x y) = k0Add (applyK0 F x) (applyK0 F y) := k0Lift_add _ _ x y
        have hns : ∀ n : Nat, nsmulGroup n (applyK0 F) (k0Add x y) =
            k0Add (nsmulGroup n (applyK0 F) x) (nsmulGroup n (applyK0 F) y) := by
          intro n
          induction n with
          | zero => exact (k0Zero_add k0Zero).symm
          | succ n ihn =>
            change k0Add (nsmulGroup n (applyK0 F) (k0Add x y)) (applyK0 F (k0Add x y)) =
              k0Add (k0Add (nsmulGroup n (applyK0 F) x) (applyK0 F x))
                (k0Add (nsmulGroup n (applyK0 F) y) (applyK0 F y))
            rw [ihn, hF, k0Add_assoc, k0Add_assoc]
            congr 1
            rw [← k0Add_assoc (nsmulGroup n (applyK0 F) y),
              k0Add_comm (nsmulGroup n (applyK0 F) y) (applyK0 F x), k0Add_assoc]
        have hzs : zsmulGroup c (applyK0 F) (k0Add x y) =
            k0Add (zsmulGroup c (applyK0 F) x) (zsmulGroup c (applyK0 F) y) := by
          cases c with
          | ofNat n => exact hns n
          | negSucc n =>
            change k0Neg (nsmulGroup (n + 1) (applyK0 F) (k0Add x y)) =
              k0Add (k0Neg (nsmulGroup (n + 1) (applyK0 F) x))
                (k0Neg (nsmulGroup (n + 1) (applyK0 F) y))
            rw [hns (n + 1)]
            exact my_neg_add (G := K0 Ob Cone) _ _
        rw [hzs, ih, k0Add_assoc, k0Add_assoc]
        congr 1
        rw [← k0Add_assoc (zsmulGroup c (applyK0 F) y),
          k0Add_comm (zsmulGroup c (applyK0 F) y) (evalFree applyK0 ps x), k0Add_assoc]
    exact Quot.ind (β := fun v => act v (k0Add x y) = k0Add (act v x) (act v y)) h1 α
  have hact_addL : ∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x) := by
    intro α β x
    have h := congrFun (k0Lift_add applyK0 h_applyK0_cone α β) x
    exact h
  have hact_zeroL : ∀ x, act k0Zero x = k0Zero := fun _ => rfl
  have hact_negL : ∀ α x, act (k0Neg α) x = k0Neg (act α x) := by
    intro α x
    exact congrFun (k0Lift_neg applyK0 h_applyK0_cone α) x
  have hact_id : ∀ x, act (k0Class idFun) x = x := by
    intro x
    have h0 : act (k0Class idFun) = applyK0 idFun := k0Lift_class applyK0 h_applyK0_cone idFun
    rw [h0]
    refine (k0Lift_unique (fun X => k0Class (Cone := Cone) (apply idFun X))
      (fun A B C h => k0Class_cone _ _ _ (h_exact idFun A B C h))
      id ?_ ?_ ?_ rfl x).symm
    · intro X; exact (congrArg k0Class (h_id X)).symm
    · intro u v; rfl
    · intro u; rfl
  have hact_comp : ∀ α β x, act (k0Comp α β) x = act α (act β x) := by
    intro α β x
    -- Fix β and x, prove by universal property in α
    have h_step : ∀ F : FunOb, act (k0Comp (k0Class F) β) x = act (k0Class F) (act β x) := by
      intro F
      rw [show k0Comp (k0Class F) = compK0 F from k0Lift_class compK0 h_compK0_cone F,
          show act (k0Class F) = applyK0 F from k0Lift_class applyK0 h_applyK0_cone F]
      -- Prove by universal property in β
      have h_inner : ∀ G : FunOb, act (compK0 F (k0Class G)) x = applyK0 F (act (k0Class G) x) := by
        intro G
        rw [show compK0 F (k0Class G) = k0Class (comp F G) from k0Lift_class _ _ G,
            show act (k0Class (comp F G)) = applyK0 (comp F G) from k0Lift_class applyK0 h_applyK0_cone (comp F G),
            show act (k0Class G) = applyK0 G from k0Lift_class applyK0 h_applyK0_cone G]
        refine (k0Lift_unique (fun X => k0Class (Cone := Cone) (apply (comp F G) X))
          (fun A B C h => k0Class_cone _ _ _ (h_exact (comp F G) A B C h))
          (fun u => applyK0 F (applyK0 G u)) ?_ ?_ ?_ ?_ x).symm
        · intro X
          dsimp only [applyK0]
          rw [k0Lift_class, k0Lift_class, h_comp F G X]
        · intro u v; dsimp only [applyK0]; rw [k0Lift_add]; exact k0Lift_add _ _ _ _
        · intro u; dsimp only [applyK0]; rw [k0Lift_neg]; exact k0Lift_neg _ _ _
        · rfl
      have h_eq : ∀ u, act (compK0 F u) x =
          k0Lift (fun G => applyK0 F (act (k0Class G) x))
            (fun G1 G2 G3 hG => by
              rw [show act (k0Class G3) = applyK0 G3 from k0Lift_class applyK0 h_applyK0_cone G3,
                  show act (k0Class G1) = applyK0 G1 from k0Lift_class applyK0 h_applyK0_cone G1,
                  show act (k0Class G2) = applyK0 G2 from k0Lift_class applyK0 h_applyK0_cone G2]
              rw [h_applyK0_cone G1 G2 G3 hG]
              exact k0Lift_add _ _ _ _) u := by
        intro u
        exact k0Lift_unique _ _ (fun u => act (compK0 F u) x)
          (fun G => h_inner G)
          (fun u v => by dsimp only [compK0]; rw [k0Lift_add]; exact hact_addL _ _ x)
          (fun u => by dsimp only [compK0]; rw [k0Lift_neg]; exact hact_negL _ x)
          rfl u
      have h_eq2 : ∀ u, applyK0 F (act u x) =
          k0Lift (fun G => applyK0 F (act (k0Class G) x))
            (fun G1 G2 G3 hG => by
              rw [show act (k0Class G3) = applyK0 G3 from k0Lift_class applyK0 h_applyK0_cone G3,
                  show act (k0Class G1) = applyK0 G1 from k0Lift_class applyK0 h_applyK0_cone G1,
                  show act (k0Class G2) = applyK0 G2 from k0Lift_class applyK0 h_applyK0_cone G2]
              rw [h_applyK0_cone G1 G2 G3 hG]
              exact k0Lift_add _ _ _ _) u := by
        intro u
        exact k0Lift_unique _ _ (fun u => applyK0 F (act u x))
          (fun _ => rfl)
          (fun u v => by dsimp only [applyK0]; rw [hact_addL, k0Lift_add])
          (fun u => by dsimp only [applyK0]; rw [hact_negL, k0Lift_neg])
          rfl u
      rw [h_eq β, h_eq2 β]
    -- Now compare α ↦ act (k0Comp α β) x and α ↦ act α (act β x)
    have h_l : ∀ u, act (k0Comp u β) x =
        k0Lift (fun F => act (k0Class F) (act β x))
          (fun F1 F2 F3 hF => by
            rw [show act (k0Class F3) = applyK0 F3 from k0Lift_class applyK0 h_applyK0_cone F3,
                show act (k0Class F1) = applyK0 F1 from k0Lift_class applyK0 h_applyK0_cone F1,
                show act (k0Class F2) = applyK0 F2 from k0Lift_class applyK0 h_applyK0_cone F2]
            exact congrFun (h_applyK0_cone F1 F2 F3 hF) (act β x)) u := by
      intro u
      exact k0Lift_unique _ _ (fun u => act (k0Comp u β) x)
        (fun F => h_step F)
        (fun u v => by
          have hc : k0Comp (k0Add u v) β = k0Add (k0Comp u β) (k0Comp v β) :=
            congrFun (k0Lift_add compK0 h_compK0_cone u v) β
          rw [hc, hact_addL]; rfl)
        (fun u => by
          have hc : k0Comp (k0Neg u) β = k0Neg (k0Comp u β) :=
            congrFun (k0Lift_neg compK0 h_compK0_cone u) β
          rw [hc, hact_negL]; rfl)
        rfl u
    have h_r : ∀ u, act u (act β x) =
        k0Lift (fun F => act (k0Class F) (act β x))
          (fun F1 F2 F3 hF => by
            rw [show act (k0Class F3) = applyK0 F3 from k0Lift_class applyK0 h_applyK0_cone F3,
                show act (k0Class F1) = applyK0 F1 from k0Lift_class applyK0 h_applyK0_cone F1,
                show act (k0Class F2) = applyK0 F2 from k0Lift_class applyK0 h_applyK0_cone F2]
            exact congrFun (h_applyK0_cone F1 F2 F3 hF) (act β x)) u := by
      intro u
      exact k0Lift_unique _ _ (fun u => act u (act β x))
        (fun _ => rfl)
        (fun u v => hact_addL u v (act β x))
        (fun u => hact_negL u (act β x))
        rfl u
    rw [h_l α, h_r α]
  refine ⟨act, k0Comp, hact_cls, hcomp_cls, hact_addR, hact_addL, hact_id, hact_comp, ?_, ?_⟩
  · intro shiftFun Z hZ hsh x
    have hsh_cls : ∀ X, k0Class (Cone := Cone) (apply shiftFun X) = k0Neg (k0Class X) :=
      (part2 Ob Cone).2.2.2.2.1 (apply shiftFun) Z hZ hsh
    rw [show act (k0Class shiftFun) = applyK0 shiftFun from k0Lift_class applyK0 h_applyK0_cone shiftFun]
    refine (k0Lift_unique (fun X => k0Class (Cone := Cone) (apply shiftFun X))
      (fun A B C h => k0Class_cone _ _ _ (h_exact shiftFun A B C h))
      k0Neg ?_ ?_ ?_ ?_ x).symm
    · intro X; exact (hsh_cls X).symm
    · intro u v; exact my_neg_add (G := K0 Ob Cone) u v
    · intro u; rfl
    · rfl
  · intro x hx n hn hzero
    have hact_nsmul : ∀ k : Nat, act (k0Nsmul k (k0Class idFun)) x = k0Nsmul k x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [k0Nsmul]
        rw [hact_addL, ih, hact_id]
    have h1 : k0Nsmul n x = k0Zero := by
      rw [← hact_nsmul n, hzero]
      exact hact_zeroL x
    exact hx n hn h1

-- ============================================================================
-- Section 4: Part (4) — Exact matrix-ring realization for Perf(k^r)
-- ============================================================================

private lemma sumFinNat_add (r : Nat) (f g : Fin r → Nat) :
    sumFinNat r (fun i => f i + g i) = sumFinNat r f + sumFinNat r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumFinNat]
    rw [ih]
    omega

private lemma sumFinNat_mul_left (r : Nat) (c : Nat) (f : Fin r → Nat) :
    c * sumFinNat r f = sumFinNat r (fun i => c * f i) := by
  induction r with
  | zero => simp [sumFinNat]
  | succ r ih =>
    simp only [sumFinNat, Nat.mul_add, ih]

private lemma sumFinNat_mul_right (r : Nat) (f : Fin r → Nat) (c : Nat) :
    sumFinNat r f * c = sumFinNat r (fun i => f i * c) := by
  induction r with
  | zero => simp [sumFinNat]
  | succ r ih =>
    simp only [sumFinNat, Nat.add_mul, ih]

private lemma sumFinNat_comm (r s : Nat) (f : Fin r → Fin s → Nat) :
    sumFinNat r (fun i => sumFinNat s (fun j => f i j)) =
      sumFinNat s (fun j => sumFinNat r (fun i => f i j)) := by
  induction r with
  | zero =>
    simp only [sumFinNat]
    induction s with
    | zero => rfl
    | succ s ihs =>
      simp only [sumFinNat, Nat.add_zero]
      exact ihs (fun i j => f i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
  | succ r ih =>
    simp only [sumFinNat, ih, ← sumFinNat_add]

private lemma sumFinNat_ite_eq (r : Nat) (i : Fin r) (f : Fin r → Nat) :
    sumFinNat r (fun j => (if i = j then 1 else 0) * f j) = f i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    simp only [sumFinNat]
    by_cases h : i.val < r
    · have hne : i ≠ ⟨r, Nat.lt_succ_self r⟩ := by
        intro heq; rw [heq] at h; exact Nat.lt_irrefl r h
      have h1 : (if i = ⟨r, Nat.lt_succ_self r⟩ then 1 else 0) * f ⟨r, Nat.lt_succ_self r⟩ = 0 := by
        simp [hne]
      rw [h1, Nat.add_zero]
      have h2 := ih ⟨i.val, h⟩ (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have heq_fn : (fun j : Fin r =>
          (if i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then 1 else 0) * f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          (fun j : Fin r => (if (⟨i.val, h⟩ : Fin r) = j then 1 else 0) * f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
        funext j
        have hiff : (i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ↔ ((⟨i.val, h⟩ : Fin r) = j) := by
          constructor
          · intro hij; exact Fin.ext (congrArg (Fin.val : Fin (r + 1) → Nat) hij)
          · intro hij; exact Fin.ext (congrArg (Fin.val : Fin r → Nat) hij)
        by_cases hc : (⟨i.val, h⟩ : Fin r) = j
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
      rw [heq_fn, h2]
    · have hi : i = ⟨r, Nat.lt_succ_self r⟩ := by
        apply Fin.ext; dsimp; have := i.isLt; omega
      have hzero : sumFinNat r (fun j : Fin r =>
          (if i = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then 1 else 0) * f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by
        have hfn : ∀ (m : Nat) (g : Fin m → Nat), (∀ j, g j = 0) → sumFinNat m g = 0 := by
          intro m g hg
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [sumFinNat, hg, Nat.add_zero]
            exact ihm (fun _ => 0) (fun _ => rfl)
        apply hfn
        intro j
        have hne : i ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
          rw [hi]; intro heq; have := congrArg Fin.val heq; dsimp at this; have := j.isLt; omega
        simp [hne]
      rw [hzero, Nat.zero_add, hi]
      simp

private lemma ofNat_sumFinNat (r : Nat) (f : Fin r → Nat) :
    Int.ofNat (sumFinNat r f) = sumFinInt r (fun i => Int.ofNat (f i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumFinNat, sumFinInt, ← ih]
    rfl

local instance intAddCommGroup : AddCommGroup Int where
  add := Int.add
  add_assoc := Int.add_assoc
  zero := 0
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  nsmul := fun n z => Int.ofNat n * z
  nsmul_zero := fun z => Int.zero_mul z
  nsmul_succ := fun n z => by
    change Int.ofNat (n + 1) * z = Int.ofNat n * z + z
    rw [show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl, Int.add_mul, Int.one_mul]
  neg := Int.neg
  zsmul := fun k z => k * z
  zsmul_zero' := fun z => Int.zero_mul z
  zsmul_succ' := fun n z => by
    change Int.ofNat (n + 1) * z = Int.ofNat n * z + z
    rw [show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl, Int.add_mul, Int.one_mul]
  zsmul_neg' := fun n z => by
    change Int.negSucc n * z = -(Int.ofNat (n + 1) * z)
    rw [Int.negSucc_eq, Int.neg_mul]; rfl
  neg_add_cancel := Int.add_left_neg
  add_comm := Int.add_comm

private lemma add_left_comm {G : Type} [AddCommGroup G] (a b c : G) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma cancel_pair {G : Type} [AddCommGroup G] (a1 a2 b1 b2 c2 : G) :
    ((a1 + -a2) + (b1 + -b2)) + (c2 + (a2 + b2)) = (a1 + b1) + c2 := by
  simp only [add_assoc]
  rw [add_left_comm (-b2) c2, add_left_comm (-b2) a2, neg_add_cancel, add_zero]
  rw [add_left_comm (-a2) b1, add_left_comm (-a2) c2, neg_add_cancel, add_zero]

private lemma k0_eq_neg {Ob : Type} {Cone : Ob → Ob → Ob → Prop} {x y : K0 Ob Cone}
    (h : k0Add x y = k0Zero) : x = k0Neg y := by
  calc x = k0Add x k0Zero := (k0Add_zero x).symm
    _ = k0Add x (k0Add (k0Neg y) y) := by rw [k0Neg_add]
    _ = k0Add x (k0Add y (k0Neg y)) := by rw [k0Add_comm (k0Neg y) y]
    _ = k0Add (k0Add x y) (k0Neg y) := (k0Add_assoc x y (k0Neg y)).symm
    _ = k0Add k0Zero (k0Neg y) := by rw [h]
    _ = k0Neg y := k0Zero_add _

private lemma k0_sub_add_eq {Ob : Type} {Cone : Ob → Ob → Ob → Prop}
    (a1 a2 b1 b2 c1 c2 : K0 Ob Cone)
    (heq : k0Add (k0Add a1 b1) c2 = k0Add (k0Add c1 a2) b2) :
    k0Add c1 (k0Neg c2) = k0Add (k0Add a1 (k0Neg a2)) (k0Add b1 (k0Neg b2)) := by
  change c1 + -c2 = (a1 + -a2) + (b1 + -b2)
  apply add_right_cancel (b := c2 + (a2 + b2))
  have h1 : (c1 + -c2) + (c2 + (a2 + b2)) = (c1 + a2) + b2 := by
    rw [add_assoc, ← add_assoc (-c2), neg_add_cancel, zero_add, add_assoc]
  have h2 : ((a1 + -a2) + (b1 + -b2)) + (c2 + (a2 + b2)) = (a1 + b1) + c2 :=
    cancel_pair a1 a2 b1 b2 c2
  rw [h1, h2]
  exact heq.symm

private lemma part4 (r : Nat) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) ∧
    ∃ (toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int))
      (fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r))
      (toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int))
      (fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r)),
      (∀ x, fromVec (toVec x) = x) ∧
      (∀ v, toVec (fromVec v) = v) ∧
      (∀ α, fromMat (toMat α) = α) ∧
      (∀ M, toMat (fromMat M) = M) ∧
      (∀ (M : Fin r → Fin r → Nat) (v : Fin r → Nat),
        toVec (k0Class (Cone := VecCone r) (matApply r M v)) =
          matVecInt r (toMat (k0Class (Cone := MatCone r) M))
            (toVec (k0Class (Cone := VecCone r) v))) ∧
      (∀ (M N : Fin r → Fin r → Nat),
        toMat (k0Class (Cone := MatCone r) (matComp r M N)) =
          matMulInt r (toMat (k0Class (Cone := MatCone r) M))
            (toMat (k0Class (Cone := MatCone r) N))) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M A B C h i
      simp only [matApply]
      rw [← sumFinNat_add]
      congr 1; funext j; rw [h j, Nat.mul_add]
    · intro M N P h v i
      simp only [matApply]
      rw [← sumFinNat_add]
      congr 1; funext j; rw [h i j, Nat.add_mul]
    · intro v
      funext i
      exact sumFinNat_ite_eq r i v
    · intro M N v
      funext i
      simp only [matApply, matComp]
      have h1 : sumFinNat r (fun j => sumFinNat r (fun l => M i l * N l j) * v j) =
          sumFinNat r (fun j => sumFinNat r (fun l => M i l * (N l j * v j))) := by
        congr 1; funext j
        rw [sumFinNat_mul_right]
        congr 1; funext l; exact Nat.mul_assoc _ _ _
      rw [h1, sumFinNat_comm]
      congr 1; funext l
      exact (sumFinNat_mul_left r (M i l) (fun j => N l j * v j)).symm
    · intro M1 M2 M3 N h i j
      simp only [matComp]
      rw [← sumFinNat_add]
      congr 1; funext l; rw [h i l, Nat.add_mul]
    · intro M N1 N2 N3 h i j
      simp only [matComp]
      rw [← sumFinNat_add]
      congr 1; funext l; rw [h l j, Nat.mul_add]
  · let toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int) :=
      k0Lift (fun v i => Int.ofNat (v i))
        (fun A B C h => funext fun i => by rw [h i]; rfl)
    let fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r) :=
      fun v => k0Add (k0Class (fun i => (v i).toNat)) (k0Neg (k0Class (fun i => (-v i).toNat)))
    let toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int) :=
      k0Lift (fun M i j => Int.ofNat (M i j))
        (fun M N P h => funext fun i => funext fun j => by rw [h i j]; rfl)
    let fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r) :=
      fun M => k0Add (k0Class (fun i j => (M i j).toNat)) (k0Neg (k0Class (fun i j => (-M i j).toNat)))
    have hInt_decomp : ∀ z : Int, Int.ofNat z.toNat + -(Int.ofNat (-z).toNat) = z := by
      intro z
      cases z with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n =>
          change Int.ofNat (n + 1) + 0 = Int.ofNat (n + 1)
          exact Int.add_zero _
      | negSucc n =>
        change 0 + -(Int.ofNat (n + 1)) = Int.negSucc n
        rw [Int.zero_add]; rfl
    have hVec0 : k0Class (Cone := VecCone r) (fun _ => 0) = k0Zero :=
      Quot.sound (fun G _ φ hφ => by
        have h1 : φ (fun _ => 0) = φ (fun _ => 0) + φ (fun _ => 0) := hφ _ _ _ (fun _ => rfl)
        have h2 : φ (fun _ => 0) + 0 = φ (fun _ => 0) + φ (fun _ => 0) := by rw [add_zero]; exact h1
        have h3 : φ (fun _ => 0) = 0 := (add_left_cancel h2).symm
        simp only [evalFree, zsmulGroup, nsmulGroup, zero_add, add_zero, h3])
    have hMat0 : k0Class (Cone := MatCone r) (fun _ _ => 0) = k0Zero :=
      Quot.sound (fun G _ φ hφ => by
        have h1 : φ (fun _ _ => 0) = φ (fun _ _ => 0) + φ (fun _ _ => 0) := hφ _ _ _ (fun _ _ => rfl)
        have h2 : φ (fun _ _ => 0) + 0 = φ (fun _ _ => 0) + φ (fun _ _ => 0) := by rw [add_zero]; exact h1
        have h3 : φ (fun _ _ => 0) = 0 := (add_left_cancel h2).symm
        simp only [evalFree, zsmulGroup, nsmulGroup, zero_add, add_zero, h3])
    have hfromVec_add : ∀ u w : Fin r → Int, fromVec (u + w) = k0Add (fromVec u) (fromVec w) := by
      intro u w
      have hbal : ∀ i : Fin r,
          (u i).toNat + (w i).toNat + (-(u i + w i)).toNat =
          (u i + w i).toNat + (-u i).toNat + (-w i).toNat := by
        intro i; cases u i <;> cases w i <;> omega
      let L : Fin r → Nat := fun i => (u i).toNat + (w i).toNat + (-(u i + w i)).toNat
      have hL1 : k0Class (Cone := VecCone r) L =
          k0Add (k0Add (k0Class (fun i => (u i).toNat)) (k0Class (fun i => (w i).toNat)))
            (k0Class (fun i => (-(u i + w i)).toNat)) := by
        rw [← k0Class_cone (fun i => (u i).toNat) (fun i => (w i).toNat)
              (fun i => (u i).toNat + (w i).toNat) (fun _ => rfl)]
        exact k0Class_cone _ _ _ (fun _ => rfl)
      have hL2 : k0Class (Cone := VecCone r) L =
          k0Add (k0Add (k0Class (fun i => (u i + w i).toNat)) (k0Class (fun i => (-u i).toNat)))
            (k0Class (fun i => (-w i).toNat)) := by
        rw [← k0Class_cone (fun i => (u i + w i).toNat) (fun i => (-u i).toNat)
              (fun i => (u i + w i).toNat + (-u i).toNat) (fun _ => rfl)]
        exact k0Class_cone _ _ _ hbal
      have heq : k0Add (k0Add (k0Class (Cone := VecCone r) (fun i => (u i).toNat))
            (k0Class (fun i => (w i).toNat)))
          (k0Class (fun i => (-(u i + w i)).toNat)) =
          k0Add (k0Add (k0Class (fun i => (u i + w i).toNat)) (k0Class (fun i => (-u i).toNat)))
            (k0Class (fun i => (-w i).toNat)) := hL1.symm.trans hL2
      exact k0_sub_add_eq _ _ _ _ _ _ heq
    have hfromMat_add : ∀ M N : Fin r → Fin r → Int, fromMat (M + N) = k0Add (fromMat M) (fromMat N) := by
      intro M N
      have hbal : ∀ i j : Fin r,
          (M i j).toNat + (N i j).toNat + (-(M i j + N i j)).toNat =
          (M i j + N i j).toNat + (-M i j).toNat + (-N i j).toNat := by
        intro i j; cases M i j <;> cases N i j <;> omega
      let L : Fin r → Fin r → Nat := fun i j => (M i j).toNat + (N i j).toNat + (-(M i j + N i j)).toNat
      have hL1 : k0Class (Cone := MatCone r) L =
          k0Add (k0Add (k0Class (fun i j => (M i j).toNat)) (k0Class (fun i j => (N i j).toNat)))
            (k0Class (fun i j => (-(M i j + N i j)).toNat)) := by
        rw [← k0Class_cone (fun i j => (M i j).toNat) (fun i j => (N i j).toNat)
              (fun i j => (M i j).toNat + (N i j).toNat) (fun _ _ => rfl)]
        exact k0Class_cone _ _ _ (fun _ _ => rfl)
      have hL2 : k0Class (Cone := MatCone r) L =
          k0Add (k0Add (k0Class (fun i j => (M i j + N i j).toNat)) (k0Class (fun i j => (-M i j).toNat)))
            (k0Class (fun i j => (-N i j).toNat)) := by
        rw [← k0Class_cone (fun i j => (M i j + N i j).toNat) (fun i j => (-M i j).toNat)
              (fun i j => (M i j + N i j).toNat + (-M i j).toNat) (fun _ _ => rfl)]
        exact k0Class_cone _ _ _ hbal
      exact k0_sub_add_eq _ _ _ _ _ _ (hL1.symm.trans hL2)
    refine ⟨toVec, fromVec, toMat, fromMat, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hfromVec_neg : ∀ v, fromVec (-v) = k0Neg (fromVec v) := by
        intro v
        have h : k0Add (fromVec (-v)) (fromVec v) = k0Zero := by
          rw [← hfromVec_add, neg_add_cancel]
          change k0Add (k0Class (fun _ => 0)) (k0Neg (k0Class (fun _ => 0))) = k0Zero
          rw [hVec0]; exact k0Zero_add _
        exact k0_eq_neg h
      have hfromVec_zero : fromVec 0 = k0Zero := by
        change k0Add (k0Class (fun _ => 0)) (k0Neg (k0Class (fun _ => 0))) = k0Zero
        rw [hVec0]; exact k0Zero_add _
      exact k0_eq_of_hom (fun u => fromVec (toVec u))
        (fun v => by
          dsimp only [toVec]
          rw [k0Lift_class]
          change k0Add (k0Class (fun i => (Int.ofNat (v i)).toNat))
            (k0Neg (k0Class (fun i => (-Int.ofNat (v i)).toNat))) = k0Class v
          have hpos : (fun i => (Int.ofNat (v i)).toNat) = v := funext fun _ => rfl
          have hneg : (fun i => (-Int.ofNat (v i)).toNat) = fun _ => 0 :=
            funext fun i => by cases v i <;> rfl
          rw [hpos, hneg, hVec0]
          exact k0Add_zero _ )
        (fun u w => by dsimp only [toVec]; rw [k0Lift_add, hfromVec_add])
        (fun u => by dsimp only [toVec]; rw [k0Lift_neg, hfromVec_neg])
        (by rw [show toVec k0Zero = 0 from rfl, hfromVec_zero])
        x
    · intro v
      funext i
      change toVec (k0Add (k0Class (fun j => (v j).toNat)) (k0Neg (k0Class (fun j => (-v j).toNat)))) i = v i
      dsimp only [toVec]
      rw [k0Lift_add, k0Lift_neg, k0Lift_class, k0Lift_class]
      exact hInt_decomp (v i)
    · intro α
      have hfromMat_neg : ∀ M, fromMat (-M) = k0Neg (fromMat M) := by
        intro M
        have h : k0Add (fromMat (-M)) (fromMat M) = k0Zero := by
          rw [← hfromMat_add, neg_add_cancel]
          change k0Add (k0Class (fun _ _ => 0)) (k0Neg (k0Class (fun _ _ => 0))) = k0Zero
          rw [hMat0]; exact k0Zero_add _
        exact k0_eq_neg h
      have hfromMat_zero : fromMat 0 = k0Zero := by
        change k0Add (k0Class (fun _ _ => 0)) (k0Neg (k0Class (fun _ _ => 0))) = k0Zero
        rw [hMat0]; exact k0Zero_add _
      exact k0_eq_of_hom (fun u => fromMat (toMat u))
        (fun M => by
          dsimp only [toMat]
          rw [k0Lift_class]
          change k0Add (k0Class (fun i j => (Int.ofNat (M i j)).toNat))
            (k0Neg (k0Class (fun i j => (-Int.ofNat (M i j)).toNat))) = k0Class M
          have hpos : (fun i j => (Int.ofNat (M i j)).toNat) = M := funext fun _ => funext fun _ => rfl
          have hneg : (fun i j => (-Int.ofNat (M i j)).toNat) = fun _ _ => 0 :=
            funext fun i => funext fun j => by cases M i j <;> rfl
          rw [hpos, hneg, hMat0]
          exact k0Add_zero _ )
        (fun u w => by dsimp only [toMat]; rw [k0Lift_add, hfromMat_add])
        (fun u => by dsimp only [toMat]; rw [k0Lift_neg, hfromMat_neg])
        (by rw [show toMat k0Zero = 0 from rfl, hfromMat_zero])
        α
    · intro M
      funext i j
      change toMat (k0Add (k0Class (fun a b => (M a b).toNat)) (k0Neg (k0Class (fun a b => (-M a b).toNat)))) i j = M i j
      dsimp only [toMat]
      rw [k0Lift_add, k0Lift_neg, k0Lift_class, k0Lift_class]
      exact hInt_decomp (M i j)
    · intro M v
      funext i
      dsimp only [toVec, toMat]
      rw [k0Lift_class, k0Lift_class, k0Lift_class]
      simp only [matApply, matVecInt]
      exact ofNat_sumFinNat r (fun j => M i j * v j)
    · intro M N
      funext i j
      dsimp only [toMat]
      rw [k0Lift_class, k0Lift_class, k0Lift_class]
      simp only [matComp, matMulInt]
      exact ofNat_sumFinNat r (fun l => M i l * N l j)

-- ============================================================================
-- Section 5: Part (5) — Non-injectivity / trivial-K₀(A) obstruction
-- ============================================================================

private lemma part5 :
    ∃ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp ∧
      (∀ x : K0 Ob Cone, x = k0Zero) ∧
      (k0Class (Cone := FunCone) idFun ≠ k0Zero) := by
  refine ⟨Unit, Nat, fun _ _ _ => True, fun m n p => p = m + n, fun _ _ => (), 1, fun m n => m * n,
    ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro m1 m2 m3 n h; dsimp only; rw [h, Nat.add_mul]
    · intro m n1 n2 n3 h; dsimp only; rw [h, Nat.mul_add]
  · intro x
    refine Quot.ind (β := fun u => u = k0Zero) (fun l => Quot.sound (fun G _ φ hφ => ?_)) x
    have hφ0 : φ () = 0 := by
      have h1 : φ () = φ () + φ () := hφ () () () trivial
      have h2 : φ () + 0 = φ () + φ () := by rw [add_zero]; exact h1
      exact (add_left_cancel h2).symm
    have hz : ∀ (c : Int), zsmulGroup c (0 : G) = 0 := by
      have hns : ∀ n : Nat, nsmulGroup n (0 : G) = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [nsmulGroup, ih]
      intro c; cases c with
      | ofNat n => exact hns n
      | negSucc n =>
        change -(nsmulGroup (n + 1) (0 : G)) = 0
        rw [hns (n + 1)]
        exact (eq_neg_of_add_eq_zero_left (add_zero (0 : G))).symm
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨c, u⟩
      cases u
      simp only [evalFree, hφ0, hz, ih, add_zero]
  · intro h
    let ev : K0 Nat (fun m n p => p = m + n) → Int :=
      k0Lift (fun n => Int.ofNat n) (fun m n p hp => by rw [hp]; rfl)
    have h1 : ev (k0Class 1) = ev k0Zero := congrArg ev h
    have h2 : ev (k0Class 1) = (1 : Int) := k0Lift_class _ _ 1
    have h3 : ev k0Zero = (0 : Int) := rfl
    rw [h2, h3] at h1
    exact absurd h1 (by decide)

end OMA.S_mo_275245

theorem OMA.solution : type_of% @OMA.S_mo_275245.main :=
  ⟨OMA.S_mo_275245.part1,
   OMA.S_mo_275245.part2,
   OMA.S_mo_275245.part3,
   OMA.S_mo_275245.part4,
   OMA.S_mo_275245.part5⟩
