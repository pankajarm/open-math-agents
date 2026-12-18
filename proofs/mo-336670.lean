import OMAStatements.S_mo_336670

open OMA.S_mo_336670

namespace OMA_mo_336670

/-! ### Part 1: Rigidity of `QMor E E.zero E.zero` -/

private lemma part1 (E : ExactCat) (f g : QMor E E.zero E.zero) : f = g := by
  cases f with
  | mk mid₁ ker₁ coker₁ epi₁ mono₁ =>
    cases g with
    | mk mid₂ ker₂ coker₂ epi₂ mono₂ =>
      rcases E.ses_zero_zero _ _ mono₁ with ⟨rfl, rfl⟩
      rcases E.ses_zero_zero _ _ mono₂ with ⟨rfl, rfl⟩
      rcases E.ses_zero_zero _ _ epi₁ with ⟨rfl, _⟩
      rcases E.ses_zero_zero _ _ epi₂ with ⟨rfl, _⟩
      rfl

/-! ### Part 2: `K0` helper lemmas and Finite Resolution Euler characteristic -/

private lemma evalSignedSum_append {E : ExactCat} (φ : AdditiveInvariant E) (l₁ l₂ : SignedSum E) :
    evalSignedSum φ (l₁ ++ l₂) = evalSignedSum φ l₁ + evalSignedSum φ l₂ := by
  induction l₁ with
  | nil => change evalSignedSum φ l₂ = 0 + evalSignedSum φ l₂; omega
  | cons p xs ih =>
    rcases p with ⟨X, b⟩
    cases b <;> dsimp only [List.cons_append, evalSignedSum] <;> omega

private lemma evalSignedSum_neg {E : ExactCat} (φ : AdditiveInvariant E) (l : SignedSum E) :
    evalSignedSum φ (signedNeg l) = -evalSignedSum φ l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨X, b⟩
    cases b
    · change φ.val X + evalSignedSum φ (signedNeg xs) = -(-φ.val X + evalSignedSum φ xs); omega
    · change -φ.val X + evalSignedSum φ (signedNeg xs) = -(φ.val X + evalSignedSum φ xs); omega

private lemma k0_evalInvariant_add {E : ExactCat} (φ : AdditiveInvariant E) (x y : K0 E) :
    K0.evalInvariant φ (K0.add x y) = K0.evalInvariant φ x + K0.evalInvariant φ y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact evalSignedSum_append φ a b

private lemma k0_evalInvariant_neg {E : ExactCat} (φ : AdditiveInvariant E) (x : K0 E) :
    K0.evalInvariant φ (K0.neg x) = -K0.evalInvariant φ x := by
  induction x using Quot.ind with
  | _ a => exact evalSignedSum_neg φ a

private lemma k0_evalInvariant_sub {E : ExactCat} (φ : AdditiveInvariant E) (x y : K0 E) :
    K0.evalInvariant φ (K0.sub x y) = K0.evalInvariant φ x - K0.evalInvariant φ y := by
  dsimp only [K0.sub]
  rw [k0_evalInvariant_add, k0_evalInvariant_neg]
  omega

private lemma k0_map_add {V M : ExactCat} (ι : ExactFunctor V M) (x y : K0 V) :
    K0.map ι (K0.add x y) = K0.add (K0.map ι x) (K0.map ι y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change Quot.mk (K0Rel M) ((a ++ b).map (fun p => (ι.obj p.1, p.2))) =
        Quot.mk (K0Rel M) (a.map (fun p => (ι.obj p.1, p.2)) ++ b.map (fun p => (ι.obj p.1, p.2)))
      rw [List.map_append]

private lemma k0_map_neg {V M : ExactCat} (ι : ExactFunctor V M) (x : K0 V) :
    K0.map ι (K0.neg x) = K0.neg (K0.map ι x) := by
  induction x using Quot.ind with
  | _ a =>
    change Quot.mk (K0Rel M) ((signedNeg a).map (fun p => (ι.obj p.1, p.2))) =
      Quot.mk (K0Rel M) (signedNeg (a.map (fun p => (ι.obj p.1, p.2))))
    congr 1
    induction a with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨X, b⟩
      dsimp only [signedNeg, List.map] at ih ⊢
      rw [ih]

private lemma k0_map_sub {V M : ExactCat} (ι : ExactFunctor V M) (x y : K0 V) :
    K0.map ι (K0.sub x y) = K0.sub (K0.map ι x) (K0.map ι y) := by
  dsimp only [K0.sub]
  rw [k0_map_add, k0_map_neg]

private lemma k0_sub_of_ses {E : ExactCat} {A B C : E.Obj} (h : E.SES A B C) :
    K0.sub (K0.of B) (K0.of A) = K0.of C := by
  change Quot.mk (K0Rel E) [(B, true), (A, false)] = Quot.mk (K0Rel E) [(C, true)]
  apply Quot.sound
  have s1 : K0Rel E [(B, true), (A, false)] [(A, true), (C, true), (A, false)] :=
    K0Rel.app_right [(A, false)] (K0Rel.ses_rel h)
  have s2 : K0Rel E [(A, true), (C, true), (A, false)] [(C, true), (A, true), (A, false)] :=
    K0Rel.app_right [(A, false)] (K0Rel.swap (A, true) (C, true))
  have s3 : K0Rel E [(C, true), (A, true), (A, false)] [(C, true)] :=
    K0Rel.app_left [(C, true)] (K0Rel.cancel A)
  exact K0Rel.trans s1 (K0Rel.trans s2 s3)

private lemma k0_sub_self {E : ExactCat} (X : E.Obj) :
    K0.sub (K0.of X) (K0.of X) = K0.zero E :=
  Quot.sound (K0Rel.cancel X)

private lemma part2 (V M : ExactCat) (ι : ExactFunctor V M) (rk : AdditiveInvariant M)
    (X : M.Obj) (res : FiniteResolution ι X) :
    K0.map ι (resolutionEuler res) = K0.of X ∧
    K0.evalInvariant (pullInvariant ι rk) (resolutionEuler res) = rk.val X := by
  induction res with
  | base P =>
    constructor
    · rfl
    · change rk.val (ι.obj P) + 0 = rk.val (ι.obj P); omega
  | @step K P X P₀ hP hses resK ih =>
    subst hP
    constructor
    · dsimp only [resolutionEuler]
      rw [k0_map_sub, ih.1]
      exact k0_sub_of_ses hses
    · dsimp only [resolutionEuler]
      rw [k0_evalInvariant_sub, ih.2]
      have h1 : K0.evalInvariant (pullInvariant ι rk) (K0.of P₀) = rk.val (ι.obj P₀) := by
        change rk.val (ι.obj P₀) + 0 = rk.val (ι.obj P₀); omega
      have h2 := rk.val_ses hses
      omega

/-! ### Part 3: Obstruction to a `K₀`-compatible `Q`-retraction sending `T` to `0` -/

private lemma part3 (M V : ExactCat) (r : QMap M V) (invK0 : M.Obj → K0 V) (T : M.Obj)
    (hcompat : IsK0Compatible r invK0) (hT : r.obj T = V.zero) :
    invK0 T = K0.zero V := by
  rw [← hcompat T]
  have heq : r.map (qEpiZero M T) = r.map (qMonoZero M T) := by
    have h0 : r.obj M.zero = V.zero := r.map_zero
    have aux : ∀ (A B : V.Obj) (hA : A = V.zero) (hB : B = V.zero) (f g : QMor V A B), f = g := by
      rintro _ _ rfl rfl f g; exact part1 V f g
    exact aux (r.obj M.zero) (r.obj T) h0 hT (r.map (qEpiZero M T)) (r.map (qMonoZero M T))
  rw [heq]
  exact k0_sub_self _

/-! ### Part 4: Concrete separation model (`Vect(ℙ¹) ↪ Coh(ℙ¹)`) -/

private def modelV : ExactCat where
  Obj := Nat × Nat
  zero := (0, 0)
  SES := fun A B C => B.1 = A.1 + C.1 ∧ B.2 = A.2 + C.2
  ses_zero_left := fun X => ⟨by omega, by omega⟩
  ses_zero_right := fun X => ⟨by omega, by omega⟩
  ses_zero_zero := fun A C ⟨h1, h2⟩ =>
    ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

private def modelM : ExactCat where
  Obj := Nat × Nat × Nat
  zero := (0, 0, 0)
  SES := fun A B C =>
    B.1 + B.2.1 = A.1 + A.2.1 + C.1 + C.2.1 ∧
    (B.2.2 : Int) - (B.2.1 : Int) = ((A.2.2 : Int) - (A.2.1 : Int)) + ((C.2.2 : Int) - (C.2.1 : Int)) ∧
    (B = (0, 0, 0) → A = (0, 0, 0) ∧ C = (0, 0, 0))
  ses_zero_left := fun X => ⟨by dsimp only; omega, by dsimp only; omega, fun h => ⟨rfl, h⟩⟩
  ses_zero_right := fun X => ⟨by dsimp only; omega, by dsimp only; omega, fun h => ⟨h, rfl⟩⟩
  ses_zero_zero := fun _ _ ⟨_, _, h⟩ => h rfl

private def modelIncl : ExactFunctor modelV modelM where
  obj := fun p => (p.1, p.2, 0)
  map_zero := rfl
  map_ses := fun {A B C} ⟨h1, h2⟩ =>
    ⟨by dsimp only; omega, by dsimp only; omega, fun hB => by
      have hB1 : B.1 = 0 := congrArg Prod.fst hB
      have hB2 : B.2 = 0 := congrArg (fun x => x.2.1) hB
      exact ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl),
             Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)⟩⟩

private def modelRk : AdditiveInvariant modelM where
  val := fun X => (X.1 : Int) + (X.2.1 : Int)
  val_zero := rfl
  val_ses := fun ⟨h1, _, _⟩ => by omega

private def modelDegV : AdditiveInvariant modelV where
  val := fun p => -(p.2 : Int)
  val_zero := rfl
  val_ses := fun ⟨_, h2⟩ => by omega

private lemma part4 :
    ∃ (V M : ExactCat) (ι : ExactFunctor V M) (rk : AdditiveInvariant M)
      (T : M.Obj) (resT : FiniteResolution ι T),
      (∀ X : M.Obj, Nonempty (FiniteResolution ι X)) ∧
      rk.val T = 0 ∧
      K0.evalInvariant (pullInvariant ι rk) (resolutionEuler resT) = 0 ∧
      resolutionEuler resT ≠ K0.zero V ∧
      (∀ (r : QMap M V) (invK0 : M.Obj → K0 V),
        IsK0Compatible r invK0 → invK0 T = resolutionEuler resT → r.obj T ≠ V.zero) := by
  let T : modelM.Obj := (0, 0, 1)
  have hsesT : modelM.SES (modelIncl.obj (0, 1)) (modelIncl.obj (1, 0)) T :=
    ⟨rfl, rfl, fun h => by cases h⟩
  let resT : FiniteResolution modelIncl T :=
    FiniteResolution.step (1, 0) rfl hsesT (FiniteResolution.base (ι := modelIncl) (0, 1))
  have hne : resolutionEuler resT ≠ K0.zero modelV := by
    intro heq
    have hdeg := congrArg (K0.evalInvariant modelDegV) heq
    dsimp only [resT, resolutionEuler] at hdeg
    rw [k0_evalInvariant_sub] at hdeg
    have h1 : K0.evalInvariant modelDegV (K0.of (1, 0)) = 0 := rfl
    have h2 : K0.evalInvariant modelDegV (K0.of (0, 1)) = -1 := rfl
    have h3 : K0.evalInvariant modelDegV (K0.zero modelV) = 0 := rfl
    omega
  refine ⟨modelV, modelM, modelIncl, modelRk, T, resT, ?_, rfl, ?_, hne, ?_⟩
  · intro ⟨a, b, c⟩
    have hsesX : modelM.SES (modelIncl.obj (0, c)) (modelIncl.obj (a + c, b)) (a, b, c) :=
      ⟨by dsimp only [modelIncl]; omega, by dsimp only [modelIncl]; omega, fun h => by
        have h1 : a + c = 0 := congrArg Prod.fst h
        have h2 : b = 0 := congrArg (fun x => x.2.1) h
        exact ⟨Prod.ext rfl (Prod.ext (by dsimp only [modelIncl]; omega) rfl),
               Prod.ext (by dsimp only [modelIncl]; omega) (Prod.ext h2 (by dsimp only [modelIncl]; omega))⟩⟩
    exact ⟨FiniteResolution.step (a + c, b) rfl hsesX (FiniteResolution.base (ι := modelIncl) (0, c))⟩
  · exact (part2 modelV modelM modelIncl modelRk T resT).2
  · intro r invK0 hcompat hinv hT0
    have hzero := part3 modelM modelV r invK0 T hcompat hT0
    rw [hinv] at hzero
    exact hne hzero

end OMA_mo_336670

theorem OMA.solution : type_of% @OMA.S_mo_336670.main :=
  ⟨OMA_mo_336670.part1, OMA_mo_336670.part2, OMA_mo_336670.part3, OMA_mo_336670.part4⟩
