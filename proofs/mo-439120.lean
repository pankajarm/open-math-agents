import OMAStatements.S_mo_439120
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_439120

def acgG {A : Type} (G : AbGroup A) : AddCommGroup A :=
  letI : Zero A := ⟨G.zero⟩
  letI : Add A := ⟨G.add⟩
  letI : Neg A := ⟨G.neg⟩
  { add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := fun a => by
      show G.add a G.zero = a
      rw [G.add_comm]; exact G.zero_add a
    add_comm := G.add_comm
    neg_add_cancel := G.add_left_neg
    nsmul := natSmul G
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => G.add_comm _ _
    zsmul := zSmul G
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => G.add_comm _ _
    zsmul_neg' := fun _ _ => rfl }

theorem zsAdd {A : Type} (G : AbGroup A) (z : Int) (a b : A) :
    zSmul G z (G.add a b) = G.add (zSmul G z a) (zSmul G z b) := by
  letI := acgG G
  exact zsmul_add a b z

theorem zsNeg {A : Type} (G : AbGroup A) (z : Int) (a : A) :
    zSmul G z (G.neg a) = G.neg (zSmul G z a) := by
  letI := acgG G
  exact zsmul_neg a z

theorem zsZero {A : Type} (G : AbGroup A) (z : Int) :
    zSmul G z G.zero = G.zero := by
  letI := acgG G
  exact zsmul_zero z

theorem gNegZero {A : Type} (G : AbGroup A) : G.neg G.zero = G.zero := by
  letI := acgG G
  exact neg_zero

theorem gId4 {A : Type} (G : AbGroup A) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  letI := acgG G
  show a + b + (c + d) = a + c + (b + d)
  abel

theorem gId5 {A : Type} (G : AbGroup A) (a b : A) :
    G.add (G.neg a) (G.neg b) = G.neg (G.add a b) := by
  letI := acgG G
  show -a + -b = -(a + b)
  abel

/-- The generic linear form. -/
def linF {A F : Type} (G : AbGroup A) (l : List F) (e : F → Int) (c : F → A) : A :=
  listSum G (l.map (fun x => zSmul G (e x) (c x)))

theorem linF_add {A F : Type} (G : AbGroup A) (l : List F) (e : F → Int) (a b : F → A) :
    linF G l e (fun x => G.add (a x) (b x)) = G.add (linF G l e a) (linF G l e b) := by
  induction l with
  | nil => exact (G.zero_add _).symm
  | cons x l ih =>
    show G.add (zSmul G (e x) (G.add (a x) (b x))) (linF G l e _) = G.add (G.add _ (linF G l e a)) (G.add _ (linF G l e b))
    rw [zsAdd, ih, gId4]

theorem linF_neg {A F : Type} (G : AbGroup A) (l : List F) (e : F → Int) (a : F → A) :
    linF G l e (fun x => G.neg (a x)) = G.neg (linF G l e a) := by
  induction l with
  | nil => exact (gNegZero G).symm
  | cons x l ih =>
    show G.add (zSmul G (e x) (G.neg (a x))) (linF G l e _) = G.neg (G.add _ (linF G l e a))
    rw [zsNeg, ih, gId5]

theorem linF_zero {A F : Type} (G : AbGroup A) (l : List F) (e : F → Int) :
    linF G l e (fun _ => G.zero) = G.zero := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show G.add (zSmul G (e x) G.zero) (linF G l e _) = G.zero
    rw [zsZero, ih]; exact G.zero_add _

theorem gAdd0 {A : Type} (G : AbGroup A) : G.add G.zero G.zero = G.zero := G.zero_add _

theorem gId1 {A : Type} (G : AbGroup A) (a b1 b2 : A) :
    G.add (G.add a b1) (G.neg (G.add a b2)) = G.add b1 (G.neg b2) := by
  letI := acgG G
  show a + b1 + -(a + b2) = b1 + -b2
  abel

theorem gId2 {A : Type} (G : AbGroup A) (a1 a2 b : A) :
    G.add (G.add a1 b) (G.neg (G.add a2 b)) = G.add a1 (G.neg a2) := by
  letI := acgG G
  show a1 + b + -(a2 + b) = a1 + -a2
  abel

theorem gId3 {A : Type} (G : AbGroup A) (a1 a2 : A) :
    G.add (G.neg a1) (G.neg (G.neg a2)) = G.neg (G.add a1 (G.neg a2)) := by
  letI := acgG G
  show -a1 + -(-a2) = -(a1 + -a2)
  abel

/-- Generic quotient group. -/
def qG {X A : Type} (G : AbGroup A) (S R : (X → A) → Prop)
    (hS0 : S (fun _ => G.zero))
    (hSa : ∀ a b, S a → S b → S (fun x => G.add (a x) (b x)))
    (hSn : ∀ a, S a → S (fun x => G.neg (a x)))
    (hRa : ∀ a b, R a → R b → R (fun x => G.add (a x) (b x)))
    (hRn : ∀ a, R a → R (fun x => G.neg (a x))) :
    AbGroup (Quot (fun (a b : {c : X → A // S c}) => R (fun x => G.add (a.1 x) (G.neg (b.1 x))))) where
  zero := Quot.mk _ ⟨fun _ => G.zero, hS0⟩
  add := Quot.lift₂ (fun a b => Quot.mk _ ⟨fun x => G.add (a.1 x) (b.1 x), hSa _ _ a.2 b.2⟩)
    (fun a b1 b2 h => Quot.sound (by
      show R (fun x => G.add (G.add (a.1 x) (b1.1 x)) (G.neg (G.add (a.1 x) (b2.1 x))))
      simp only [gId1]; exact h))
    (fun a1 a2 b h => Quot.sound (by
      show R (fun x => G.add (G.add (a1.1 x) (b.1 x)) (G.neg (G.add (a2.1 x) (b.1 x))))
      simp only [gId2]; exact h))
  neg := Quot.lift (fun a => Quot.mk _ ⟨fun x => G.neg (a.1 x), hSn _ a.2⟩)
    (fun a1 a2 h => Quot.sound (by
      show R (fun x => G.add (G.neg (a1.1 x)) (G.neg (G.neg (a2.1 x))))
      simp only [gId3]; exact hRn _ h))
  add_assoc := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => G.add_assoc _ _ _))
  add_comm := by
    intro a b
    induction a using Quot.ind; induction b using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => G.add_comm _ _))
  zero_add := by
    intro a
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => G.zero_add _))
  add_left_neg := by
    intro a
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => G.add_left_neg _))

theorem qG_canon {X A : Type} (G : AbGroup A) (S R : (X → A) → Prop) (hS0 hSa hSn hRa hRn) :
    (∀ z : {c : X → A // S c}, (∀ x, z.1 x = G.zero) → (qG G S R hS0 hSa hSn hRa hRn).zero = Quot.mk _ z) ∧
    (∀ a b s : {c : X → A // S c}, (∀ x, s.1 x = G.add (a.1 x) (b.1 x)) →
      (qG G S R hS0 hSa hSn hRa hRn).add (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ s) := by
  refine ⟨fun z hz => ?_, fun a b s hs => ?_⟩
  · exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => (hz x).symm))
  · exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => (hs x).symm))

def qIso {X A : Type} (G : AbGroup A) (S R S' R' : (X → A) → Prop) (hS0 hSa hSn hRa hRn hS0' hSa' hSn' hRa' hRn')
    (hS : ∀ c, S c ↔ S' c) (hR : ∀ c, R c ↔ R' c) :
    AbGroupIso (qG G S R hS0 hSa hSn hRa hRn) (qG G S' R' hS0' hSa' hSn' hRa' hRn') where
  toHom := ⟨Quot.lift (fun a => Quot.mk _ ⟨a.1, (hS a.1).1 a.2⟩) (fun _ _ h => Quot.sound ((hR _).1 h)),
    by intro x y; induction x using Quot.ind; induction y using Quot.ind; rfl⟩
  invHom := ⟨Quot.lift (fun a => Quot.mk _ ⟨a.1, (hS a.1).2 a.2⟩) (fun _ _ h => Quot.sound ((hR _).2 h)),
    by intro x y; induction x using Quot.ind; induction y using Quot.ind; rfl⟩
  left_inv := by intro x; induction x using Quot.ind; rfl
  right_inv := by intro x; induction x using Quot.ind; rfl

section closure
variable {n : Nat} {A : Type} (P : PolytopalComplex n) (G : AbGroup A)

theorem chainAdd (k : Int) (a b : P.Face → A) (ha : IsChain P G k a) (hb : IsChain P G k b) :
    IsChain P G k (fun x => G.add (a x) (b x)) := by
  intro x hx; simp only [ha x hx, hb x hx]; exact G.zero_add _

theorem chainNeg (k : Int) (a : P.Face → A) (ha : IsChain P G k a) :
    IsChain P G k (fun x => G.neg (a x)) := by
  intro x hx; simp only [ha x hx]; exact gNegZero G

theorem chainZero (k : Int) : IsChain P G k (fun _ => G.zero) := fun _ _ => rfl

theorem bdAdd (a b : P.Face → A) (y : P.Face) :
    boundaryFn P G (fun x => G.add (a x) (b x)) y = G.add (boundaryFn P G a y) (boundaryFn P G b y) :=
  linF_add G P.faces (fun x => P.inc x y) a b

theorem bdNeg (a : P.Face → A) (y : P.Face) :
    boundaryFn P G (fun x => G.neg (a x)) y = G.neg (boundaryFn P G a y) :=
  linF_neg G P.faces (fun x => P.inc x y) a

theorem bdZero (y : P.Face) : boundaryFn P G (fun _ => G.zero) y = G.zero :=
  linF_zero G P.faces (fun x => P.inc x y)

theorem cbdAdd (a b : P.Face → A) (y : P.Face) :
    coboundaryFn P G (fun x => G.add (a x) (b x)) y = G.add (coboundaryFn P G a y) (coboundaryFn P G b y) :=
  linF_add G P.faces (fun x => P.inc y x) a b

theorem cbdNeg (a : P.Face → A) (y : P.Face) :
    coboundaryFn P G (fun x => G.neg (a x)) y = G.neg (coboundaryFn P G a y) :=
  linF_neg G P.faces (fun x => P.inc y x) a

theorem cbdZero (y : P.Face) : coboundaryFn P G (fun _ => G.zero) y = G.zero :=
  linF_zero G P.faces (fun x => P.inc y x)

theorem cycZ (k : Int) : IsCycle P G k (fun _ => G.zero) := ⟨chainZero P G k, bdZero P G⟩
theorem cycA (k : Int) (a b : P.Face → A) (ha : IsCycle P G k a) (hb : IsCycle P G k b) :
    IsCycle P G k (fun x => G.add (a x) (b x)) :=
  ⟨chainAdd P G k a b ha.1 hb.1, fun y => by rw [bdAdd, ha.2, hb.2]; exact G.zero_add _⟩
theorem cycN (k : Int) (a : P.Face → A) (ha : IsCycle P G k a) :
    IsCycle P G k (fun x => G.neg (a x)) :=
  ⟨chainNeg P G k a ha.1, fun y => by rw [bdNeg, ha.2]; exact gNegZero G⟩
theorem bndA (k : Int) (a b : P.Face → A) (ha : IsBoundary P G k a) (hb : IsBoundary P G k b) :
    IsBoundary P G k (fun x => G.add (a x) (b x)) := by
  obtain ⟨ha1, ba, hba, hba'⟩ := ha
  obtain ⟨hb1, bb, hbb, hbb'⟩ := hb
  exact ⟨chainAdd P G k a b ha1 hb1, _, chainAdd P G _ ba bb hba hbb, fun y => by rw [bdAdd, hba', hbb']⟩
theorem bndN (k : Int) (a : P.Face → A) (ha : IsBoundary P G k a) :
    IsBoundary P G k (fun x => G.neg (a x)) := by
  obtain ⟨ha1, ba, hba, hba'⟩ := ha
  exact ⟨chainNeg P G k a ha1, _, chainNeg P G _ ba hba, fun y => by rw [bdNeg, hba']⟩

theorem cocZ (k : Int) : IsCocycle P G k (fun _ => G.zero) := ⟨chainZero P G k, cbdZero P G⟩
theorem cocA (k : Int) (a b : P.Face → A) (ha : IsCocycle P G k a) (hb : IsCocycle P G k b) :
    IsCocycle P G k (fun x => G.add (a x) (b x)) :=
  ⟨chainAdd P G k a b ha.1 hb.1, fun y => by rw [cbdAdd, ha.2, hb.2]; exact G.zero_add _⟩
theorem cocN (k : Int) (a : P.Face → A) (ha : IsCocycle P G k a) :
    IsCocycle P G k (fun x => G.neg (a x)) :=
  ⟨chainNeg P G k a ha.1, fun y => by rw [cbdNeg, ha.2]; exact gNegZero G⟩
theorem cobA (k : Int) (a b : P.Face → A) (ha : IsCoboundary P G k a) (hb : IsCoboundary P G k b) :
    IsCoboundary P G k (fun x => G.add (a x) (b x)) := by
  obtain ⟨ha1, ba, hba, hba'⟩ := ha
  obtain ⟨hb1, bb, hbb, hbb'⟩ := hb
  exact ⟨chainAdd P G k a b ha1 hb1, _, chainAdd P G _ ba bb hba hbb, fun y => by rw [cbdAdd, hba', hbb']⟩
theorem cobN (k : Int) (a : P.Face → A) (ha : IsCoboundary P G k a) :
    IsCoboundary P G k (fun x => G.neg (a x)) := by
  obtain ⟨ha1, ba, hba, hba'⟩ := ha
  exact ⟨chainNeg P G k a ha1, _, chainNeg P G _ ba hba, fun y => by rw [cbdNeg, hba']⟩

def homGrp (k : Int) : AbGroup (Homology P G k) :=
  qG G (IsCycle P G k) (IsBoundary P G k) (cycZ P G k) (cycA P G k) (cycN P G k) (bndA P G k) (bndN P G k)

def cohGrp (k : Int) : AbGroup (Cohomology P G k) :=
  qG G (IsCocycle P G k) (IsCoboundary P G k) (cocZ P G k) (cocA P G k) (cocN P G k) (cobA P G k) (cobN P G k)

theorem homCanon (k : Int) : IsCanonicalHomologyGroup P G k (homGrp P G k) :=
  qG_canon G _ _ _ _ _ _ _

theorem cohCanon (k : Int) : IsCanonicalCohomologyGroup P G k (cohGrp P G k) :=
  qG_canon G _ _ _ _ _ _ _

theorem chainDual (j k : Int) (hjk : j + k = n) (c : P.Face → A) :
    IsChain (dualComplex P) G j c ↔ IsChain P G k c := by
  constructor
  · intro h x hx
    apply h x
    have := P.dim_le x
    show ((n - P.dim x : Nat) : Int) ≠ j
    omega
  · intro h x hx
    apply h x
    have := P.dim_le x
    change ((n - P.dim x : Nat) : Int) ≠ j at hx
    omega

def isoHC (j k : Int) (hjk : j + k = n) :
    AbGroupIso (homGrp P G k) (cohGrp (dualComplex P) G j) :=
  qIso G _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun c => by
      unfold IsCycle IsCocycle
      rw [chainDual P G j k hjk]; rfl)
    (fun c => by
      unfold IsBoundary IsCoboundary
      rw [chainDual P G j k hjk]
      constructor
      · rintro ⟨h1, b, hb, hb'⟩; exact ⟨h1, b, (chainDual P G (j - 1) (k + 1) (by omega) b).2 hb, hb'⟩
      · rintro ⟨h1, b, hb, hb'⟩; exact ⟨h1, b, (chainDual P G (j - 1) (k + 1) (by omega) b).1 hb, hb'⟩)

def isoCH (j k : Int) (hjk : j + k = n) :
    AbGroupIso (cohGrp P G k) (homGrp (dualComplex P) G j) :=
  qIso G _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun c => by
      unfold IsCycle IsCocycle
      rw [chainDual P G j k hjk]; rfl)
    (fun c => by
      unfold IsBoundary IsCoboundary
      rw [chainDual P G j k hjk]
      constructor
      · rintro ⟨h1, b, hb, hb'⟩; exact ⟨h1, b, (chainDual P G (j + 1) (k - 1) (by omega) b).2 hb, hb'⟩
      · rintro ⟨h1, b, hb, hb'⟩; exact ⟨h1, b, (chainDual P G (j + 1) (k - 1) (by omega) b).1 hb, hb'⟩)

end closure

theorem part1 : ∀ (n : Nat) (P : PolytopalComplex n) {A : Type} (G : AbGroup A) (k : Int),
      (∃ (Hk : AbGroup (Homology P G k))
         (Cnk : AbGroup (Cohomology (dualComplex P) G ((n : Int) - k))),
         IsCanonicalHomologyGroup P G k Hk ∧
         IsCanonicalCohomologyGroup (dualComplex P) G ((n : Int) - k) Cnk ∧
         Nonempty (AbGroupIso Hk Cnk)) ∧
      (∃ (Ck : AbGroup (Cohomology P G k))
         (Hnk : AbGroup (Homology (dualComplex P) G ((n : Int) - k))),
         IsCanonicalCohomologyGroup P G k Ck ∧
         IsCanonicalHomologyGroup (dualComplex P) G ((n : Int) - k) Hnk ∧
         Nonempty (AbGroupIso Ck Hnk)) := by
  intro n P A G k
  exact ⟨⟨_, _, homCanon P G k, cohCanon _ G _, ⟨isoHC P G _ k (by omega)⟩⟩,
    ⟨_, _, cohCanon P G k, homCanon _ G _, ⟨isoCH P G _ k (by omega)⟩⟩⟩

theorem strictE {n : Nat} (P : PolytopalComplex n) (l : List P.Face) :
    IsStrictChain P l ↔ l ≠ [] ∧ l.IsChain (fun x y => P.le x y ∧ x ≠ y) := by
  induction l with
  | nil => simp [IsStrictChain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [IsStrictChain]
    | cons y rest =>
      simp only [IsStrictChain, List.isChain_cons_cons, ih]
      simp [and_assoc]

theorem part2 : ∀ (n : Nat) (P : PolytopalComplex n) (l : List P.Face),
      (IsStrictChain P l ↔ IsStrictChain (dualComplex P) l.reverse) ∧
      (∀ σ : P.Face, IsDualCellChain P σ l ↔ IsClosedFaceChain (dualComplex P) σ l.reverse) := by
  intro n P l
  have h2 : IsStrictChain (dualComplex P) l.reverse ↔
      l.reverse ≠ [] ∧ l.reverse.IsChain (fun x y => P.le y x ∧ x ≠ y) :=
    strictE (dualComplex P) l.reverse
  have key : IsStrictChain P l ↔ IsStrictChain (dualComplex P) l.reverse := by
    rw [strictE P l, h2, List.isChain_reverse]
    simp only [ne_eq, List.reverse_eq_nil_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.imp (fun a b h => ⟨h.1, fun e => h.2 e.symm⟩)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.imp (fun a b h => ⟨h.1, fun e => h.2 e.symm⟩)⟩
  refine ⟨key, fun σ => ?_⟩
  unfold IsDualCellChain IsClosedFaceChain
  exact and_congr key (show l.head? = some σ ↔ l.reverse.getLast? = some σ by rw [List.getLast?_reverse])

theorem listSumZ (l : List Int) : listSum zAbGroup l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.sum_cons, ← ih]; rfl

theorem part3 : ∀ (n : Nat) (P : PolytopalComplex n),
      (∀ k : Nat, k ≤ n → faceCount (dualComplex P) k = faceCount P (n - k)) ∧
      eulerChar (dualComplex P) = (if n % 2 = 0 then 1 else -1) * eulerChar P := by
  intro n P
  refine ⟨fun k hk => ?_, ?_⟩
  · unfold faceCount
    congr 1
    apply List.filter_congr
    intro x _
    have := P.dim_le x
    show decide (n - P.dim x = k) = decide (P.dim x = n - k)
    simp only [decide_eq_decide]
    omega
  · unfold eulerChar
    rw [listSumZ, listSumZ, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro x _
    have := P.dim_le x
    show (if (n - P.dim x) % 2 = 0 then (1 : Int) else -1) = _
    split_ifs <;> first | rfl | omega

end OMA.S_mo_439120
namespace OMA.S_mo_439120

def dg (i : Fin 26) (c : Nat) : Nat := i.val / 3 ^ c % 3

def dimQ (i : Fin 26) : Nat :=
  (if dg i 0 = 2 then 1 else 0) + (if dg i 1 = 2 then 1 else 0) + (if dg i 2 = 2 then 1 else 0)

def leQ (y x : Fin 26) : Prop :=
  (dg x 0 = 2 ∨ dg y 0 = dg x 0) ∧ (dg x 1 = 2 ∨ dg y 1 = dg x 1) ∧ (dg x 2 = 2 ∨ dg y 2 = dg x 2)

instance leQDec (y x : Fin 26) : Decidable (leQ y x) := by unfold leQ; infer_instance

def sgQ (x y : Fin 26) : Int :=
  (if dg x 0 = 2 ∧ dg y 0 ≠ 2 then (if dg y 0 = 1 then 1 else -1) else 0) +
  (if dg x 0 = 2 then -1 else 1) *
   ((if dg x 1 = 2 ∧ dg y 1 ≠ 2 then (if dg y 1 = 1 then 1 else -1) else 0) +
    (if dg x 1 = 2 then -1 else 1) *
     (if dg x 2 = 2 ∧ dg y 2 ≠ 2 then (if dg y 2 = 1 then 1 else -1) else 0))

def incQ (x y : Fin 26) : Int := if dimQ x = dimQ y + 1 ∧ leQ y x then sgQ x y else 0

def facesQ : List (Fin 26) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def p1Q (x : Fin 26) : Nat := if dg x 0 = 2 then 0 else if dg x 1 = 2 then 1 else 2
def p2Q (x : Fin 26) : Nat := if dg x 2 = 2 then 2 else if dg x 1 = 2 then 1 else 0
def wQ (x y : Fin 26) (p : Nat) : Fin 26 :=
  ⟨(x.val + dg y p * 3 ^ p - 2 * 3 ^ p) % 26, Nat.mod_lt _ (by decide)⟩

theorem qNodup : facesQ.Nodup := by decide
theorem qComplete : ∀ x : Fin 26, x ∈ facesQ := by decide
theorem qDimLe : ∀ x : Fin 26, dimQ x ≤ 2 := by decide
theorem qRefl : ∀ x : Fin 26, leQ x x := by decide
theorem qAntisymm : ∀ x y : Fin 26, leQ x y → leQ y x → x = y := by decide
theorem qTrans : ∀ x y z : Fin 26, leQ x y → leQ y z → leQ x z := by decide
theorem qLeDim : ∀ x y : Fin 26, leQ x y → dimQ x ≤ dimQ y := by decide
theorem qSupport : ∀ x y : Fin 26, incQ x y ≠ 0 → dimQ x = dimQ y + 1 ∧ leQ y x := by decide
theorem qUnit : ∀ x y : Fin 26, dimQ x = dimQ y + 1 → leQ y x → incQ x y = 1 ∨ incQ x y = -1 := by decide
theorem qSq : ∀ x y : Fin 26, listSum zAbGroup (facesQ.map (fun z => incQ x z * incQ z y)) = 0 := by decide
theorem qDiamond : ∀ x y : Fin 26, dimQ x = dimQ y + 2 → leQ y x →
    wQ x y (p1Q x) ≠ wQ x y (p2Q x) ∧
      ∀ z : Fin 26, (dimQ z = dimQ y + 1 ∧ leQ y z ∧ leQ z x) ↔ (z = wQ x y (p1Q x) ∨ z = wQ x y (p2Q x)) := by
  decide

end OMA.S_mo_439120
namespace OMA.S_mo_439120

abbrev cubeQ : PolytopalComplex 2 where
  Face := Fin 26
  faces := facesQ
  faces_nodup := qNodup
  faces_complete := qComplete
  dim := dimQ
  dim_le := qDimLe
  le := leQ
  le_refl := qRefl
  le_antisymm := qAntisymm
  le_trans := qTrans
  le_dim := qLeDim
  inc := incQ
  inc_support := qSupport
  inc_unit := qUnit
  inc_sq_zero := qSq
  diamond := fun x y h1 h2 => ⟨_, _, (qDiamond x y h1 h2).1, (qDiamond x y h1 h2).2⟩

theorem natSmulZ (m : Nat) (x : Int) : natSmul zAbGroup m x = m * x := by
  induction m with
  | zero => simp [natSmul]; rfl
  | succ m ih => show x + natSmul zAbGroup m x = _; rw [ih]; push_cast; ring

theorem zSmulZ (z x : Int) : zSmul zAbGroup z x = z * x := by
  cases z with
  | ofNat m => exact natSmulZ m x
  | negSucc m => show -(natSmul zAbGroup (m + 1) x) = _; rw [natSmulZ, Int.negSucc_eq]; push_cast; ring

theorem bQ (c : Fin 26 → Int) (y : Fin 26) :
    boundaryFn cubeQ zAbGroup c y = (facesQ.map (fun x => incQ x y * c x)).sum := by
  unfold boundaryFn
  rw [listSumZ]
  simp only [zSmulZ]

end OMA.S_mo_439120
namespace OMA.S_mo_439120

theorem zZ : zAbGroup.zero = 0 := rfl
theorem zA (a b : Int) : zAbGroup.add a b = a + b := rfl
theorem zN (a : Int) : zAbGroup.neg a = -a := rfl

def omQ (x : Fin 26) : Int :=
  if x = 8 ∨ x = 23 ∨ x = 24 then 1 else if x = 17 ∨ x = 20 ∨ x = 25 then -1 else 0

def augQ (c : Fin 26 → Int) : Int := c 0 + c 1 + c 3 + c 4 + c 9 + c 10 + c 12 + c 13

def b1Q (c : Fin 26 → Int) (x : Fin 26) : Int :=
  if x = 17 then c 2 + c 11 else if x = 20 then c 2 else if x = 23 then c 5
  else if x = 24 then c 6 else if x = 25 then c 7 else 0

def b0Q (c : Fin 26 → Int) (x : Fin 26) : Int :=
  if x = 2 then -c 1 else if x = 5 then -c 4 else if x = 6 then -c 3 - c 4
  else if x = 11 then -c 10 else if x = 14 then -c 13 else if x = 15 then -c 12 - c 13
  else if x = 18 then -c 9 - c 10 - c 12 - c 13 else 0

theorem cyc2 (c : Fin 26 → Int) (hc : IsCycle cubeQ zAbGroup 2 c) : ∀ x : Fin 26, c x = c 8 * omQ x := by
  obtain ⟨cch, cbd⟩ := hc
  have z0 := cch (0 : Fin 26) (by decide)
  have z1 := cch (1 : Fin 26) (by decide)
  have z2 := cch (2 : Fin 26) (by decide)
  have z3 := cch (3 : Fin 26) (by decide)
  have z4 := cch (4 : Fin 26) (by decide)
  have z5 := cch (5 : Fin 26) (by decide)
  have z6 := cch (6 : Fin 26) (by decide)
  have z7 := cch (7 : Fin 26) (by decide)
  have z9 := cch (9 : Fin 26) (by decide)
  have z10 := cch (10 : Fin 26) (by decide)
  have z11 := cch (11 : Fin 26) (by decide)
  have z12 := cch (12 : Fin 26) (by decide)
  have z13 := cch (13 : Fin 26) (by decide)
  have z14 := cch (14 : Fin 26) (by decide)
  have z15 := cch (15 : Fin 26) (by decide)
  have z16 := cch (16 : Fin 26) (by decide)
  have z18 := cch (18 : Fin 26) (by decide)
  have z19 := cch (19 : Fin 26) (by decide)
  have z21 := cch (21 : Fin 26) (by decide)
  have z22 := cch (22 : Fin 26) (by decide)
  simp only [zZ] at z0 z1 z2 z3 z4 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z18 z19 z21 z22
  have e2 := cbd (2 : Fin 26)
  have e5 := cbd (5 : Fin 26)
  have e6 := cbd (6 : Fin 26)
  have e7 := cbd (7 : Fin 26)
  have e11 := cbd (11 : Fin 26)
  have e14 := cbd (14 : Fin 26)
  have e15 := cbd (15 : Fin 26)
  have e16 := cbd (16 : Fin 26)
  have e18 := cbd (18 : Fin 26)
  have e19 := cbd (19 : Fin 26)
  have e21 := cbd (21 : Fin 26)
  have e22 := cbd (22 : Fin 26)
  clear cbd cch
  simp only [bQ, zZ, zA, zN] at e2 e5 e6 e7 e11 e14 e15 e16 e18 e19 e21 e22
  simp [facesQ, incQ, dimQ, leQ, sgQ, dg] at e2 e5 e6 e7 e11 e14 e15 e16 e18 e19 e21 e22
  intro x
  fin_cases x <;> simp [omQ] <;> linarith

theorem bnd1 (c : Fin 26 → Int) (hc : IsCycle cubeQ zAbGroup 1 c) :
    ∀ y : Fin 26, boundaryFn cubeQ zAbGroup (b1Q c) y = c y := by
  obtain ⟨cch, cbd⟩ := hc
  have z0 := cch (0 : Fin 26) (by decide)
  have z1 := cch (1 : Fin 26) (by decide)
  have z3 := cch (3 : Fin 26) (by decide)
  have z4 := cch (4 : Fin 26) (by decide)
  have z8 := cch (8 : Fin 26) (by decide)
  have z9 := cch (9 : Fin 26) (by decide)
  have z10 := cch (10 : Fin 26) (by decide)
  have z12 := cch (12 : Fin 26) (by decide)
  have z13 := cch (13 : Fin 26) (by decide)
  have z17 := cch (17 : Fin 26) (by decide)
  have z20 := cch (20 : Fin 26) (by decide)
  have z23 := cch (23 : Fin 26) (by decide)
  have z24 := cch (24 : Fin 26) (by decide)
  have z25 := cch (25 : Fin 26) (by decide)
  simp only [zZ] at z0 z1 z3 z4 z8 z9 z10 z12 z13 z17 z20 z23 z24 z25
  have e0 := cbd (0 : Fin 26)
  have e1 := cbd (1 : Fin 26)
  have e3 := cbd (3 : Fin 26)
  have e4 := cbd (4 : Fin 26)
  have e9 := cbd (9 : Fin 26)
  have e10 := cbd (10 : Fin 26)
  have e12 := cbd (12 : Fin 26)
  have e13 := cbd (13 : Fin 26)
  clear cbd cch
  simp only [bQ, zZ, zA, zN] at e0 e1 e3 e4 e9 e10 e12 e13
  simp [facesQ, incQ, dimQ, leQ, sgQ, dg] at e0 e1 e3 e4 e9 e10 e12 e13
  intro y
  fin_cases y <;> simp [bQ, facesQ, incQ, dimQ, leQ, sgQ, dg, b1Q] <;> linarith

theorem bnd0 (c : Fin 26 → Int) (hc : IsCycle cubeQ zAbGroup 0 c) :
    ∀ y : Fin 26, boundaryFn cubeQ zAbGroup (b0Q c) y = (if y = 0 then augQ c else 0) - c y := by
  obtain ⟨cch, cbd⟩ := hc
  have z2 := cch (2 : Fin 26) (by decide)
  have z5 := cch (5 : Fin 26) (by decide)
  have z6 := cch (6 : Fin 26) (by decide)
  have z7 := cch (7 : Fin 26) (by decide)
  have z8 := cch (8 : Fin 26) (by decide)
  have z11 := cch (11 : Fin 26) (by decide)
  have z14 := cch (14 : Fin 26) (by decide)
  have z15 := cch (15 : Fin 26) (by decide)
  have z16 := cch (16 : Fin 26) (by decide)
  have z17 := cch (17 : Fin 26) (by decide)
  have z18 := cch (18 : Fin 26) (by decide)
  have z19 := cch (19 : Fin 26) (by decide)
  have z20 := cch (20 : Fin 26) (by decide)
  have z21 := cch (21 : Fin 26) (by decide)
  have z22 := cch (22 : Fin 26) (by decide)
  have z23 := cch (23 : Fin 26) (by decide)
  have z24 := cch (24 : Fin 26) (by decide)
  have z25 := cch (25 : Fin 26) (by decide)
  simp only [zZ] at z2 z5 z6 z7 z8 z11 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25
  clear cbd cch
  intro y
  fin_cases y <;> simp [bQ, facesQ, incQ, dimQ, leQ, sgQ, dg, b0Q, augQ] <;> linarith

theorem wd0 (a b : Fin 26 → Int) (h : ∀ y : Fin 26, boundaryFn cubeQ zAbGroup a y = b y) :
    augQ b = 0 := by
  have e0 := h (0 : Fin 26)
  have e1 := h (1 : Fin 26)
  have e3 := h (3 : Fin 26)
  have e4 := h (4 : Fin 26)
  have e9 := h (9 : Fin 26)
  have e10 := h (10 : Fin 26)
  have e12 := h (12 : Fin 26)
  have e13 := h (13 : Fin 26)
  clear h
  simp only [bQ, zZ, zA, zN] at e0 e1 e3 e4 e9 e10 e12 e13
  simp [facesQ, incQ, dimQ, leQ, sgQ, dg] at e0 e1 e3 e4 e9 e10 e12 e13
  simp only [augQ]
  linarith

end OMA.S_mo_439120
namespace OMA.S_mo_439120

def isoComp {A B C : Type} {G : AbGroup A} {H : AbGroup B} {K : AbGroup C}
    (f : AbGroupIso G H) (g : AbGroupIso H K) : AbGroupIso G K where
  toHom := ⟨fun x => g.toHom.toFun (f.toHom.toFun x), fun x y => by rw [f.toHom.map_add, g.toHom.map_add]⟩
  invHom := ⟨fun x => f.invHom.toFun (g.invHom.toFun x), fun x y => by rw [g.invHom.map_add, f.invHom.map_add]⟩
  left_inv := fun x => by simp only [g.left_inv, f.left_inv]
  right_inv := fun x => by simp only [f.right_inv, g.right_inv]

def isoSymm {A B : Type} {G : AbGroup A} {H : AbGroup B} (f : AbGroupIso G H) : AbGroupIso H G :=
  ⟨f.invHom, f.toHom, f.right_inv, f.left_inv⟩

theorem omZero : ∀ x : Fin 26, (dimQ x : Int) ≠ 2 → omQ x = 0 := by decide
theorem omCyc : ∀ y : Fin 26, (facesQ.map (fun x => incQ x y * omQ x)).sum = 0 := by decide
theorem inc0 : ∀ y : Fin 26, incQ 0 y = 0 := by decide

theorem cycOm (m : Int) : IsCycle cubeQ zAbGroup 2 (fun x : Fin 26 => m * omQ x) := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · show m * omQ x = 0
    rw [omZero x hx, mul_zero]
  · rw [bQ]
    have h := omCyc y
    calc (facesQ.map (fun x => incQ x y * (m * omQ x))).sum
        = (facesQ.map (fun x => m * (incQ x y * omQ x))).sum := by
          congr 1; apply List.map_congr_left; intro x _; ring
      _ = 0 := by rw [List.sum_map_mul_left, h, mul_zero]

def iso2 : AbGroupIso (homGrp cubeQ zAbGroup 2) zAbGroup where
  toHom := ⟨Quot.lift (fun a => a.1 (8 : Fin 26)) (fun a b h => by
      obtain ⟨_, b', hb', hbd⟩ := h
      have h0 : ∀ x : Fin 26, b' x = 0 := fun x => hb' x (by
        have := qDimLe x
        show ((dimQ x : Nat) : Int) ≠ 2 + 1
        omega)
      have := hbd (8 : Fin 26)
      rw [bQ] at this
      simp [h0, zA, zN] at this
      linarith),
    fun x y => by
      induction x using Quot.ind; induction y using Quot.ind; rfl⟩
  invHom := ⟨fun m => Quot.mk _ ⟨fun x : Fin 26 => m * omQ x, cycOm m⟩, fun m m' =>
    congrArg (Quot.mk _) (Subtype.ext (funext fun x => by
      show (m + m') * omQ x = m * omQ x + m' * omQ x
      ring))⟩
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk a =>
      exact congrArg (Quot.mk _) (Subtype.ext (funext fun x => (cyc2 a.1 a.2 x).symm))
  right_inv := by
    intro m
    show m * omQ 8 = m
    simp [omQ]

theorem b1Z (c : Fin 26 → Int) : ∀ x : Fin 26, (dimQ x : Int) ≠ 1 + 1 → b1Q c x = 0 := by
  intro x hx
  fin_cases x <;> simp_all [b1Q, dimQ, dg]

theorem b0Z (c : Fin 26 → Int) : ∀ x : Fin 26, (dimQ x : Int) ≠ 0 + 1 → b0Q c x = 0 := by
  intro x hx
  fin_cases x <;> simp_all [b0Q, dimQ, dg]

def iso1 : AbGroupIso (homGrp cubeQ zAbGroup 1) unitAbGroup where
  toHom := ⟨fun _ => (), fun _ _ => rfl⟩
  invHom := ⟨fun _ => (homGrp cubeQ zAbGroup 1).zero, fun _ _ =>
    congrArg (Quot.mk _) (Subtype.ext (funext fun x => rfl))⟩
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk a =>
      refine (Quot.sound ?_).symm
      refine ⟨fun x hx => ?_, b1Q a.1, b1Z a.1, fun y => ?_⟩
      · show a.1 x + -0 = 0
        rw [a.2.1 x hx]; rfl
      · rw [bnd1 a.1 a.2 y]
        show a.1 y = a.1 y + -0
        ring
  right_inv := fun _ => rfl

theorem rel0 (c : Fin 26 → Int) (hc : IsCycle cubeQ zAbGroup 0 c) (hd) :
    HomologyRel cubeQ zAbGroup 0 ⟨fun x : Fin 26 => if x = 0 then augQ c else 0, hd⟩ ⟨c, hc⟩ := by
  refine ⟨fun x hx => ?_, b0Q c, b0Z c, fun y => ?_⟩
  · have hx0 : x ≠ (0 : Fin 26) := by
      rintro rfl; exact hx (by decide)
    show (if x = (0 : Fin 26) then augQ c else 0) + -(c x) = 0
    rw [hc.1 x hx]; simp [hx0]; rfl
  · rw [bnd0 c hc y]
    show _ = (if y = (0 : Fin 26) then augQ c else 0) + -(c y)
    ring

def iso0 : AbGroupIso (homGrp cubeQ zAbGroup 0) zAbGroup where
  toHom := ⟨Quot.lift (fun a => augQ a.1) (fun a b h => by
      obtain ⟨_, b', _, hbd⟩ := h
      have := wd0 b' _ hbd
      simp only [augQ, zA, zN] at this ⊢
      linarith),
    fun x y => by
      induction x using Quot.ind with
      | mk a =>
      induction y using Quot.ind with
      | mk b =>
      show augQ (fun x => a.1 x + b.1 x) = augQ a.1 + augQ b.1
      simp only [augQ]; ring⟩
  invHom := ⟨fun m => Quot.mk _ ⟨fun x : Fin 26 => if x = 0 then m else 0, by
      refine ⟨fun x hx => ?_, fun y => ?_⟩
      · have hx0 : x ≠ (0 : Fin 26) := by
          rintro rfl; exact hx (by decide)
        show (if x = (0 : Fin 26) then m else 0) = 0
        simp [hx0]
      · rw [bQ]
        have : ∀ x : Fin 26, incQ x y * (if x = 0 then m else 0) = 0 := by
          intro x
          split_ifs with h
          · subst h; rw [inc0 y, zero_mul]
          · rw [mul_zero]
        simp only [this]
        simp; rfl⟩, fun m m' =>
    congrArg (Quot.mk _) (Subtype.ext (funext fun x => by
      show (if x = (0 : Fin 26) then m + m' else 0) = (if x = (0 : Fin 26) then m else 0) + (if x = (0 : Fin 26) then m' else 0)
      split_ifs <;> simp))⟩
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk a =>
      show Quot.mk (HomologyRel cubeQ zAbGroup 0) ⟨fun x : Fin 26 => if x = 0 then augQ a.1 else 0, _⟩ = Quot.mk _ a
      exact Quot.sound (rel0 a.1 a.2 _)
  right_inv := by
    intro m
    show augQ (fun x : Fin 26 => if x = 0 then m else 0) = m
    simp [augQ]

theorem part4 : ∃ Q : PolytopalComplex 2,
      faceCount Q 0 = 8 ∧ faceCount Q 1 = 12 ∧ faceCount Q 2 = 6 ∧
      faceCount (dualComplex Q) 0 = 6 ∧ faceCount (dualComplex Q) 1 = 12 ∧
      faceCount (dualComplex Q) 2 = 8 ∧
      eulerChar Q = 2 ∧ eulerChar (dualComplex Q) = 2 ∧
      (∃ H0 : AbGroup (Homology Q zAbGroup 0),
        IsCanonicalHomologyGroup Q zAbGroup 0 H0 ∧ Nonempty (AbGroupIso H0 zAbGroup)) ∧
      (∃ H1 : AbGroup (Homology Q zAbGroup 1),
        IsCanonicalHomologyGroup Q zAbGroup 1 H1 ∧ Nonempty (AbGroupIso H1 unitAbGroup)) ∧
      (∃ H2 : AbGroup (Homology Q zAbGroup 2),
        IsCanonicalHomologyGroup Q zAbGroup 2 H2 ∧ Nonempty (AbGroupIso H2 zAbGroup)) ∧
      (∃ C2 : AbGroup (Cohomology (dualComplex Q) zAbGroup 2),
        IsCanonicalCohomologyGroup (dualComplex Q) zAbGroup 2 C2 ∧ Nonempty (AbGroupIso C2 zAbGroup)) ∧
      (∃ C1 : AbGroup (Cohomology (dualComplex Q) zAbGroup 1),
        IsCanonicalCohomologyGroup (dualComplex Q) zAbGroup 1 C1 ∧ Nonempty (AbGroupIso C1 unitAbGroup)) ∧
      (∃ C0 : AbGroup (Cohomology (dualComplex Q) zAbGroup 0),
        IsCanonicalCohomologyGroup (dualComplex Q) zAbGroup 0 C0 ∧ Nonempty (AbGroupIso C0 zAbGroup)) := by
  refine ⟨cubeQ, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨_, homCanon _ _ _, ⟨iso0⟩⟩, ⟨_, homCanon _ _ _, ⟨iso1⟩⟩, ⟨_, homCanon _ _ _, ⟨iso2⟩⟩,
    ⟨_, cohCanon _ _ _, ⟨isoComp (isoSymm (isoHC cubeQ zAbGroup 2 0 (by norm_num))) iso0⟩⟩,
    ⟨_, cohCanon _ _ _, ⟨isoComp (isoSymm (isoHC cubeQ zAbGroup 1 1 (by norm_num))) iso1⟩⟩,
    ⟨_, cohCanon _ _ _, ⟨isoComp (isoSymm (isoHC cubeQ zAbGroup 0 2 (by norm_num))) iso2⟩⟩⟩

end OMA.S_mo_439120

theorem OMA.solution : type_of% @OMA.S_mo_439120.main :=
  ⟨OMA.S_mo_439120.part1, OMA.S_mo_439120.part2, OMA.S_mo_439120.part3, OMA.S_mo_439120.part4⟩
