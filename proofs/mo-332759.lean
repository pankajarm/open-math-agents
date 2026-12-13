import OMAStatements.S_mo_332759
import Mathlib.Tactic

open OMA.S_mo_332759

theorem w25e_hom_ext {m n : Nat} : ∀ (f g : SimplexHom m n), (∀ i, f.toFun i = g.toFun i) → f = g
  | ⟨f1, _⟩, ⟨g1, _⟩, h => by
    have e : f1 = g1 := funext h
    subst e
    rfl

def w25eV (n : Nat) (j : Fin (n + 1)) : SimplexHom 0 n where
  toFun _ := j
  mono _ _ _ := Nat.le_refl _

def w25eV0 (n : Nat) : SimplexHom 0 n := w25eV n ⟨0, Nat.zero_lt_succ n⟩

def w25eE (N : Nat) (i j : Fin (N + 1)) (h : i.val ≤ j.val) : SimplexHom 1 N where
  toFun t := if t.val = 0 then i else j
  mono a b hab := by
    show (if a.val = 0 then i else j).val ≤ (if b.val = 0 then i else j).val
    by_cases ha : a.val = 0
    · by_cases hb : b.val = 0
      · rw [if_pos ha, if_pos hb]
      · rw [if_pos ha, if_neg hb]; exact h
    · have hb : ¬ b.val = 0 := by omega
      rw [if_neg ha, if_neg hb]

theorem w25e_vert_eq {N : Nat} (a : SimplexHom 0 N) :
    a = w25eV N (a.toFun ⟨0, Nat.zero_lt_succ 0⟩) :=
  w25e_hom_ext _ _ (fun t => by
    have ht : t = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by show t.val = 0; have := t.isLt; omega)
    subst ht; rfl)

theorem w25e_vert_const {N : Nat} {Q : Type} (P : SimplexHom 0 N → Q)
    (hP : ∀ E : SimplexHom 1 N, P (SimplexHom.comp E delta0) = P (SimplexHom.comp E delta1))
    (a b : SimplexHom 0 N) : P a = P b := by
  have hv : ∀ i j : Fin (N+1), P (w25eV N i) = P (w25eV N j) := by
    intro i j
    rcases Nat.le_total i.val j.val with h | h
    · have e0 : SimplexHom.comp (w25eE N i j h) delta0 = w25eV N j :=
        w25e_hom_ext _ _ (fun _ => rfl)
      have e1 : SimplexHom.comp (w25eE N i j h) delta1 = w25eV N i :=
        w25e_hom_ext _ _ (fun _ => rfl)
      have := hP (w25eE N i j h)
      rw [e0, e1] at this
      exact this.symm
    · have e0 : SimplexHom.comp (w25eE N j i h) delta0 = w25eV N i :=
        w25e_hom_ext _ _ (fun _ => rfl)
      have e1 : SimplexHom.comp (w25eE N j i h) delta1 = w25eV N j :=
        w25e_hom_ext _ _ (fun _ => rfl)
      have := hP (w25eE N j i h)
      rw [e0, e1] at this
      exact this
  calc P a = P (w25eV N (a.toFun ⟨0, Nat.zero_lt_succ 0⟩)) := congrArg P (w25e_vert_eq a)
    _ = P (w25eV N (b.toFun ⟨0, Nat.zero_lt_succ 0⟩)) := hv _ _
    _ = P b := congrArg P (w25e_vert_eq b).symm

/-! Part 1 -/

def w25eToFork {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (c : SimplicialCocone X Y) :
    TruncatedFork X Y where
  leg0 := c.leg 0
  coeq := by rw [c.compat delta0, c.compat delta1]

theorem w25e_fork_vert {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (f : TruncatedFork X Y)
    (n : Nat) (j : Fin (n+1)) :
    C.comp f.leg0 (X.map (w25eV n j)) = C.comp f.leg0 (X.map (w25eV0 n)) := by
  have h0 : w25eV n j = SimplexHom.comp (w25eE n ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)) delta0 :=
    w25e_hom_ext _ _ (fun _ => rfl)
  have h1 : w25eV0 n = SimplexHom.comp (w25eE n ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)) delta1 :=
    w25e_hom_ext _ _ (fun _ => rfl)
  rw [h0, h1, X.map_comp, X.map_comp, ← C.comp_assoc, ← C.comp_assoc, f.coeq]

def w25eOfFork {C : Cat} {X : SimplicialObj C} {Y : C.Obj} (f : TruncatedFork X Y) :
    SimplicialCocone X Y where
  leg n := C.comp f.leg0 (X.map (w25eV0 n))
  compat := fun {m n} α => by
    show C.comp (C.comp f.leg0 (X.map (w25eV0 m))) (X.map α) = C.comp f.leg0 (X.map (w25eV0 n))
    rw [C.comp_assoc, ← X.map_comp]
    have e : SimplexHom.comp α (w25eV0 m) = w25eV n (α.toFun ⟨0, Nat.zero_lt_succ m⟩) :=
      w25e_hom_ext _ _ (fun _ => rfl)
    rw [e, w25e_fork_vert f n]

theorem w25e_cocone_ext {C : Cat} {X : SimplicialObj C} {Y : C.Obj} :
    ∀ (c d : SimplicialCocone X Y), (∀ n, c.leg n = d.leg n) → c = d
  | ⟨l1, _⟩, ⟨l2, _⟩, h => by
    have e : l1 = l2 := funext h
    subst e
    rfl

theorem w25e_fork_ext {C : Cat} {X : SimplicialObj C} {Y : C.Obj} :
    ∀ (f g : TruncatedFork X Y), f.leg0 = g.leg0 → f = g
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem w25e_part1 (C : Cat) (X : SimplicialObj C) (Y : C.Obj) :
      ∃ (toFork : SimplicialCocone X Y → TruncatedFork X Y)
        (ofFork : TruncatedFork X Y → SimplicialCocone X Y),
        (∀ c, (toFork c).leg0 = c.leg 0) ∧
        (∀ c, ofFork (toFork c) = c) ∧
        (∀ f, toFork (ofFork f) = f) := by
  refine ⟨w25eToFork, w25eOfFork, fun c => rfl, fun c => ?_, fun f => ?_⟩
  · exact w25e_cocone_ext _ _ (fun n => c.compat (w25eV0 n))
  · apply w25e_fork_ext
    show C.comp f.leg0 (X.map (w25eV0 0)) = f.leg0
    have e : w25eV0 0 = SimplexHom.id 0 :=
      w25e_hom_ext _ _ (fun t => Fin.ext (by show 0 = t.val; have := t.isLt; omega))
    rw [e, X.map_id, C.comp_id]

/-! Part 2 -/

def w25eToDiagFun (F : SimplicialSSet) (k : Nat) :
    (coendRealization F).simplex k → (diagSSet F).simplex k :=
  Quot.lift (fun r => (F.face r.coord).toFun r.val) (by
    intro a b h
    cases h with
    | step α x β => exact (F.face_comp α β k x).symm)

def w25eToDiag (F : SimplicialSSet) : SSetHom (coendRealization F) (diagSSet F) where
  toFun {k} := w25eToDiagFun F k
  natural := fun {m n} γ x => by
    revert x
    refine Quot.ind (fun r => ?_)
    show (F.face (SimplexHom.comp r.coord γ)).toFun ((F.level r.deg).map γ r.val) =
      (F.face γ).toFun ((F.level n).map γ ((F.face r.coord).toFun r.val))
    rw [F.face_comp, (F.face r.coord).natural]

def w25eOfDiag (F : SimplicialSSet) : SSetHom (diagSSet F) (coendRealization F) where
  toFun {k} x := Quot.mk (CoendRel F k) ⟨k, x, SimplexHom.id k⟩
  natural := fun {m n} γ x =>
    Quot.sound (CoendRel.step γ ((F.level n).map γ x) (SimplexHom.id m))

theorem w25e_diag_inv (F : SimplicialSSet) (k : Nat) (x : (diagSSet F).simplex k) :
    (w25eToDiag F).toFun ((w25eOfDiag F).toFun x) = x := F.face_id k k x

theorem w25e_part2 (F : SimplicialSSet) :
      ∃ (toDiag : SSetHom (coendRealization F) (diagSSet F))
        (ofDiag : SSetHom (diagSSet F) (coendRealization F)),
        (∀ k x, toDiag.toFun (n := k) (ofDiag.toFun x) = x) ∧
        (∀ k y, ofDiag.toFun (n := k) (toDiag.toFun y) = y) := by
  refine ⟨w25eToDiag F, w25eOfDiag F, fun k x => w25e_diag_inv F k x, fun k y => ?_⟩
  revert y
  refine Quot.ind (fun r => ?_)
  exact Quot.sound (CoendRel.step r.coord r.val (SimplexHom.id k))

/-! Part 3 -/

theorem w25e_mor3 {k p : Nat} (σ : NerveSimplex k) {a b c d : Fin (k+1)} (h1 : a.val ≤ b.val)
    (h2 : b.val ≤ c.val) (h3 : c.val ≤ d.val) (x : SimplexHom p (σ.obj d)) :
    SimplexHom.comp (σ.mor h1) (SimplexHom.comp (σ.mor h2) (SimplexHom.comp (σ.mor h3) x)) =
      SimplexHom.comp (σ.mor (Nat.le_trans h1 (Nat.le_trans h2 h3))) x := by
  rw [σ.mor_comp h1 (Nat.le_trans h2 h3), σ.mor_comp h2 h3]
  rfl

theorem w25e_faceB (F : SimplicialSSet) {a b c m k : Nat} (φ : SimplexHom b a) (ψ : SimplexHom a c)
    (γ : SimplexHom m k) (v : (F.level c).simplex k) :
    (F.face φ).toFun ((F.level a).map γ ((F.face ψ).toFun v)) =
      (F.level b).map γ ((F.face (SimplexHom.comp ψ φ)).toFun v) := by
  rw [(F.face φ).natural, F.face_comp]

def w25eAugFun (F : SimplicialSSet) (p k : Nat) (s : BKRepSimplex F p k) : (F.level p).simplex k :=
  (F.face (SimplexHom.comp (s.nerve.mor (i := ⟨0, Nat.zero_lt_succ k⟩) (j := ⟨k, Nat.lt_succ_self k⟩)
    (Nat.zero_le k)) s.anchor)).toFun s.val

theorem w25e_aug_nat (F : SimplicialSSet) (p : Nat) {m k : Nat} (γ : SimplexHom m k)
    (s : BKRepSimplex F p k) :
    w25eAugFun F p m (((bkReplacement F).level p).map γ s) =
      (F.level p).map γ (w25eAugFun F p k s) := by
  obtain ⟨σ, anchor, val⟩ := s
  show (F.face (SimplexHom.comp (σ.mor _) (SimplexHom.comp (σ.mor _) anchor))).toFun
      ((F.level _).map γ ((F.face (σ.mor _)).toFun val)) =
    (F.level p).map γ ((F.face (SimplexHom.comp (σ.mor _) anchor)).toFun val)
  rw [w25e_faceB, w25e_mor3]

theorem w25e_aug_comm (F : SimplicialSSet) {p q k : Nat} (α : SimplexHom p q)
    (x : BKRepSimplex F q k) :
    w25eAugFun F p k (((bkReplacement F).face α).toFun x) =
      (F.face α).toFun (w25eAugFun F q k x) := by
  obtain ⟨σ, anchor, val⟩ := x
  exact F.face_comp (SimplexHom.comp (σ.mor (i := ⟨0, Nat.zero_lt_succ k⟩)
    (j := ⟨k, Nat.lt_succ_self k⟩) (Nat.zero_le k)) anchor) α k val

def w25eAug (F : SimplicialSSet) : SimplicialSSetHom (bkReplacement F) F where
  comp p := {
    toFun := fun s => w25eAugFun F p _ s
    natural := fun γ s => w25e_aug_nat F p γ s }
  comm := fun α _ x => w25e_aug_comm F α x

def w25eToBKFun (F : SimplicialSSet) (k : Nat) :
    (truncatedCoeq (bkReplacement F)).simplex k → (bkHocolim F).simplex k :=
  Quot.lift (fun (s : BKRepSimplex F 0 k) => (⟨s.nerve, s.val⟩ : BKSimplex F k)) (by
    intro a b h
    cases h with
    | step x => rfl)

def w25eToBK (F : SimplicialSSet) : SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F) where
  toFun {k} := w25eToBKFun F k
  natural := fun {m k} γ x => by
    revert x
    refine Quot.ind (fun s => ?_)
    rfl

theorem w25e_anchor (F : SimplicialSSet) {k : Nat} (σ : NerveSimplex k)
    (v : (F.level (σ.obj ⟨0, Nat.zero_lt_succ k⟩)).simplex k)
    (a b : SimplexHom 0 (σ.obj ⟨k, Nat.lt_succ_self k⟩)) :
    (Quot.mk (CoeqRel (bkReplacement F) k) (⟨σ, a, v⟩ : BKRepSimplex F 0 k) :
      (truncatedCoeq (bkReplacement F)).simplex k) =
      Quot.mk (CoeqRel (bkReplacement F) k) (⟨σ, b, v⟩ : BKRepSimplex F 0 k) :=
  w25e_vert_const (fun a => (Quot.mk (CoeqRel (bkReplacement F) k)
      (⟨σ, a, v⟩ : BKRepSimplex F 0 k) : (truncatedCoeq (bkReplacement F)).simplex k))
    (fun E => Quot.sound (@CoeqRel.step (bkReplacement F) k (⟨σ, E, v⟩ : BKRepSimplex F 1 k))) a b

def w25eOfBK (F : SimplicialSSet) : SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)) where
  toFun {k} s := Quot.mk (CoeqRel (bkReplacement F) k)
    (⟨s.nerve, w25eV0 _, s.val⟩ : BKRepSimplex F 0 k)
  natural := fun {m k} γ s => by
    obtain ⟨σ, val⟩ := s
    exact w25e_anchor F (σ.reindex γ) _ _ _

theorem w25e_cmp_vert (F : SimplicialSSet) {N k : Nat} (y : (F.level N).simplex k)
    (a b : SimplexHom 0 N) :
    (Quot.mk (CoeqRel F k) ((F.face a).toFun y) : (truncatedCoeq F).simplex k) =
      Quot.mk (CoeqRel F k) ((F.face b).toFun y) :=
  w25e_vert_const (fun a => (Quot.mk (CoeqRel F k) ((F.face a).toFun y) :
      (truncatedCoeq F).simplex k))
    (fun E => by
      show Quot.mk _ ((F.face (SimplexHom.comp E delta0)).toFun y) =
        Quot.mk _ ((F.face (SimplexHom.comp E delta1)).toFun y)
      rw [F.face_comp, F.face_comp]
      exact Quot.sound (CoeqRel.step ((F.face E).toFun y))) a b

def w25eCmp (F : SimplicialSSet) : SSetHom (bkHocolim F) (truncatedCoeq F) where
  toFun {k} s := Quot.mk (CoeqRel F k) ((F.face (w25eV0 (s.nerve.obj ⟨0, Nat.zero_lt_succ k⟩))).toFun s.val)
  natural := fun {m k} γ s => by
    obtain ⟨σ, val⟩ := s
    show Quot.mk (CoeqRel F m) ((F.face (w25eV0 _)).toFun
        ((F.level _).map γ ((F.face (σ.mor _)).toFun val))) =
      (truncatedCoeq F).map γ (Quot.mk (CoeqRel F k) ((F.face (w25eV0 _)).toFun val))
    rw [w25e_faceB]
    exact congrArg ((truncatedCoeq F).map γ) (w25e_cmp_vert F val _ _)

theorem w25e_part3 (F : SimplicialSSet) :
      ∃ (aug : SimplicialSSetHom (bkReplacement F) F)
        (toBK : SSetHom (truncatedCoeq (bkReplacement F)) (bkHocolim F))
        (ofBK : SSetHom (bkHocolim F) (truncatedCoeq (bkReplacement F)))
        (cmp : SSetHom (bkHocolim F) (truncatedCoeq F)),
        (∀ k x, toBK.toFun (n := k) (ofBK.toFun x) = x) ∧
        (∀ k y, ofBK.toFun (n := k) (toBK.toFun y) = y) ∧
        (∀ k (s : BKRepSimplex F 0 k),
          cmp.toFun (toBK.toFun (Quot.mk (CoeqRel (bkReplacement F) k) s)) =
            Quot.mk (CoeqRel F k) ((aug.comp 0).toFun s)) := by
  refine ⟨w25eAug F, w25eToBK F, w25eOfBK F, w25eCmp F, fun k x => rfl, fun k y => ?_,
    fun k s => ?_⟩
  · revert y
    refine Quot.ind (fun s => ?_)
    obtain ⟨σ, a, v⟩ := s
    exact w25e_anchor F σ v _ _
  · obtain ⟨σ, a, v⟩ := s
    exact w25e_cmp_vert F v _ _

/-! Part 4 -/

abbrev w25eS (n : Nat) : Type := {c : Fin (n+1) → Bool // c ⟨0, Nat.zero_lt_succ n⟩ = false}

theorem w25e_bb : ∀ a : Bool, bne a a = false := by decide
theorem w25e_b0 : ∀ a : Bool, bne a false = a := by decide
theorem w25e_b3 : ∀ a b d : Bool, bne a d = bne (bne a b) (bne d b) := by decide

def w25eSmap {m n : Nat} (α : SimplexHom m n) (c : w25eS n) : w25eS m :=
  ⟨fun i => bne (c.1 (α.toFun i)) (c.1 (α.toFun ⟨0, Nat.zero_lt_succ m⟩)), w25e_bb _⟩

theorem w25e_Smap_id (n : Nat) (c : w25eS n) : w25eSmap (SimplexHom.id n) c = c := by
  apply Subtype.ext
  funext i
  show bne (c.1 i) (c.1 ⟨0, Nat.zero_lt_succ n⟩) = c.1 i
  rw [c.2, w25e_b0]

theorem w25e_Smap_comp {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) (c : w25eS n) :
    w25eSmap (SimplexHom.comp g f) c = w25eSmap f (w25eSmap g c) := by
  apply Subtype.ext
  funext i
  exact w25e_b3 _ _ _

def w25eF : SimplicialSSet where
  level p := {
    simplex := fun _ => w25eS p
    map := fun _ x => x
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl }
  face α := {
    toFun := fun x => w25eSmap α x
    natural := fun _ _ => rfl }
  face_id p _ x := w25e_Smap_id p x
  face_comp g f _ x := w25e_Smap_comp g f x

def w25eConstNerve (k n : Nat) : NerveSimplex k where
  obj _ := n
  mor _ := SimplexHom.id n
  mor_id _ := rfl
  mor_comp _ _ := rfl

def w25eA : w25eS 1 := ⟨fun i => decide (i.val = 1), rfl⟩
def w25eB : w25eS 1 := ⟨fun _ => false, rfl⟩
def w25eS1 : BKSimplex w25eF 1 := ⟨w25eConstNerve 1 0, (⟨fun _ => false, rfl⟩ : w25eS 0)⟩
def w25eS2 : BKSimplex w25eF 1 := ⟨w25eConstNerve 1 1, (⟨fun _ => false, rfl⟩ : w25eS 1)⟩

theorem w25e_part4 : ∃ (F : SimplicialSSet),
      (∀ x y : (truncatedCoeq F).simplex 1, x = y) ∧
      (∃ u v : (coendRealization F).simplex 1, u ≠ v) ∧
      (∃ u v : (truncatedCoeq (bkReplacement F)).simplex 1, u ≠ v) := by
  refine ⟨w25eF, ?_, ?_, ?_⟩
  · intro x y
    revert x y
    refine Quot.ind (fun (a : w25eS 0) => Quot.ind (fun (b : w25eS 0) => ?_))
    have hab : a = b := by
      apply Subtype.ext
      funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by show i.val = 0; have := i.isLt; omega)
      subst hi
      rw [a.2, b.2]
    rw [hab]
  · refine ⟨(w25eOfDiag w25eF).toFun (n := 1) w25eA, (w25eOfDiag w25eF).toFun (n := 1) w25eB,
      fun h => ?_⟩
    have h2 : w25eA = w25eB :=
      (w25e_diag_inv w25eF 1 w25eA).symm.trans
        ((congrArg (w25eToDiag w25eF).toFun h).trans (w25e_diag_inv w25eF 1 w25eB))
    have h3 : true = false := congrArg (fun c : w25eS 1 => c.1 ⟨1, Nat.lt_succ_self 1⟩) h2
    exact Bool.noConfusion h3
  · refine ⟨(w25eOfBK w25eF).toFun (n := 1) w25eS1, (w25eOfBK w25eF).toFun (n := 1) w25eS2,
      fun h => ?_⟩
    have h2 := congrArg (w25eToBK w25eF).toFun h
    have h3 : (0:Nat) = 1 :=
      congrArg (fun s : BKSimplex w25eF 1 => s.nerve.obj ⟨0, Nat.zero_lt_succ 1⟩) h2
    exact Nat.zero_ne_one h3

theorem OMA.solution : type_of% @OMA.S_mo_332759.main :=
  ⟨w25e_part1, w25e_part2, w25e_part3, w25e_part4⟩
