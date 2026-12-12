import OMAStatements.S_mo_351366
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_351366

namespace OMA.X351366

/-- shape predicate: bwd^p, then fwd, then only bwd -/
def Good : List Dir → Prop
  | [] => False
  | .fwd :: t => ∀ d ∈ t, d = .bwd
  | .bwd :: t => Good t

lemma back {R : RelCat} (h23 : HasTwoOutOfThree R) :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y} (α : HammockMorFrom R αX z₁ z₂),
      (∀ d ∈ s, d = .bwd) → R.W αX ∧ IsDKHammock α := by
  intro s X₁ X₂ Y αX z₁ z₂ α
  induction α with
  | nil Y => intro _; exact ⟨R.w_id Y, trivial⟩
  | consFwd αM hsq rest ih => intro h; exact absurd (h _ List.mem_cons_self) (by simp)
  | @consBwd s X₁ X₂ M₁ M₂ Y αX αM w₁ hw₁ w₂ hw₂ r₁ r₂ hsq rest ih =>
    intro h
    obtain ⟨hM, hr⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    refine ⟨?_, hM, hr⟩
    have : R.W (R.cat.comp αX w₁) := by rw [hsq]; exact R.w_comp hM hw₂
    exact (h23 w₁ αX).1 hw₁ this

lemma front {R : RelCat} (h23 : HasTwoOutOfThree R) :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y} (α : HammockMorFrom R αX z₁ z₂),
      Good s → R.W αX → IsDKHammock α := by
  intro s X₁ X₂ Y αX z₁ z₂ α
  induction α with
  | nil Y => intro h; exact absurd h (by simp [Good])
  | consFwd αM hsq rest ih =>
    intro h _
    exact back h23 rest (by simpa [Good] using h)
  | @consBwd s X₁ X₂ M₁ M₂ Y αX αM w₁ hw₁ w₂ hw₂ r₁ r₂ hsq rest ih =>
    intro h hX
    have : R.W (R.cat.comp w₂ αM) := by rw [← hsq]; exact R.w_comp hw₁ hX
    have hM : R.W αM := (h23 αM w₂).2 hw₂ this
    exact ⟨hM, ih h hM⟩

lemma good_outer (p q : Nat) : Good (outerBwdShape p q) := by
  induction p with
  | zero => simp [outerBwdShape, Good, List.mem_replicate]
  | succ p ih => simpa [outerBwdShape, Good, List.replicate_succ] using ih

lemma part1 : ∀ (R : RelCat), HasTwoOutOfThree R →
      ∀ (p q : Nat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R (outerBwdShape p q) X Y),
        (∀ α : RelaxedHammockMor z₁ z₂, IsDKHammock α) ∧
        Function.Bijective (Subtype.val : DKHammockMor z₁ z₂ → RelaxedHammockMor z₁ z₂) ∧
        (RelaxedConnected z₁ z₂ ↔ DKConnected z₁ z₂) := by
  intro R h23 p q X Y z₁ z₂
  have key : ∀ (z₁ z₂ : ZigZag R (outerBwdShape p q) X Y) (α : RelaxedHammockMor z₁ z₂),
      IsDKHammock α := fun z₁ z₂ α => front h23 α (good_outer p q) (R.w_id X)
  refine ⟨key z₁ z₂, ⟨Subtype.val_injective, fun α => ⟨⟨α, key z₁ z₂ α⟩, rfl⟩⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · induction h with
    | refl z => exact .refl z
    | step α => exact .step ⟨α, key _ _ α⟩
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  · induction h with
    | refl z => exact .refl z
    | step α => exact .step α.1
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2

lemma evalMor {R : RelCat} {D : SmallCat} (F : LocalizingFunctor R D) :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y} (α : HammockMorFrom R αX z₁ z₂),
      D.comp (evalZigZag F z₂) (F.map αX) = evalZigZag F z₁ := by
  intro s X₁ X₂ Y αX z₁ z₂ α
  induction α with
  | nil Y => simp [evalZigZag, F.map_id, D.id_comp]
  | @consFwd s X₁ X₂ M₁ M₂ Y αX αM f₁ f₂ r₁ r₂ hsq rest ih =>
    simp only [evalZigZag]
    rw [D.comp_assoc, ← F.map_comp, ← hsq, F.map_comp, ← D.comp_assoc, ih]
  | @consBwd s X₁ X₂ M₁ M₂ Y αX αM w₁ hw₁ w₂ hw₂ r₁ r₂ hsq rest ih =>
    simp only [evalZigZag]
    have e := congrArg F.map hsq
    rw [F.map_comp, F.map_comp] at e
    have : D.comp (F.invW hw₂).inv (F.map αX) = D.comp (F.map αM) (F.invW hw₁).inv := by
      calc D.comp (F.invW hw₂).inv (F.map αX)
          = D.comp (F.invW hw₂).inv (D.comp (D.comp (F.map αX) (F.map w₁)) (F.invW hw₁).inv) := by
            rw [D.comp_assoc, (F.invW hw₁).right_inv, D.comp_id]
        _ = D.comp (D.comp (F.invW hw₂).inv (F.map w₂)) (D.comp (F.map αM) (F.invW hw₁).inv) := by
            rw [e]; simp only [D.comp_assoc]
        _ = _ := by rw [(F.invW hw₂).left_inv, D.id_comp]
    rw [D.comp_assoc, this, ← D.comp_assoc, ih]

lemma part2 : ∀ (R : RelCat) (s : List Dir) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R s X Y),
      RelaxedConnected z₁ z₂ →
      ∀ (D : SmallCat) (F : LocalizingFunctor R D), evalZigZag F z₁ = evalZigZag F z₂ := by
  intro R s X Y z₁ z₂ h D F
  induction h with
  | refl z => rfl
  | step α =>
    have := evalMor F α
    rw [F.map_id, D.comp_id] at this
    exact this.symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2


def firstMid {R : RelCat} : ∀ {s : List Dir} {X Y : R.cat.Obj}, ZigZag R s X Y → R.cat.Obj
  | _, _, _, .nil X => X
  | _, _, _, .consFwd (Y := M) _ _ => M
  | _, _, _, .consBwd (Y := M) _ _ _ => M

lemma dkMid {R : RelCat} :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y} (α : HammockMorFrom R αX z₁ z₂),
      IsDKHammock α → ∃ h : R.cat.Hom (firstMid z₁) (firstMid z₂), R.W h := by
  intro s X₁ X₂ Y αX z₁ z₂ α hα
  cases α with
  | nil _ => exact ⟨R.cat.id _, R.w_id _⟩
  | consFwd αM hsq rest => exact ⟨αM, hα.1⟩
  | consBwd αM hsq rest => exact ⟨αM, hα.1⟩

lemma dkConnMid {R : RelCat} {s : List Dir} {X Y : R.cat.Obj}
    (hP : ∀ (z₁ z₂ : ZigZag R s X Y) (h : R.cat.Hom (firstMid z₁) (firstMid z₂)), R.W h →
      firstMid z₁ = firstMid z₂)
    {z₁ z₂ : ZigZag R s X Y} (h : DKConnected z₁ z₂) : firstMid z₁ = firstMid z₂ := by
  induction h with
  | refl z => rfl
  | step α =>
    obtain ⟨h, hW⟩ := dkMid α.1 α.2
    exact hP _ _ h hW
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

abbrev C3 : SmallCat where
  Obj := Fin 4
  Hom a b := PLift (a ≤ b)
  id a := ⟨le_refl a⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

abbrev R3 : RelCat where
  cat := C3
  W {a b} _ := a = b
  w_id _ := rfl
  w_comp h1 h2 := h1.trans h2

lemma r3_23 : HasTwoOutOfThree R3 := by
  intro X Y Z f g
  exact ⟨fun h1 h2 => h1.symm.trans h2, fun h1 h2 => h2.trans h1.symm⟩

abbrev q0 : R3.cat.Obj := (0 : Fin 4)
abbrev q1 : R3.cat.Obj := (1 : Fin 4)
abbrev q2 : R3.cat.Obj := (2 : Fin 4)
abbrev q3 : R3.cat.Obj := (3 : Fin 4)

def hom3 (a b : R3.cat.Obj) (h : (a : Fin 4) ≤ b) : R3.cat.Hom a b := ⟨h⟩

def zz3 (m : R3.cat.Obj) (h0 : (q0 : Fin 4) ≤ m) (h3 : (m : Fin 4) ≤ q3) :
    ZigZag R3 [.fwd, .bwd, .fwd] q0 q3 :=
  .consFwd (hom3 q0 m h0) (.consBwd (R3.cat.id m) (R3.w_id m) (.consFwd (hom3 m q3 h3) (.nil q3)))

lemma part3 : ∃ (R : RelCat), HasTwoOutOfThree R ∧
      ∃ (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.fwd, .bwd, .fwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
        ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂ := by
  refine ⟨R3, r3_23, q0, q3, zz3 q1 (by decide) (by decide), zz3 q2 (by decide) (by decide),
    .consFwd (hom3 q1 q2 (by decide)) rfl
      (.consBwd (hom3 q1 q2 (by decide)) rfl (.consFwd (R3.cat.id q3) rfl (.nil q3))), ?_, ?_⟩
  · intro h
    have : (1 : Fin 4) = 2 := h.1
    exact absurd this (by decide)
  · intro h
    have : (1 : Fin 4) = 2 := dkConnMid (fun z₁ z₂ h hW => hW) h
    exact absurd this (by decide)


def rel4 (a b : Fin 4) : Prop := a = b ∨ (a.val < 2 ∧ 2 ≤ b.val) ∨ (a = 0 ∧ b = 1)

instance (a b : Fin 4) : Decidable (rel4 a b) := by unfold rel4; infer_instance

lemma rel4_refl (a : Fin 4) : rel4 a a := Or.inl rfl

lemma rel4_trans : ∀ a b c : Fin 4, rel4 a b → rel4 b c → rel4 a c := by decide

abbrev C4 : SmallCat where
  Obj := Fin 4
  Hom a b := PLift (rel4 a b)
  id a := ⟨rel4_refl a⟩
  comp g f := ⟨rel4_trans _ _ _ f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

abbrev R4 : RelCat where
  cat := C4
  W {a b} _ := b = a ∨ b = 2
  w_id _ := Or.inl rfl
  w_comp {a b c} {f g} h1 h2 := by
    rcases h2 with h2 | h2
    · subst h2
      exact h1
    · exact Or.inr h2

def zz4 (m : Fin 4) (h2 : rel4 m 2) (h3 : rel4 m 3) :
    ZigZag R4 [.bwd, .fwd, .bwd] (2 : Fin 4) (3 : Fin 4) :=
  .consBwd (R := R4) (X := (2 : Fin 4)) (Y := m) (PLift.up h2) (Or.inr rfl)
    (.consFwd (R := R4) (Y := (3 : Fin 4)) (PLift.up h3)
      (.consBwd (R4.cat.id (3 : Fin 4)) (R4.w_id _) (.nil _)))

lemma aux4 : ∀ M N : Fin 4, rel4 M N → rel4 3 N → M ≠ 2 := by decide

lemma mid4 (z : ZigZag R4 [.bwd, .fwd, .bwd] (2 : Fin 4) (3 : Fin 4)) : firstMid z ≠ (2 : Fin 4) := by
  match z with
  | .consBwd _ _ (.consFwd f (.consBwd w' _ (.nil _))) => exact aux4 _ _ f.down w'.down

lemma part4 : ∃ (R : RelCat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.bwd, .fwd, .bwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
      ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂ := by
  refine ⟨R4, (2 : Fin 4), (3 : Fin 4), zz4 0 (by decide) (by decide), zz4 1 (by decide) (by decide),
    .consBwd (R := R4) (X₁ := (2 : Fin 4)) (X₂ := (2 : Fin 4)) (M₁ := (0 : Fin 4)) (M₂ := (1 : Fin 4))
      (PLift.up (by decide)) rfl (.consFwd (R4.cat.id (3 : Fin 4)) rfl
        (.consBwd (R4.cat.id (3 : Fin 4)) rfl (.nil _))), ?_, ?_⟩
  · intro h
    have : (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2 := h.1
    exact absurd this (by decide)
  · intro h
    have : (0 : Fin 4) = 1 := dkConnMid (fun z₁ z₂ h hW => by
      rcases hW with hW | hW
      · exact hW.symm
      · exact absurd hW (mid4 z₂)) h
    exact absurd this (by decide)

end OMA.X351366

theorem OMA.solution : type_of% @OMA.S_mo_351366.main :=
  ⟨OMA.X351366.part1, OMA.X351366.part2, OMA.X351366.part3, OMA.X351366.part4⟩
