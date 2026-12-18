import OMAStatements.S_mo_354702

namespace OMA.Mo354702

open OMA.S_mo_354702

/-! ## Section 1: Witness `ℚ` for `Nonempty CharZeroField` -/

private structure QRep where
  num : Int
  den : Nat
  pos : 0 < den

private def qEquiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private def qSetoid : Setoid QRep where
  r := qEquiv
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} h1 h2 => by
        unfold qEquiv at h1 h2 ⊢
        have hb : (b.den : Int) ≠ 0 := by have := b.pos; omega
        have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
          calc a.num * (c.den : Int) * (b.den : Int)
              = (a.num * (b.den : Int)) * (c.den : Int) := by
                rw [Int.mul_right_comm]
            _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
            _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
            _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
            _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
        exact Int.eq_of_mul_eq_mul_right hb h }

private abbrev Q := Quotient qSetoid

private def qMk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩

private def qAdd : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => qMk (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.pos b.pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change qEquiv _ _
      change qEquiv a₁ a₂ at ha
      change qEquiv b₁ b₂ at hb
      unfold qEquiv at ha hb ⊢
      dsimp only
      have h1 : (a₁.num * (b₁.den : Int) + b₁.num * (a₁.den : Int)) * ((a₂.den * b₂.den : Nat) : Int) =
          (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) +
          (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
        rw [Int.natCast_mul, Int.add_mul]
        congr 1
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (b₁.den : Int) (a₂.den : Int)]
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₂.den : Int) (b₂.den : Int),
              Int.mul_left_comm (a₁.den : Int) (b₂.den : Int)]
      have h2 : (a₂.num * (b₂.den : Int) + b₂.num * (a₂.den : Int)) * ((a₁.den * b₁.den : Nat) : Int) =
          (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) +
          (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
        rw [Int.natCast_mul, Int.add_mul]
        congr 1
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (b₂.den : Int) (a₁.den : Int),
              Int.mul_comm (b₂.den : Int) (b₁.den : Int)]
        · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₁.den : Int) (b₁.den : Int),
              Int.mul_left_comm (a₂.den : Int) (b₁.den : Int), Int.mul_comm (a₂.den : Int) (a₁.den : Int)]
      rw [h1, h2, ha, hb])

private def qNeg : Q → Q :=
  Quotient.lift
    (fun a => qMk (-a.num) a.den a.pos)
    (fun a b h => by
      apply Quotient.sound
      change qEquiv _ _
      change qEquiv a b at h
      unfold qEquiv at h ⊢
      dsimp only
      rw [Int.neg_mul, Int.neg_mul, h])

private def qMul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => qMk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.pos b.pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change qEquiv _ _
      change qEquiv a₁ a₂ at ha
      change qEquiv b₁ b₂ at hb
      unfold qEquiv at ha hb ⊢
      dsimp only
      rw [Int.natCast_mul, Int.natCast_mul]
      calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm b₁.num (a₂.den : Int), ← Int.mul_assoc]
        _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
        _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (a₁.den : Int) b₂.num, ← Int.mul_assoc])

private def qInv : Q → Q :=
  Quotient.lift
    (fun a =>
      if h : a.num = 0 then qMk 0 1 (by omega)
      else if hp : 0 < a.num then qMk (a.den : Int) a.num.natAbs (by omega)
      else qMk (-(a.den : Int)) a.num.natAbs (by omega))
    (fun a b hab => by
      change qEquiv a b at hab
      unfold qEquiv at hab
      by_cases ha : a.num = 0
      · have hb : b.num = 0 := by
          rw [ha, Int.zero_mul] at hab
          have hda : (a.den : Int) ≠ 0 := by have := a.pos; omega
          rcases Int.mul_eq_zero.mp hab.symm with h | h
          · exact h
          · exact absurd h hda
        simp [ha, hb]
      · have hb : b.num ≠ 0 := by
          intro hb0
          rw [hb0, Int.zero_mul] at hab
          have hdb : (b.den : Int) ≠ 0 := by have := b.pos; omega
          rcases Int.mul_eq_zero.mp hab with h | h
          · exact ha h
          · exact hdb h
        simp only [ha, hb, ↓reduceDIte]
        have hsign : (0 < a.num) ↔ (0 < b.num) := by
          constructor
          · intro hpa
            have hpos : 0 < a.num * (b.den : Int) := Int.mul_pos hpa (by have := b.pos; omega)
            rw [hab] at hpos
            by_cases hpb : 0 < b.num
            · exact hpb
            · have hle : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
              omega
          · intro hpb
            have hpos : 0 < b.num * (a.den : Int) := Int.mul_pos hpb (by have := a.pos; omega)
            rw [← hab] at hpos
            by_cases hpa : 0 < a.num
            · exact hpa
            · have hle : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
              omega
        by_cases hpa : 0 < a.num
        · have hpb := hsign.mp hpa
          simp only [hpa, hpb, ↓reduceDIte]
          apply Quotient.sound
          change qEquiv _ _
          unfold qEquiv; dsimp only
          have hae : (a.num.natAbs : Int) = a.num := by omega
          have hbe : (b.num.natAbs : Int) = b.num := by omega
          rw [hae, hbe, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num, hab]
        · have hpb : ¬ (0 < b.num) := fun h => hpa (hsign.mpr h)
          simp only [hpa, hpb, ↓reduceDIte]
          apply Quotient.sound
          change qEquiv _ _
          unfold qEquiv; dsimp only
          have hae : (a.num.natAbs : Int) = -a.num := by omega
          have hbe : (b.num.natAbs : Int) = -b.num := by omega
          rw [hae, hbe, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num, hab])

private def qField : CharZeroField where
  carrier := Q
  zero := qMk 0 1 (by omega)
  one := qMk 1 1 (by omega)
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun a b c => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    simp only [Int.natCast_mul, Int.add_mul]
    have t1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc]
    have t2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm (a.den : Int) (c.den : Int)]
    have t3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm (a.den : Int) (b.den : Int)]
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun a b => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    rw [Int.add_comm, Nat.mul_comm]
  zero_add a := by
    refine Quotient.inductionOn a fun a => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    simp
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun a => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun a b c => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    rw [Int.mul_assoc a.num, Nat.mul_assoc]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun a b => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    rw [Int.mul_comm a.num, Nat.mul_comm]
  one_mul a := by
    refine Quotient.inductionOn a fun a => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    simp
  mul_add a b c := by
    refine Quotient.inductionOn₃ a b c fun a b c => ?_
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1
    · have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
          a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
        simp only [Int.mul_assoc]
        congr 1; congr 1
        rw [Int.mul_left_comm (c.den : Int) (a.den : Int), Int.mul_left_comm (c.den : Int) (b.den : Int),
            Int.mul_left_comm (c.den : Int) (a.den : Int)]
        rw [Int.mul_left_comm (b.den : Int) (a.den : Int), Int.mul_left_comm (c.den : Int) (a.den : Int)]
        rw [Int.mul_left_comm (b.den : Int) (c.den : Int)]
      exact h1
    · have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
          a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
        simp only [Int.mul_assoc]
        congr 1; congr 1
        rw [Int.mul_left_comm (b.den : Int) (a.den : Int), Int.mul_left_comm (b.den : Int) (b.den : Int)]
        rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
      exact h2
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun a ha => ?_) ha
    have hne : a.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      change qEquiv _ _
      unfold qEquiv; dsimp only; rw [h0]; simp
    change qMul (qMk a.num a.den a.pos)
      (if h : a.num = 0 then qMk 0 1 (by omega)
       else if hp : 0 < a.num then qMk (a.den : Int) a.num.natAbs (by omega)
       else qMk (-(a.den : Int)) a.num.natAbs (by omega)) = qMk 1 1 (by omega)
    rw [dif_neg hne]
    by_cases hp : 0 < a.num
    · rw [dif_pos hp]
      apply Quotient.sound
      change qEquiv _ _
      unfold qEquiv; dsimp only
      have hae : (a.num.natAbs : Int) = a.num := by omega
      simp [Int.natCast_mul, hae, Int.mul_comm]
    · rw [dif_neg hp]
      apply Quotient.sound
      change qEquiv _ _
      unfold qEquiv; dsimp only
      have hae : (a.num.natAbs : Int) = -a.num := by omega
      simp [Int.natCast_mul, hae, Int.mul_neg, Int.mul_comm]
  ofInt m := qMk m 1 (by omega)
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add m n := by
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; dsimp only; simp
  ofInt_mul m n := by
    apply Quotient.sound
    change qEquiv _ _
    unfold qEquiv; simp
  ofInt_inj m n h := by
    have hq : qEquiv ⟨m, 1, by omega⟩ ⟨n, 1, by omega⟩ := Quotient.exact h
    unfold qEquiv at hq
    simpa using hq

/-! ## Section 2: General `CharZeroField` & `SymForm` / `DiffH3` Helpers -/

section FieldHelpers
variable (K : CharZeroField)

private theorem k_add_zero (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem k_add_neg_cancel (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add_cancel]

private theorem k_add_left_cancel {a b c : K.carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

private theorem k_neg_eq_of_add_eq_zero {a b : K.carrier} (h : K.add a b = K.zero) : a = K.neg b := by
  apply k_add_left_cancel K (a := b)
  rw [K.add_comm b a, h, k_add_neg_cancel]

private theorem k_neg_zero : K.neg K.zero = K.zero := by
  exact (k_neg_eq_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem k_neg_neg (a : K.carrier) : K.neg (K.neg a) = a := by
  exact (k_neg_eq_of_add_eq_zero K (k_add_neg_cancel K a)).symm

private theorem k_neg_add (a b : K.carrier) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply k_neg_eq_of_add_eq_zero K
  rw [K.add_assoc, K.add_comm (K.neg b), K.add_assoc, k_add_neg_cancel, k_add_zero, K.neg_add_cancel]

private theorem k_mul_one (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem k_add_mul (a b c : K.carrier) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

private theorem k_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply k_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.mul_add, K.zero_add, k_add_zero]

private theorem k_zero_mul (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private theorem k_mul_neg (a b : K.carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_neg_eq_of_add_eq_zero K
  rw [← K.mul_add, K.neg_add_cancel, k_mul_zero]

private theorem k_neg_mul (a b : K.carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private theorem k_ofInt_neg (m : Int) : K.ofInt (-m) = K.neg (K.ofInt m) := by
  apply k_neg_eq_of_add_eq_zero K
  rw [← K.ofInt_add, Int.add_left_neg, K.ofInt_zero]

private theorem k_two_ne_zero : K.ofInt 2 ≠ K.zero := by
  intro h
  rw [← K.ofInt_zero] at h
  have := K.ofInt_inj 2 0 h
  omega

private theorem k_eq_zero_of_add_self {a : K.carrier} (h : K.add a a = K.zero) : a = K.zero := by
  have h2 : K.mul (K.ofInt 2) a = K.zero := by
    have : (2 : Int) = 1 + 1 := rfl
    rw [this, K.ofInt_add, K.ofInt_one, k_add_mul, K.one_mul, h]
  have h3 := congrArg (K.mul (K.inv (K.ofInt 2))) h2
  rw [← K.mul_assoc, K.mul_comm (K.inv _), K.mul_inv_cancel _ (k_two_ne_zero K), K.one_mul, k_mul_zero] at h3
  exact h3

private theorem symForm_zero_left {n : Nat} (B : SymForm (K := K) n) (Y : Vec K n) :
    B.eval (vecZero K n) Y = K.zero := by
  have h : vecZero K n = vecSmul K K.zero (vecZero K n) := by
    funext i; simp [vecZero, vecSmul, k_zero_mul]
  rw [h, B.smul_left, k_zero_mul]

private theorem symForm_zero_right {n : Nat} (B : SymForm (K := K) n) (X : Vec K n) :
    B.eval X (vecZero K n) = K.zero := by
  rw [B.symm, symForm_zero_left]

private theorem symForm_add_right {n : Nat} (B : SymForm (K := K) n) (X Y Z : Vec K n) :
    B.eval X (vecAdd K Y Z) = K.add (B.eval X Y) (B.eval X Z) := by
  rw [B.symm, B.add_left, B.symm Y X, B.symm Z X]

private theorem symForm_smul_right {n : Nat} (B : SymForm (K := K) n) (c : K.carrier) (X Y : Vec K n) :
    B.eval X (vecSmul K c Y) = K.mul c (B.eval X Y) := by
  rw [B.symm, B.smul_left, B.symm]

private theorem symForm_neg_left {n : Nat} (B : SymForm (K := K) n) (X Y : Vec K n) :
    B.eval (vecNeg K X) Y = K.neg (B.eval X Y) := by
  have h : vecNeg K X = vecSmul K (K.neg K.one) X := by
    funext i; simp [vecNeg, vecSmul, k_neg_mul, K.one_mul]
  rw [h, B.smul_left, k_neg_mul, K.one_mul]

private theorem symForm_neg_right {n : Nat} (B : SymForm (K := K) n) (X Y : Vec K n) :
    B.eval X (vecNeg K Y) = K.neg (B.eval X Y) := by
  rw [B.symm, symForm_neg_left, B.symm]

private theorem diffH3_ext {G : CompactLieData K} {a b : DiffH3 G}
    (h : ∀ X Y, a.toInv.toSym.eval X Y = b.toInv.toSym.eval X Y) : a = b := by
  cases a with | mk ia ha =>
  cases b with | mk ib hb =>
  cases ia with | mk sa hoa =>
  cases ib with | mk sb hob =>
  cases sa with | mk ea _ _ _ =>
  cases sb with | mk eb _ _ _ =>
  have heq : ea = eb := funext fun X => funext fun Y => h X Y
  subst heq
  rfl

/-! ## Section 3: Pillar 1 (Functor `DiffH3`) -/

private theorem inDerived_map {G₁ G₂ : CompactLieData K} (φ : CompactLieHom G₁ G₂)
    {u : Vec K G₁.L.dim} (hu : InDerived G₁.L u) : InDerived G₂.L (φ.toFun u) := by
  induction hu with
  | zero =>
    have h0 : φ.toFun (vecZero K G₁.L.dim) = vecZero K G₂.L.dim := by
      have hz : vecZero K G₁.L.dim = vecSmul K K.zero (vecZero K G₁.L.dim) := by
        funext i; simp [vecZero, vecSmul, k_zero_mul]
      rw [hz, φ.map_smul]
      funext i; simp [vecZero, vecSmul, k_zero_mul]
    rw [h0]; exact InDerived.zero
  | bracket X Y =>
    rw [φ.map_bracket]; exact InDerived.bracket _ _
  | add _ _ ih₁ ih₂ =>
    rw [φ.map_add]; exact InDerived.add ih₁ ih₂
  | smul c _ ih =>
    rw [φ.map_smul]; exact InDerived.smul c ih

private def fZero (G : CompactLieData K) : DiffH3 G where
  toInv :=
    { toSym :=
        { eval := fun _ _ => K.zero
          add_left := fun _ _ _ => (K.zero_add K.zero).symm
          smul_left := fun c _ _ => (k_mul_zero K c).symm
          symm := fun _ _ => rfl }
      ad_inv := fun _ _ _ => K.zero_add K.zero }
  integral_on_derived := fun _ _ _ => ⟨0, by simp [K.ofInt_zero]⟩

private def fAdd {G : CompactLieData K} (a b : DiffH3 G) : DiffH3 G where
  toInv :=
    { toSym :=
        { eval := fun X Y => K.add (a.toInv.toSym.eval X Y) (b.toInv.toSym.eval X Y)
          add_left := fun X Y Z => by
            rw [a.toInv.toSym.add_left, b.toInv.toSym.add_left]
            rw [K.add_assoc, K.add_assoc]
            congr 1
            rw [← K.add_assoc, K.add_comm (a.toInv.toSym.eval Y Z), K.add_assoc]
          smul_left := fun c X Y => by
            rw [a.toInv.toSym.smul_left, b.toInv.toSym.smul_left, K.mul_add]
          symm := fun X Y => by rw [a.toInv.toSym.symm, b.toInv.toSym.symm] }
      ad_inv := fun X Y Z => by
        have ha := a.toInv.ad_inv X Y Z
        have hb := b.toInv.ad_inv X Y Z
        calc K.add (K.add (a.toInv.toSym.eval (G.L.bracket X Y) Z) (b.toInv.toSym.eval (G.L.bracket X Y) Z))
              (K.add (a.toInv.toSym.eval Y (G.L.bracket X Z)) (b.toInv.toSym.eval Y (G.L.bracket X Z)))
            = K.add (K.add (a.toInv.toSym.eval (G.L.bracket X Y) Z) (a.toInv.toSym.eval Y (G.L.bracket X Z)))
                (K.add (b.toInv.toSym.eval (G.L.bracket X Y) Z) (b.toInv.toSym.eval Y (G.L.bracket X Z))) := by
              rw [K.add_assoc, K.add_assoc]
              congr 1
              rw [← K.add_assoc, K.add_comm (b.toInv.toSym.eval (G.L.bracket X Y) Z), K.add_assoc]
          _ = K.add K.zero K.zero := by rw [ha, hb]
          _ = K.zero := K.zero_add K.zero }
  integral_on_derived := fun h hl hd => by
    obtain ⟨m₁, hm₁⟩ := a.integral_on_derived h hl hd
    obtain ⟨m₂, hm₂⟩ := b.integral_on_derived h hl hd
    refine ⟨m₁ + m₂, ?_⟩
    dsimp only
    rw [hm₁, hm₂, ← K.ofInt_add, Int.mul_add]

private def fNeg {G : CompactLieData K} (a : DiffH3 G) : DiffH3 G where
  toInv :=
    { toSym :=
        { eval := fun X Y => K.neg (a.toInv.toSym.eval X Y)
          add_left := fun X Y Z => by rw [a.toInv.toSym.add_left, k_neg_add]
          smul_left := fun c X Y => by rw [a.toInv.toSym.smul_left, k_mul_neg]
          symm := fun X Y => by rw [a.toInv.toSym.symm] }
      ad_inv := fun X Y Z => by
        rw [← k_neg_add, a.toInv.ad_inv, k_neg_zero] }
  integral_on_derived := fun h hl hd => by
    obtain ⟨m, hm⟩ := a.integral_on_derived h hl hd
    refine ⟨-m, ?_⟩
    dsimp only
    rw [hm, ← k_ofInt_neg, Int.mul_neg]

private def fMap {G₁ G₂ : CompactLieData K} (φ : CompactLieHom G₁ G₂) (a : DiffH3 G₂) : DiffH3 G₁ where
  toInv :=
    { toSym :=
        { eval := fun X Y => a.toInv.toSym.eval (φ.toFun X) (φ.toFun Y)
          add_left := fun X Y Z => by rw [φ.map_add, a.toInv.toSym.add_left]
          smul_left := fun c X Y => by rw [φ.map_smul, a.toInv.toSym.smul_left]
          symm := fun X Y => a.toInv.toSym.symm _ _ }
      ad_inv := fun X Y Z => by
        dsimp only
        rw [φ.map_bracket, φ.map_bracket, a.toInv.ad_inv] }
  integral_on_derived := fun h hl hd =>
    a.integral_on_derived (φ.toFun h) (φ.map_lattice h hl) (inDerived_map K φ hd)

/-! ## Section 4: Pillar 2 (Semisimple, Abelian, Orthogonality, Cartan 3-Cocycle) -/

private theorem pillar2 (G : CompactLieData K) :
    (IsSemisimple G.L → ∀ B : InvSymForm G.L,
      (∃ d : DiffH3 G, d.toInv = B) ↔
        ∀ h, G.inLattice h → ∃ m : Int, B.toSym.eval h h = K.ofInt (2 * m)) ∧
    (IsAbelian G.L → ∀ B : SymForm (K := K) G.L.dim,
      (∃ d : DiffH3 G, d.toInv.toSym = B) ∧
      (∀ d₁ d₂ : DiffH3 G, d₁.toInv.toSym = B → d₂.toInv.toSym = B → d₁ = d₂)) ∧
    (∀ (B : InvSymForm G.L) u z,
      InDerived G.L u → InCenter G.L z → B.toSym.eval u z = K.zero) ∧
    (∀ (B : InvSymForm G.L),
      (∀ X Y,
        cartanThreeForm B X X Y = K.zero ∧
        cartanThreeForm B X Y X = K.zero ∧
        cartanThreeForm B Y X X = K.zero) ∧
      (∀ X₀ X₁ X₂ X₃,
        ceDiffThree (cartanThreeForm B) X₀ X₁ X₂ X₃ = K.zero) ∧
      (IsAbelian G.L → ∀ X Y Z, cartanThreeForm B X Y Z = K.zero)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hss B
    constructor
    · rintro ⟨d, rfl⟩ h hl
      exact d.integral_on_derived h hl (hss h)
    · intro hint
      exact ⟨⟨B, fun h hl _ => hint h hl⟩, rfl⟩
  · intro hab B
    have hder_zero : ∀ u, InDerived G.L u → u = vecZero K G.L.dim := by
      intro u hu
      induction hu with
      | zero => rfl
      | bracket X Y => exact hab X Y
      | add _ _ ih₁ ih₂ =>
        rw [ih₁, ih₂]; funext i; simp [vecAdd, vecZero, K.zero_add]
      | smul c _ ih =>
        rw [ih]; funext i; simp [vecSmul, vecZero, k_mul_zero]
    refine ⟨⟨⟨⟨B, fun X Y Z => by
      rw [hab X Y, hab X Z, symForm_zero_left, symForm_zero_right, K.zero_add]⟩,
      fun h _ hd => ⟨0, by rw [hder_zero h hd, symForm_zero_left, Int.mul_zero, K.ofInt_zero]⟩⟩, rfl⟩,
      fun d₁ d₂ h₁ h₂ => diffH3_ext K fun X Y => by rw [h₁, h₂]⟩
  · intro B u z hu hz
    induction hu with
    | zero => exact symForm_zero_left K B.toSym z
    | bracket X Y =>
      have h := B.ad_inv X Y z
      rw [hz X, symForm_zero_right, k_add_zero] at h
      exact h
    | add _ _ ih₁ ih₂ =>
      rw [B.toSym.add_left, ih₁, ih₂, K.zero_add]
    | smul c _ ih =>
      rw [B.toSym.smul_left, ih, k_mul_zero]
  · intro B
    refine ⟨?_, ?_, ?_⟩
    · intro X Y
      have h1 : cartanThreeForm B X X Y = K.zero := by
        simp only [cartanThreeForm, G.L.bracket_self, symForm_zero_left]
      have h2 : cartanThreeForm B X Y X = K.zero := by
        have h := B.ad_inv X Y X
        rw [G.L.bracket_self, symForm_zero_right, k_add_zero] at h
        exact h
      have h3 : cartanThreeForm B Y X X = K.zero := by
        simp only [cartanThreeForm] at h2 ⊢
        rw [G.L.bracket_antisymm, symForm_neg_left, h2, k_neg_zero]
      exact ⟨h1, h2, h3⟩
    · intro X₀ X₁ X₂ X₃
      -- Express all 6 terms with X₃ in the right argument of B
      have h_ad : ∀ A C D, B.toSym.eval (G.L.bracket A C) D = K.neg (B.toSym.eval C (G.L.bracket A D)) :=
        fun A C D => k_neg_eq_of_add_eq_zero K (B.ad_inv A C D)
      have h_move : ∀ U V W,
          K.neg (B.toSym.eval (G.L.bracket (G.L.bracket U X₃) V) W) =
            K.neg (B.toSym.eval (G.L.bracket (G.L.bracket V W) U) X₃) := by
        intro U V W
        rw [G.L.bracket_antisymm V (G.L.bracket U X₃), symForm_neg_left, k_neg_neg]
        rw [h_ad V (G.L.bracket U X₃) W, B.toSym.symm (G.L.bracket U X₃)]
        have h1 := h_ad U (G.L.bracket V W) X₃
        rw [G.L.bracket_antisymm (G.L.bracket V W) U, symForm_neg_left] at h1
        have h2 := congrArg K.neg h1
        rw [k_neg_neg, k_neg_neg] at h2
        rw [← h2]
      have ht03 : K.neg (cartanThreeForm B (G.L.bracket X₀ X₃) X₁ X₂) =
          K.neg (cartanThreeForm B (G.L.bracket X₁ X₂) X₀ X₃) := h_move X₀ X₁ X₂
      have ht13 : cartanThreeForm B (G.L.bracket X₁ X₃) X₀ X₂ =
          cartanThreeForm B (G.L.bracket X₀ X₂) X₁ X₃ := by
        have h := congrArg K.neg (h_move X₁ X₀ X₂)
        rw [k_neg_neg, k_neg_neg] at h
        exact h
      have ht23 : K.neg (cartanThreeForm B (G.L.bracket X₂ X₃) X₀ X₁) =
          K.neg (cartanThreeForm B (G.L.bracket X₀ X₁) X₂ X₃) := h_move X₂ X₀ X₁
      have hsum3 : K.add (K.add (K.neg (cartanThreeForm B (G.L.bracket X₀ X₁) X₂ X₃))
            (cartanThreeForm B (G.L.bracket X₀ X₂) X₁ X₃))
          (K.neg (cartanThreeForm B (G.L.bracket X₁ X₂) X₀ X₃)) = K.zero := by
        simp only [cartanThreeForm]
        have h1 : K.neg (B.toSym.eval (G.L.bracket (G.L.bracket X₀ X₁) X₂) X₃) =
            B.toSym.eval (G.L.bracket X₂ (G.L.bracket X₀ X₁)) X₃ := by
          rw [G.L.bracket_antisymm X₂ (G.L.bracket X₀ X₁), symForm_neg_left, k_neg_neg]
        have h2 : B.toSym.eval (G.L.bracket (G.L.bracket X₀ X₂) X₁) X₃ =
            B.toSym.eval (G.L.bracket X₁ (G.L.bracket X₂ X₀)) X₃ := by
          rw [G.L.bracket_antisymm X₂ X₀]
          rw [show G.L.bracket (vecNeg K (G.L.bracket X₂ X₀)) X₁ = vecNeg K (G.L.bracket (G.L.bracket X₂ X₀) X₁) by
            rw [show vecNeg K (G.L.bracket X₂ X₀) = vecSmul K (K.neg K.one) (G.L.bracket X₂ X₀) by
              funext i; simp [vecNeg, vecSmul, k_neg_mul, K.one_mul], G.L.bracket_smul_left]
            funext i; simp [vecNeg, vecSmul, k_neg_mul, K.one_mul]]
          rw [G.L.bracket_antisymm X₁ (G.L.bracket X₂ X₀)]
          have hnn : vecNeg K (vecNeg K (G.L.bracket X₁ (G.L.bracket X₂ X₀))) =
              G.L.bracket X₁ (G.L.bracket X₂ X₀) := by
            funext i; simp [vecNeg, k_neg_neg]
          rw [hnn]
        have h3 : K.neg (B.toSym.eval (G.L.bracket (G.L.bracket X₁ X₂) X₀) X₃) =
            B.toSym.eval (G.L.bracket X₀ (G.L.bracket X₁ X₂)) X₃ := by
          rw [G.L.bracket_antisymm X₀ (G.L.bracket X₁ X₂), symForm_neg_left, k_neg_neg]
        rw [h1, h2, h3, ← B.toSym.add_left, ← B.toSym.add_left]
        have hjac : vecAdd K (vecAdd K (G.L.bracket X₂ (G.L.bracket X₀ X₁)) (G.L.bracket X₁ (G.L.bracket X₂ X₀)))
            (G.L.bracket X₀ (G.L.bracket X₁ X₂)) = vecZero K G.L.dim := by
          have hj := G.L.jacobi X₀ X₁ X₂
          funext i
          have hji := congrFun hj i
          simp only [vecAdd, vecZero] at hji ⊢
          rw [K.add_comm (G.L.bracket X₂ (G.L.bracket X₀ X₁) i),
              K.add_comm _ (G.L.bracket X₀ (G.L.bracket X₁ X₂) i),
              ← K.add_assoc]
          exact hji
        rw [hjac, symForm_zero_left]
      simp only [ceDiffThree]
      rw [ht03, ht13, ht23]
      have hsum3' : K.add (K.add (K.neg (cartanThreeForm B (G.L.bracket X₁ X₂) X₀ X₃))
            (cartanThreeForm B (G.L.bracket X₀ X₂) X₁ X₃))
          (K.neg (cartanThreeForm B (G.L.bracket X₀ X₁) X₂ X₃)) = K.zero := by
        rw [K.add_comm (K.neg (cartanThreeForm B (G.L.bracket X₁ X₂) X₀ X₃)),
            K.add_assoc, K.add_comm (K.neg (cartanThreeForm B (G.L.bracket X₁ X₂) X₀ X₃)),
            ← K.add_assoc, K.add_comm (cartanThreeForm B (G.L.bracket X₀ X₂) X₁ X₃)]
        exact hsum3
      rw [hsum3, hsum3', K.zero_add]
    · intro hab X Y Z
      simp only [cartanThreeForm, hab X Y, symForm_zero_left]

/-! ## Section 5: Concrete Lie Algebras `su(2)`, `t₁`, `u(2)`, `t₂` -/

private theorem su2_add_left (X Y Z : Vec K 3) :
    su2Bracket K (vecAdd K X Y) Z = vecAdd K (su2Bracket K X Z) (su2Bracket K Y Z) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp only [su2Bracket, vecAdd, k_add_mul, k_neg_add]
    rw [K.add_assoc, K.add_assoc]; congr 1
    rw [← K.add_assoc, K.add_comm (K.mul (Y _) _), K.add_assoc]
  | ⟨k + 3, hk⟩ => omega

private theorem su2_smul_left (c : K.carrier) (X Y : Vec K 3) :
    su2Bracket K (vecSmul K c X) Y = vecSmul K c (su2Bracket K X Y) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp only [su2Bracket, vecSmul, K.mul_add, k_mul_neg, K.mul_assoc]
  | ⟨k + 3, hk⟩ => omega

private theorem su2_self (X : Vec K 3) : su2Bracket K X X = vecZero K 3 := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp only [su2Bracket, vecZero]
    rw [K.mul_comm (X _) (X _), k_add_neg_cancel]
  | ⟨k + 3, hk⟩ => omega

private theorem su2_antisymm (X Y : Vec K 3) : su2Bracket K Y X = vecNeg K (su2Bracket K X Y) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp only [su2Bracket, vecNeg, k_neg_add, k_neg_neg]
    rw [K.add_comm, K.mul_comm (Y _) (X _), K.mul_comm (Y _) (X _)]
  | ⟨k + 3, hk⟩ => omega

private theorem su2_jacobi_coord (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : K.carrier) :
    K.add (K.add
      (K.add (K.mul a₂ (K.add (K.mul b₁ c₂) (K.neg (K.mul b₂ c₁))))
             (K.neg (K.mul a₃ (K.add (K.mul b₃ c₁) (K.neg (K.mul b₁ c₃))))))
      (K.add (K.mul b₂ (K.add (K.mul c₁ a₂) (K.neg (K.mul c₂ a₁))))
             (K.neg (K.mul b₃ (K.add (K.mul c₃ a₁) (K.neg (K.mul c₁ a₃)))))))
      (K.add (K.mul c₂ (K.add (K.mul a₁ b₂) (K.neg (K.mul a₂ b₁))))
             (K.neg (K.mul c₃ (K.add (K.mul a₃ b₁) (K.neg (K.mul a₁ b₃)))))) = K.zero := by
  simp only [K.mul_add, k_mul_neg, k_neg_add, k_neg_neg]
  -- Pair up the 6 positive terms with the 6 negative terms:
  -- p1 = a₂*(b₁*c₂), n1 = -(c₂*(a₂*b₁))
  -- p2 = a₃*(b₁*c₃), n2 = -(c₃*(a₃*b₁))
  -- p3 = b₂*(c₁*a₂), n3 = -(a₂*(b₂*c₁))
  -- p4 = b₃*(c₁*a₃), n4 = -(a₃*(b₃*c₁))
  -- p5 = c₂*(a₁*b₂), n5 = -(b₂*(c₂*a₁))
  -- p6 = c₃*(a₁*b₃), n6 = -(b₃*(c₃*a₁))
  have e1 : K.mul c₂ (K.mul a₂ b₁) = K.mul a₂ (K.mul b₁ c₂) := by
    rw [K.mul_comm c₂, K.mul_assoc, K.mul_comm b₁ c₂]
  have e2 : K.mul c₃ (K.mul a₃ b₁) = K.mul a₃ (K.mul b₁ c₃) := by
    rw [K.mul_comm c₃, K.mul_assoc, K.mul_comm b₁ c₃]
  have e3 : K.mul a₂ (K.mul b₂ c₁) = K.mul b₂ (K.mul c₁ a₂) := by
    rw [K.mul_comm a₂, K.mul_assoc, K.mul_comm c₁ a₂]
  have e4 : K.mul a₃ (K.mul b₃ c₁) = K.mul b₃ (K.mul c₁ a₃) := by
    rw [K.mul_comm a₃, K.mul_assoc, K.mul_comm c₁ a₃]
  have e5 : K.mul b₂ (K.mul c₂ a₁) = K.mul c₂ (K.mul a₁ b₂) := by
    rw [K.mul_comm b₂, K.mul_assoc, K.mul_comm a₁ b₂]
  have e6 : K.mul b₃ (K.mul c₃ a₁) = K.mul c₃ (K.mul a₁ b₃) := by
    rw [K.mul_comm b₃, K.mul_assoc, K.mul_comm a₁ b₃]
  rw [e1, e2, e3, e4, e5, e6]
  -- Now we have 6 pairs x + (-x)
  generalize K.mul a₂ (K.mul b₁ c₂) = x1
  generalize K.mul a₃ (K.mul b₁ c₃) = x2
  generalize K.mul b₂ (K.mul c₁ a₂) = x3
  generalize K.mul b₃ (K.mul c₁ a₃) = x4
  generalize K.mul c₂ (K.mul a₁ b₂) = x5
  generalize K.mul c₃ (K.mul a₁ b₃) = x6
  -- Regroup into (A + -B) + (B + -C) + (C + -A) = 0 with A = x1 + x2, B = x3 + x4, C = x5 + x6
  have hreg : ∀ p q r s : K.carrier,
      K.add (K.add p (K.neg r)) (K.add (K.neg s) q) = K.add (K.add p q) (K.neg (K.add r s)) := by
    intro p q r s
    rw [k_neg_add, K.add_assoc, K.add_assoc]; congr 1
    rw [K.add_comm (K.neg s) q, ← K.add_assoc, K.add_comm (K.neg r) q, K.add_assoc]
  rw [hreg x1 x2 x3 x4, hreg x3 x4 x5 x6, hreg x5 x6 x1 x2]
  generalize K.add x1 x2 = A; generalize K.add x3 x4 = B; generalize K.add x5 x6 = C
  have h1 : K.add (K.add A (K.neg B)) (K.add B (K.neg C)) = K.add A (K.neg C) := by
    rw [K.add_assoc, ← K.add_assoc (K.neg B), K.neg_add_cancel, K.zero_add]
  rw [h1, K.add_assoc, ← K.add_assoc (K.neg C), K.neg_add_cancel, K.zero_add, k_add_neg_cancel]

private abbrev su2Lie : LieAlg K where
  dim := 3
  bracket := su2Bracket K
  bracket_add_left := su2_add_left K
  bracket_smul_left := su2_smul_left K
  bracket_self := su2_self K
  bracket_antisymm := su2_antisymm K
  jacobi X Y Z := by
    funext i
    match i with
    | ⟨0, _⟩ =>
      exact su2_jacobi_coord K (X ⟨0, by decide⟩) (X ⟨1, by decide⟩) (X ⟨2, by decide⟩)
        (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩)
        (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩)
    | ⟨1, _⟩ =>
      exact su2_jacobi_coord K (X ⟨1, by decide⟩) (X ⟨2, by decide⟩) (X ⟨0, by decide⟩)
        (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩)
        (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩)
    | ⟨2, _⟩ =>
      exact su2_jacobi_coord K (X ⟨2, by decide⟩) (X ⟨0, by decide⟩) (X ⟨1, by decide⟩)
        (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩)
        (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩)
    | ⟨k + 3, hk⟩ => omega

private abbrev u2Lie : LieAlg K where
  dim := 4
  bracket := u2Bracket K
  bracket_add_left X Y Z := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp only [u2Bracket, vecAdd, k_add_mul, k_neg_add]
      rw [K.add_assoc, K.add_assoc]; congr 1
      rw [← K.add_assoc, K.add_comm (K.mul (Y _) _), K.add_assoc]
    | ⟨3, _⟩ => simp [u2Bracket, vecAdd, K.zero_add]
    | ⟨k + 4, hk⟩ => omega
  bracket_smul_left c X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp only [u2Bracket, vecSmul, K.mul_add, k_mul_neg, K.mul_assoc]
    | ⟨3, _⟩ => simp [u2Bracket, vecSmul, k_mul_zero]
    | ⟨k + 4, hk⟩ => omega
  bracket_self X := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp only [u2Bracket, vecZero]
      rw [K.mul_comm (X _) (X _), k_add_neg_cancel]
    | ⟨3, _⟩ => rfl
    | ⟨k + 4, hk⟩ => omega
  bracket_antisymm X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp only [u2Bracket, vecNeg, k_neg_add, k_neg_neg]
      rw [K.add_comm, K.mul_comm (Y _) (X _), K.mul_comm (Y _) (X _)]
    | ⟨3, _⟩ => simp [u2Bracket, vecNeg, k_neg_zero]
    | ⟨k + 4, hk⟩ => omega
  jacobi X Y Z := by
    funext i
    match i with
    | ⟨0, _⟩ =>
      exact su2_jacobi_coord K (X ⟨0, by decide⟩) (X ⟨1, by decide⟩) (X ⟨2, by decide⟩)
        (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩)
        (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩)
    | ⟨1, _⟩ =>
      exact su2_jacobi_coord K (X ⟨1, by decide⟩) (X ⟨2, by decide⟩) (X ⟨0, by decide⟩)
        (Y ⟨1, by decide⟩) (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩)
        (Z ⟨1, by decide⟩) (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩)
    | ⟨2, _⟩ =>
      exact su2_jacobi_coord K (X ⟨2, by decide⟩) (X ⟨0, by decide⟩) (X ⟨1, by decide⟩)
        (Y ⟨2, by decide⟩) (Y ⟨0, by decide⟩) (Y ⟨1, by decide⟩)
        (Z ⟨2, by decide⟩) (Z ⟨0, by decide⟩) (Z ⟨1, by decide⟩)
    | ⟨3, _⟩ => simp [u2Bracket, vecAdd, vecZero, K.zero_add]
    | ⟨k + 4, hk⟩ => omega

private abbrev abelLie (n : Nat) : LieAlg K where
  dim := n
  bracket := fun _ _ => vecZero K n
  bracket_add_left _ _ _ := by funext i; simp [vecAdd, vecZero, K.zero_add]
  bracket_smul_left c _ _ := by funext i; simp [vecSmul, vecZero, k_mul_zero]
  bracket_self _ := rfl
  bracket_antisymm _ _ := by funext i; simp [vecNeg, vecZero, k_neg_zero]
  jacobi _ _ _ := by funext i; simp [vecAdd, vecZero, K.zero_add]

private def f0_1 : Fin 1 := ⟨0, by decide⟩
private def f0_2 : Fin 2 := ⟨0, by decide⟩
private def f1_2 : Fin 2 := ⟨1, by decide⟩
private def f0_3 : Fin 3 := ⟨0, by decide⟩
private def f1_3 : Fin 3 := ⟨1, by decide⟩
private def f2_3 : Fin 3 := ⟨2, by decide⟩
private def f0_4 : Fin 4 := ⟨0, by decide⟩
private def f1_4 : Fin 4 := ⟨1, by decide⟩
private def f2_4 : Fin 4 := ⟨2, by decide⟩
private def f3_4 : Fin 4 := ⟨3, by decide⟩

private abbrev Gsu2 : CompactLieData K where
  L := su2Lie K
  inLattice v := ∃ n : Int, v = vecSmul K (K.ofInt n) (stdBasis K f2_3)
  lattice_zero := ⟨0, by funext i; simp [vecZero, vecSmul, K.ofInt_zero, k_zero_mul]⟩
  lattice_add := by
    rintro u v ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    funext i; simp [vecAdd, vecSmul, K.ofInt_add, k_add_mul]
  lattice_neg := by
    rintro u ⟨m, rfl⟩
    refine ⟨-m, ?_⟩
    funext i; simp [vecNeg, vecSmul, k_ofInt_neg, k_neg_mul]

private abbrev Gt1 : CompactLieData K where
  L := abelLie K 1
  inLattice v := ∃ n : Int, v f0_1 = K.ofInt n
  lattice_zero := ⟨0, K.ofInt_zero.symm⟩
  lattice_add := by rintro u v ⟨m, hm⟩ ⟨n, hn⟩; exact ⟨m + n, by change K.add (u f0_1) (v f0_1) = _; rw [hm, hn, K.ofInt_add]⟩
  lattice_neg := by rintro u ⟨m, hm⟩; exact ⟨-m, by change K.neg (u f0_1) = _; rw [hm, k_ofInt_neg]⟩

private abbrev Gu2 : CompactLieData K where
  L := u2Lie K
  inLattice v := ∃ m n : Int,
    v = vecAdd K (vecSmul K (K.ofInt m) (stdBasis K f2_4))
                 (vecSmul K (K.ofInt n) (stdBasis K f3_4))
  lattice_zero := ⟨0, 0, by funext i; simp [vecZero, vecAdd, vecSmul, K.ofInt_zero, k_zero_mul, K.zero_add]⟩
  lattice_add := by
    rintro u v ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
    funext i
    simp only [vecAdd, vecSmul, K.ofInt_add, k_add_mul]
    rw [K.add_assoc, K.add_assoc]; congr 1
    rw [← K.add_assoc, K.add_comm (K.mul (K.ofInt n₁) _), K.add_assoc]
  lattice_neg := by
    rintro u ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    funext i
    simp only [vecNeg, vecAdd, vecSmul, k_ofInt_neg, k_neg_mul, k_neg_add]

private abbrev Gt2 : CompactLieData K where
  L := abelLie K 2
  inLattice v := (∃ m : Int, v f0_2 = K.ofInt m) ∧ (∃ n : Int, v f1_2 = K.ofInt n)
  lattice_zero := ⟨⟨0, K.ofInt_zero.symm⟩, ⟨0, K.ofInt_zero.symm⟩⟩
  lattice_add := by
    rintro u v ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩
    exact ⟨⟨m₁ + m₂, by change K.add (u f0_2) (v f0_2) = _; rw [hm₁, hm₂, K.ofInt_add]⟩,
           ⟨n₁ + n₂, by change K.add (u f1_2) (v f1_2) = _; rw [hn₁, hn₂, K.ofInt_add]⟩⟩
  lattice_neg := by
    rintro u ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨⟨-m, by change K.neg (u f0_2) = _; rw [hm, k_ofInt_neg]⟩,
           ⟨-n, by change K.neg (u f1_2) = _; rw [hn, k_ofInt_neg]⟩⟩

private def proj3 (X : Vec K 4) : Vec K 3 := fun i => X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private def iT1Su2 : CompactLieHom (Gt1 K) (Gsu2 K) where
  toFun v := vecSmul K (v f0_1) (stdBasis K f2_3)
  map_add X Y := by funext i; simp [vecAdd, vecSmul, k_add_mul]
  map_smul c X := by funext i; simp [vecSmul, K.mul_assoc]
  map_bracket X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp [abelLie, Gsu2, su2Lie, su2Bracket, vecZero, vecSmul, stdBasis, f2_3, k_zero_mul, k_mul_zero, k_neg_zero, K.zero_add]
    | ⟨k + 3, hk⟩ => exact absurd hk (by simp)
  map_lattice h hh := by obtain ⟨n, hn⟩ := hh; exact ⟨n, by rw [show h f0_1 = K.ofInt n from hn]⟩

private def iSu2U2 : CompactLieHom (Gsu2 K) (Gu2 K) where
  toFun v i :=
    match i.val with
    | 0 => v f0_3
    | 1 => v f1_3
    | 2 => v f2_3
    | _ => K.zero
  map_add X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => simp [vecAdd, K.zero_add]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  map_smul c X := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => simp [vecSmul, k_mul_zero]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  map_bracket X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  map_lattice h hh := by
    obtain ⟨m, rfl⟩ := hh
    refine ⟨m, 0, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [vecAdd, vecSmul, stdBasis, f0_3, f1_3, f2_3, f2_4, f3_4, K.ofInt_zero, k_zero_mul, k_mul_zero, K.zero_add, k_add_zero]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)

private def iT2U2 : CompactLieHom (Gt2 K) (Gu2 K) where
  toFun v i :=
    match i.val with
    | 0 => K.zero
    | 1 => K.zero
    | 2 => v f0_2
    | _ => v f1_2
  map_add X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [vecAdd, K.zero_add]
    | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  map_smul c X := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [vecSmul, k_mul_zero]
    | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  map_bracket X Y := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [Gt2, abelLie, u2Bracket, vecZero, k_zero_mul, k_mul_zero, k_neg_zero, K.zero_add]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  map_lattice h hh := by
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hh
    refine ⟨m, n, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => simp [vecAdd, vecSmul, stdBasis, f2_4, f3_4, k_mul_zero, K.zero_add]
    | ⟨2, _⟩ => simp [vecAdd, vecSmul, stdBasis, f2_4, f3_4, k_mul_zero, k_mul_one, k_add_zero]; exact hm
    | ⟨3, _⟩ => simp [vecAdd, vecSmul, stdBasis, f2_4, f3_4, k_mul_zero, k_mul_one, K.zero_add]; exact hn
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)

/-! ## Section 6: Explicit `DiffH3` Isomorphisms `eSu2`, `eT1`, `eU2` -/

private def dot3 (X Y : Vec K 3) : K.carrier :=
  K.add (K.add (K.mul (X ⟨0, by decide⟩) (Y ⟨0, by decide⟩))
               (K.mul (X ⟨1, by decide⟩) (Y ⟨1, by decide⟩)))
        (K.mul (X ⟨2, by decide⟩) (Y ⟨2, by decide⟩))

private theorem dot3_ad_inv (X Y Z : Vec K 3) :
    K.add (dot3 K (su2Bracket K X Y) Z) (dot3 K Y (su2Bracket K X Z)) = K.zero := by
  simp only [dot3, su2Bracket, k_add_mul, K.mul_add, k_mul_neg, k_neg_mul]
  have e1 : K.mul (Y ⟨2, by decide⟩) (K.mul (X ⟨1, by decide⟩) (Z ⟨0, by decide⟩)) =
      K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨0, by decide⟩) := by
    rw [← K.mul_assoc, K.mul_comm (Y ⟨2, by decide⟩)]
  have e2 : K.mul (Y ⟨0, by decide⟩) (K.mul (X ⟨2, by decide⟩) (Z ⟨1, by decide⟩)) =
      K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨1, by decide⟩) := by
    rw [← K.mul_assoc, K.mul_comm (Y ⟨0, by decide⟩)]
  have e3 : K.mul (Y ⟨1, by decide⟩) (K.mul (X ⟨0, by decide⟩) (Z ⟨2, by decide⟩)) =
      K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨2, by decide⟩) := by
    rw [← K.mul_assoc, K.mul_comm (Y ⟨1, by decide⟩)]
  have e4 : K.mul (Y ⟨1, by decide⟩) (K.mul (X ⟨2, by decide⟩) (Z ⟨0, by decide⟩)) =
      K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨0, by decide⟩) := by
    rw [← K.mul_assoc, K.mul_comm (Y ⟨1, by decide⟩)]
  have e5 : K.mul (Y ⟨2, by decide⟩) (K.mul (X ⟨0, by decide⟩) (Z ⟨1, by decide⟩)) =
      K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨1, by decide⟩) := by
    rw [← K.mul_assoc, K.mul_comm (Y ⟨2, by decide⟩)]
  have e6 : K.mul (Y ⟨0, by decide⟩) (K.mul (X ⟨1, by decide⟩) (Z ⟨2, by decide⟩)) =
      K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨2, by decide⟩) := by
    rw [← K.mul_assoc, K.mul_comm (Y ⟨0, by decide⟩)]
  rw [e1, e2, e3, e4, e5, e6]
  have hsep : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : K.carrier,
      K.add (K.add (K.add a₁ (K.neg b₁)) (K.add a₂ (K.neg b₂))) (K.add a₃ (K.neg b₃)) =
        K.add (K.add (K.add a₁ a₂) a₃) (K.neg (K.add (K.add b₁ b₂) b₃)) := by
    intro a₁ a₂ a₃ b₁ b₂ b₃
    rw [k_neg_add, k_neg_add]
    have h2 : ∀ p q r s : K.carrier,
        K.add (K.add p r) (K.add q s) = K.add (K.add p q) (K.add r s) := by
      intro p q r s
      rw [K.add_assoc, K.add_assoc]; congr 1
      rw [← K.add_assoc, K.add_comm r q, K.add_assoc]
    rw [h2 a₁ a₂ (K.neg b₁) (K.neg b₂), h2 (K.add a₁ a₂) a₃ (K.add (K.neg b₁) (K.neg b₂)) (K.neg b₃)]
  rw [hsep, hsep]
  have hcyc : ∀ p q r : K.carrier, K.add (K.add r p) q = K.add (K.add p q) r := by
    intro p q r; rw [K.add_comm (K.add p q) r, ← K.add_assoc]
  have hcyc2 : ∀ p q r : K.carrier, K.add (K.add q r) p = K.add (K.add p q) r := by
    intro p q r; rw [K.add_comm (K.add q r) p, K.add_assoc]
  have hB : K.add (K.add (K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨2, by decide⟩))
      (K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨0, by decide⟩)))
      (K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨1, by decide⟩)) =
    K.add (K.add (K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨0, by decide⟩))
      (K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨1, by decide⟩)))
      (K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨2, by decide⟩)) := hcyc _ _ _
  have hA : K.add (K.add (K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨1, by decide⟩))
      (K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨2, by decide⟩)))
      (K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨0, by decide⟩)) =
    K.add (K.add (K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨0, by decide⟩))
      (K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨1, by decide⟩)))
      (K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨2, by decide⟩)) := hcyc2 _ _ _
  rw [hB, hA]
  generalize K.add (K.add (K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨0, by decide⟩))
    (K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨1, by decide⟩)))
    (K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨2, by decide⟩)) = A
  generalize K.add (K.add (K.mul (K.mul (X ⟨2, by decide⟩) (Y ⟨1, by decide⟩)) (Z ⟨0, by decide⟩))
    (K.mul (K.mul (X ⟨0, by decide⟩) (Y ⟨2, by decide⟩)) (Z ⟨1, by decide⟩)))
    (K.mul (K.mul (X ⟨1, by decide⟩) (Y ⟨0, by decide⟩)) (Z ⟨2, by decide⟩)) = B
  rw [K.add_assoc, ← K.add_assoc (K.neg B), K.neg_add_cancel, K.zero_add, k_add_neg_cancel]

private theorem dot3_add_left (X Y Z : Vec K 3) :
    dot3 K (vecAdd K X Y) Z = K.add (dot3 K X Z) (dot3 K Y Z) := by
  simp only [dot3, vecAdd, k_add_mul]
  have h2 : ∀ p q r s : K.carrier, K.add (K.add p r) (K.add q s) = K.add (K.add p q) (K.add r s) := by
    intro p q r s; rw [K.add_assoc, K.add_assoc]; congr 1; rw [← K.add_assoc, K.add_comm r q, K.add_assoc]
  rw [h2 (K.mul (X ⟨0, by decide⟩) (Z ⟨0, by decide⟩)), h2]

private theorem dot3_symm (X Y : Vec K 3) : dot3 K X Y = dot3 K Y X := by
  simp only [dot3]
  rw [K.mul_comm (X ⟨0, by decide⟩), K.mul_comm (X ⟨1, by decide⟩), K.mul_comm (X ⟨2, by decide⟩)]

private def eSu2 (k : Int) : DiffH3 (Gsu2 K) where
  toInv :=
    { toSym :=
        { eval := fun X Y => K.mul (K.ofInt (2 * k)) (dot3 K X Y)
          add_left := fun X Y Z => by rw [dot3_add_left, K.mul_add]
          smul_left := fun c X Y => by
            simp only [dot3, vecSmul, K.mul_add, ← K.mul_assoc]
            rw [K.mul_comm (K.ofInt (2 * k)) c]
          symm := fun X Y => by rw [dot3_symm] }
      ad_inv := fun X Y Z => by
        rw [← K.mul_add, dot3_ad_inv K X Y Z, k_mul_zero] }
  integral_on_derived := fun h hl _ => by
    obtain ⟨n, rfl⟩ := hl
    refine ⟨k * (n * n), ?_⟩
    simp [dot3, vecSmul, stdBasis, f2_3, k_mul_zero, k_mul_one, K.zero_add]
    rw [← K.ofInt_mul, ← K.ofInt_mul, Int.mul_assoc]

private def eT1 (a : K.carrier) : DiffH3 (Gt1 K) where
  toInv :=
    { toSym :=
        { eval := fun X Y => K.mul a (K.mul (X f0_1) (Y f0_1))
          add_left := fun X Y Z => by simp only [vecAdd, k_add_mul, K.mul_add]
          smul_left := fun c X Y => by
            simp only [vecSmul]
            rw [← K.mul_assoc, ← K.mul_assoc, K.mul_comm a c, K.mul_assoc, K.mul_assoc]
          symm := fun X Y => by rw [K.mul_comm (X f0_1) (Y f0_1)] }
      ad_inv := fun _ _ _ => by simp [Gt1, abelLie, vecZero, k_zero_mul, k_mul_zero, K.zero_add] }
  integral_on_derived := fun h _ hd => by
    have hz : ∀ u, InDerived (Gt1 K).L u → u = vecZero K 1 := by
      intro u hu
      induction hu with
      | zero => rfl
      | bracket _ _ => rfl
      | add _ _ ih₁ ih₂ => rw [ih₁, ih₂]; funext i; simp [vecAdd, vecZero, K.zero_add]
      | smul c _ ih => rw [ih]; funext i; simp [vecSmul, vecZero, k_mul_zero]
    refine ⟨0, ?_⟩
    rw [hz h hd]; simp [vecZero, k_mul_zero, K.ofInt_zero]

private def eU2 (p : Int × K.carrier) : DiffH3 (Gu2 K) where
  toInv :=
    { toSym :=
        { eval := fun X Y =>
            K.add (K.mul (K.ofInt (2 * p.1)) (dot3 K (proj3 K X) (proj3 K Y)))
                  (K.mul p.2 (K.mul (X f3_4) (Y f3_4)))
          add_left := fun X Y Z => by
            have h3 := (eSu2 K p.1).toInv.toSym.add_left (proj3 K X) (proj3 K Y) (proj3 K Z)
            dsimp only [eSu2] at h3
            have hadd : proj3 K (vecAdd K X Y) = vecAdd K (proj3 K X) (proj3 K Y) := rfl
            rw [hadd, h3]
            simp only [vecAdd, k_add_mul, K.mul_add]
            rw [K.add_assoc, K.add_assoc]; congr 1
            rw [← K.add_assoc, K.add_comm (K.mul (K.ofInt (2 * p.1)) _), K.add_assoc]
          smul_left := fun c X Y => by
            have h3 := (eSu2 K p.1).toInv.toSym.smul_left c (proj3 K X) (proj3 K Y)
            dsimp only [eSu2] at h3
            have hsmul : proj3 K (vecSmul K c X) = vecSmul K c (proj3 K X) := rfl
            rw [hsmul, h3]
            simp only [vecSmul]
            rw [K.mul_add]
            congr 1
            rw [← K.mul_assoc, ← K.mul_assoc, K.mul_comm p.2 c, K.mul_assoc, K.mul_assoc]
          symm := fun X Y => by
            have h3 := (eSu2 K p.1).toInv.toSym.symm (proj3 K X) (proj3 K Y)
            dsimp only [eSu2] at h3
            rw [h3, K.mul_comm (X f3_4)] }
      ad_inv := fun X Y Z => by
        have hproj : ∀ A B : Vec K 4, proj3 K (u2Bracket K A B) = su2Bracket K (proj3 K A) (proj3 K B) := by
          intro A B; funext i
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
          | ⟨k + 3, hk⟩ => omega
        have h3 := (eSu2 K p.1).toInv.ad_inv (proj3 K X) (proj3 K Y) (proj3 K Z)
        dsimp only [eSu2, Gsu2, su2Lie] at h3
        dsimp only [Gu2, u2Lie]
        rw [hproj X Y, hproj X Z]
        change K.add (K.add (K.mul (K.ofInt (2 * p.1)) (dot3 K (su2Bracket K (proj3 K X) (proj3 K Y)) (proj3 K Z)))
                            (K.mul p.2 (K.mul K.zero (Z f3_4))))
                     (K.add (K.mul (K.ofInt (2 * p.1)) (dot3 K (proj3 K Y) (su2Bracket K (proj3 K X) (proj3 K Z))))
                            (K.mul p.2 (K.mul (Y f3_4) K.zero))) = K.zero
        simp only [k_zero_mul, k_mul_zero, k_add_zero]
        exact h3 }
  integral_on_derived := fun h hl hd => by
    have h3zero : ∀ u, InDerived (Gu2 K).L u → u f3_4 = K.zero := by
      intro u hu
      induction hu with
      | zero => rfl
      | bracket _ _ => rfl
      | @add u₁ u₂ _ _ ih₁ ih₂ =>
        change K.add (u₁ f3_4) (u₂ f3_4) = K.zero
        rw [ih₁, ih₂, K.zero_add]
      | @smul c u₁ _ ih =>
        change K.mul c (u₁ f3_4) = K.zero
        rw [ih, k_mul_zero]
    have h3h := h3zero h hd
    obtain ⟨m, n, rfl⟩ := hl
    refine ⟨p.1 * (m * m), ?_⟩
    dsimp only
    rw [h3h, k_zero_mul, k_mul_zero, k_add_zero]
    simp [dot3, proj3, vecAdd, vecSmul, stdBasis, f2_4, f3_4, k_mul_zero, k_mul_one, K.zero_add, k_add_zero]
    rw [← K.ofInt_mul, ← K.ofInt_mul, Int.mul_assoc]

private theorem vec3_decomp (X : Vec K 3) :
    X = vecAdd K (vecAdd K (vecSmul K (X ⟨0, by decide⟩) (stdBasis K ⟨0, by decide⟩))
                           (vecSmul K (X ⟨1, by decide⟩) (stdBasis K ⟨1, by decide⟩)))
                 (vecSmul K (X ⟨2, by decide⟩) (stdBasis K ⟨2, by decide⟩)) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp [vecAdd, vecSmul, stdBasis, k_mul_one, k_mul_zero, K.zero_add, k_add_zero]
  | ⟨k + 3, hk⟩ => omega

private theorem vec4_decomp (X : Vec K 4) :
    X = vecAdd K
      (vecAdd K (vecAdd K (vecSmul K (X ⟨0, by decide⟩) (stdBasis K ⟨0, by decide⟩))
                          (vecSmul K (X ⟨1, by decide⟩) (stdBasis K ⟨1, by decide⟩)))
                (vecSmul K (X ⟨2, by decide⟩) (stdBasis K ⟨2, by decide⟩)))
      (vecSmul K (X ⟨3, by decide⟩) (stdBasis K ⟨3, by decide⟩)) := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [vecAdd, vecSmul, stdBasis, k_mul_one, k_mul_zero, K.zero_add, k_add_zero]
  | ⟨k + 4, hk⟩ => omega

private theorem su2_basis_brackets :
    su2Bracket K (stdBasis K ⟨0, by decide⟩) (stdBasis K ⟨1, by decide⟩) = stdBasis K ⟨2, by decide⟩ ∧
    su2Bracket K (stdBasis K ⟨1, by decide⟩) (stdBasis K ⟨2, by decide⟩) = stdBasis K ⟨0, by decide⟩ ∧
    su2Bracket K (stdBasis K ⟨2, by decide⟩) (stdBasis K ⟨0, by decide⟩) = stdBasis K ⟨1, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp [su2Bracket, stdBasis, k_mul_one, k_mul_zero, k_zero_mul, k_neg_zero, K.zero_add, k_add_zero]
    | ⟨k + 3, hk⟩ => omega

private theorem su2_isSemisimple : IsSemisimple (Gsu2 K).L := by
  intro X
  have ⟨h01, h12, h20⟩ := su2_basis_brackets K
  have he0 : InDerived (Gsu2 K).L (stdBasis K f0_3) := h12 ▸ InDerived.bracket (L := (Gsu2 K).L) (stdBasis K f1_3) (stdBasis K f2_3)
  have he1 : InDerived (Gsu2 K).L (stdBasis K f1_3) := h20 ▸ InDerived.bracket (L := (Gsu2 K).L) (stdBasis K f2_3) (stdBasis K f0_3)
  have he2 : InDerived (Gsu2 K).L (stdBasis K f2_3) := h01 ▸ InDerived.bracket (L := (Gsu2 K).L) (stdBasis K f0_3) (stdBasis K f1_3)
  rw [vec3_decomp K X]
  exact InDerived.add (InDerived.add (InDerived.smul _ he0) (InDerived.smul _ he1)) (InDerived.smul _ he2)

private theorem u2_not_semisimple : ¬ IsSemisimple (Gu2 K).L := by
  intro hss
  have h3 := hss (stdBasis K f3_4)
  have hz : ∀ u, InDerived (Gu2 K).L u → u f3_4 = K.zero := by
    intro u hu
    induction hu with
    | zero => rfl
    | bracket _ _ => rfl
    | @add u₁ u₂ _ _ ih₁ ih₂ => change K.add (u₁ f3_4) (u₂ f3_4) = K.zero; rw [ih₁, ih₂, K.zero_add]
    | @smul c u₁ _ ih => change K.mul c (u₁ f3_4) = K.zero; rw [ih, k_mul_zero]
  have h10 : K.one = K.zero := hz _ h3
  rw [← K.ofInt_one, ← K.ofInt_zero] at h10
  have := K.ofInt_inj 1 0 h10
  omega

private theorem u2_not_abelian : ¬ IsAbelian (Gu2 K).L := by
  intro hab
  have h := congrFun (hab (stdBasis K f0_4) (stdBasis K f1_4)) f2_4
  simp [Gu2, u2Lie, u2Bracket, stdBasis, vecZero, f0_4, f1_4, f2_4, k_mul_one, k_zero_mul, k_neg_zero, k_add_zero] at h
  rw [← K.ofInt_one, ← K.ofInt_zero] at h
  have := K.ofInt_inj 1 0 h
  omega

private theorem su2_invSym_diag (B : InvSymForm (Gsu2 K).L) :
    let e0 := stdBasis K f0_3
    let e1 := stdBasis K f1_3
    let e2 := stdBasis K f2_3
    B.toSym.eval e0 e0 = B.toSym.eval e2 e2 ∧
    B.toSym.eval e1 e1 = B.toSym.eval e2 e2 ∧
    B.toSym.eval e0 e1 = K.zero ∧
    B.toSym.eval e0 e2 = K.zero ∧
    B.toSym.eval e1 e2 = K.zero := by
  intro e0 e1 e2
  have ⟨h01, h12, h20⟩ := su2_basis_brackets K
  have h10 : (Gsu2 K).L.bracket e1 e0 = vecNeg K e2 := by
    rw [(Gsu2 K).L.bracket_antisymm, show (Gsu2 K).L.bracket e0 e1 = e2 from h01]
  have h21 : (Gsu2 K).L.bracket e2 e1 = vecNeg K e0 := by
    rw [(Gsu2 K).L.bracket_antisymm, show (Gsu2 K).L.bracket e1 e2 = e0 from h12]
  have h02 : (Gsu2 K).L.bracket e0 e2 = vecNeg K e1 := by
    rw [(Gsu2 K).L.bracket_antisymm, show (Gsu2 K).L.bracket e2 e0 = e1 from h20]
  have h00_22 : B.toSym.eval e0 e0 = B.toSym.eval e2 e2 := by
    have h := B.ad_inv e1 e2 e0
    rw [show (Gsu2 K).L.bracket e1 e2 = e0 from h12, h10, symForm_neg_right, B.toSym.symm e2 e2] at h
    have h' := k_neg_eq_of_add_eq_zero K h
    rwa [k_neg_neg] at h'
  have h11_22 : B.toSym.eval e1 e1 = B.toSym.eval e2 e2 := by
    have h := B.ad_inv e0 e1 e2
    rw [show (Gsu2 K).L.bracket e0 e1 = e2 from h01, h02, symForm_neg_right] at h
    have h' := k_neg_eq_of_add_eq_zero K h
    rw [k_neg_neg] at h'
    exact h'.symm
  have h01_0 : B.toSym.eval e0 e1 = K.zero := by
    have h := B.ad_inv e2 e0 e0
    rw [show (Gsu2 K).L.bracket e2 e0 = e1 from h20, B.toSym.symm e1 e0] at h
    exact k_eq_zero_of_add_self K h
  have h02_0 : B.toSym.eval e0 e2 = K.zero := by
    have h := B.ad_inv e1 e2 e2
    rw [show (Gsu2 K).L.bracket e1 e2 = e0 from h12, B.toSym.symm e2 e0] at h
    exact k_eq_zero_of_add_self K h
  have h12_0 : B.toSym.eval e1 e2 = K.zero := by
    have h := B.ad_inv e0 e1 e1
    rw [show (Gsu2 K).L.bracket e0 e1 = e2 from h01, B.toSym.symm e2 e1] at h
    exact k_eq_zero_of_add_self K h
  exact ⟨h00_22, h11_22, h01_0, h02_0, h12_0⟩

private theorem su2_eval_eq (B : InvSymForm (Gsu2 K).L) (X Y : Vec K 3) :
    B.toSym.eval X Y = K.mul (B.toSym.eval (stdBasis K f2_3) (stdBasis K f2_3)) (dot3 K X Y) := by
  have ⟨h00, h11, h01, h02, h12⟩ := su2_invSym_diag K B
  have h10 : B.toSym.eval (stdBasis K f1_3) (stdBasis K f0_3) = K.zero := by
    rw [B.toSym.symm]; exact h01
  have h20 : B.toSym.eval (stdBasis K f2_3) (stdBasis K f0_3) = K.zero := by
    rw [B.toSym.symm]; exact h02
  have h21 : B.toSym.eval (stdBasis K f2_3) (stdBasis K f1_3) = K.zero := by
    rw [B.toSym.symm]; exact h12
  have hXY : B.toSym.eval X Y =
      B.toSym.eval
        (vecAdd K (vecAdd K (vecSmul K (X f0_3) (stdBasis K f0_3))
                            (vecSmul K (X f1_3) (stdBasis K f1_3)))
                  (vecSmul K (X f2_3) (stdBasis K f2_3)))
        (vecAdd K (vecAdd K (vecSmul K (Y f0_3) (stdBasis K f0_3))
                            (vecSmul K (Y f1_3) (stdBasis K f1_3)))
                  (vecSmul K (Y f2_3) (stdBasis K f2_3))) := by
    congr 1
    · exact vec3_decomp K X
    · exact vec3_decomp K Y
  rw [hXY]
  simp only [B.toSym.add_left, symForm_add_right, B.toSym.smul_left, symForm_smul_right,
    h00, h11, h01, h02, h12, h10, h20, h21, k_mul_zero, K.zero_add, k_add_zero]
  simp only [dot3, K.mul_add]
  have hre : ∀ a b c : K.carrier, K.mul a (K.mul b c) = K.mul c (K.mul a b) := fun a b c => by
    rw [K.mul_comm c, K.mul_assoc]
  rw [hre (X f0_3), hre (X f1_3), hre (X f2_3)]
  rfl

private theorem eSu2_surj (d : DiffH3 (Gsu2 K)) : ∃ m : Int, eSu2 K m = d := by
  have he2_lat : (Gsu2 K).inLattice (stdBasis K f2_3) :=
    ⟨1, by funext i; simp [vecSmul, K.ofInt_one, K.one_mul]⟩
  obtain ⟨m, hm⟩ := d.integral_on_derived (stdBasis K f2_3) he2_lat (su2_isSemisimple K _)
  refine ⟨m, diffH3_ext K fun X Y => ?_⟩
  dsimp only [eSu2]
  rw [su2_eval_eq K d.toInv X Y, hm]

private theorem eT1_surj (d : DiffH3 (Gt1 K)) : ∃ a : K.carrier, eT1 K a = d := by
  refine ⟨d.toInv.toSym.eval (stdBasis K f0_1) (stdBasis K f0_1),
    diffH3_ext K fun X Y => ?_⟩
  have hX : X = vecSmul K (X f0_1) (stdBasis K f0_1) := by
    funext i; match i with | ⟨0, _⟩ => simp [vecSmul, stdBasis, f0_1, k_mul_one] | ⟨k + 1, hk⟩ => exact absurd hk (by simp)
  have hY : Y = vecSmul K (Y f0_1) (stdBasis K f0_1) := by
    funext i; match i with | ⟨0, _⟩ => simp [vecSmul, stdBasis, f0_1, k_mul_one] | ⟨k + 1, hk⟩ => exact absurd hk (by simp)
  dsimp only [eT1]
  have hXY : d.toInv.toSym.eval X Y =
      d.toInv.toSym.eval (vecSmul K (X f0_1) (stdBasis K f0_1))
        (vecSmul K (Y f0_1) (stdBasis K f0_1)) := by
    rw [← hX, ← hY]
  rw [hXY, d.toInv.toSym.smul_left, symForm_smul_right, K.mul_comm (d.toInv.toSym.eval _ _), K.mul_assoc]

private theorem eU2_surj (d : DiffH3 (Gu2 K)) : ∃ p : Int × K.carrier, eU2 K p = d := by
  let dSu2 := fMap K (iSu2U2 K) d
  obtain ⟨m, hm⟩ := eSu2_surj K dSu2
  let c := d.toInv.toSym.eval (stdBasis K f3_4) (stdBasis K f3_4)
  have hcenter : InCenter (Gu2 K).L (stdBasis K f3_4) := by
    intro X; funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [Gu2, u2Lie, u2Bracket, stdBasis, f3_4, vecZero, k_mul_zero, k_neg_zero, K.zero_add]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  refine ⟨(m, c), diffH3_ext K fun X Y => ?_⟩
  let X3 : Vec K 3 := proj3 K X
  let Y3 : Vec K 3 := proj3 K Y
  have hXd : X = vecAdd K ((iSu2U2 K).toFun X3) (vecSmul K (X f3_4) (stdBasis K f3_4)) := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [vecAdd, vecSmul, stdBasis, iSu2U2, X3, proj3, f0_3, f1_3, f2_3, f3_4, k_mul_zero, k_mul_one, K.zero_add, k_add_zero]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  have hYd : Y = vecAdd K ((iSu2U2 K).toFun Y3) (vecSmul K (Y f3_4) (stdBasis K f3_4)) := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [vecAdd, vecSmul, stdBasis, iSu2U2, Y3, proj3, f0_3, f1_3, f2_3, f3_4, k_mul_zero, k_mul_one, K.zero_add, k_add_zero]
    | ⟨k + 4, hk⟩ => exact absurd hk (by simp)
  have h3_orth : ∀ v : Vec K 3,
      d.toInv.toSym.eval ((iSu2U2 K).toFun v) (stdBasis K f3_4) = K.zero :=
    fun v => (pillar2 K (Gu2 K)).2.2.1 d.toInv _ _ (inDerived_map K (iSu2U2 K) (su2_isSemisimple K v)) hcenter
  have hsu2_eval : d.toInv.toSym.eval ((iSu2U2 K).toFun X3) ((iSu2U2 K).toFun Y3) =
      K.mul (K.ofInt (2 * m)) (dot3 K X3 Y3) := by
    have h := congrArg (fun z : DiffH3 (Gsu2 K) => z.toInv.toSym.eval X3 Y3) hm
    exact h.symm
  dsimp only [eU2]
  have hXY : d.toInv.toSym.eval X Y =
      d.toInv.toSym.eval
        (vecAdd K ((iSu2U2 K).toFun X3) (vecSmul K (X f3_4) (stdBasis K f3_4)))
        (vecAdd K ((iSu2U2 K).toFun Y3) (vecSmul K (Y f3_4) (stdBasis K f3_4))) := by
    rw [← hXd, ← hYd]
  rw [hXY, d.toInv.toSym.add_left, symForm_add_right, symForm_add_right,
      d.toInv.toSym.smul_left, symForm_smul_right, symForm_smul_right,
      hsu2_eval, h3_orth X3, d.toInv.toSym.symm (stdBasis K f3_4), h3_orth Y3,
      d.toInv.toSym.smul_left, k_mul_zero, k_mul_zero, k_add_zero, K.zero_add]
  congr 1
  change K.mul c (K.mul (X f3_4) (Y f3_4)) = K.mul (Y f3_4) (K.mul (X f3_4) c)
  rw [K.mul_comm c, K.mul_comm (X f3_4), K.mul_assoc]

end FieldHelpers

end OMA.Mo354702

theorem OMA.solution : type_of% @OMA.S_mo_354702.main := by
  refine ⟨⟨OMA.Mo354702.qField⟩, fun K => ?_⟩
  refine ⟨OMA.Mo354702.fZero K, OMA.Mo354702.fAdd K, OMA.Mo354702.fNeg K, OMA.Mo354702.fMap K,
    ?_, ?_, ?_, ?_, OMA.Mo354702.pillar2 K, ?_⟩
  · intro G a b c
    refine ⟨OMA.Mo354702.diffH3_ext K fun X Y => K.add_assoc _ _ _,
            OMA.Mo354702.diffH3_ext K fun X Y => K.add_comm _ _,
            OMA.Mo354702.diffH3_ext K fun X Y => K.zero_add _,
            OMA.Mo354702.diffH3_ext K fun X Y => K.neg_add_cancel _⟩
  · intro G₁ G₂ φ a b
    exact ⟨OMA.Mo354702.diffH3_ext K fun _ _ => rfl,
           OMA.Mo354702.diffH3_ext K fun _ _ => rfl,
           OMA.Mo354702.diffH3_ext K fun _ _ => rfl⟩
  · intro G a; exact OMA.Mo354702.diffH3_ext K fun _ _ => rfl
  · intro G₁ G₂ G₃ ψ φ a; exact OMA.Mo354702.diffH3_ext K fun _ _ => rfl
  · refine ⟨OMA.Mo354702.Gsu2 K, OMA.Mo354702.Gt1 K, OMA.Mo354702.Gu2 K, OMA.Mo354702.Gt2 K,
      OMA.Mo354702.iT1Su2 K, OMA.Mo354702.iSu2U2 K, OMA.Mo354702.iT2U2 K,
      OMA.Mo354702.eSu2 K, OMA.Mo354702.eT1 K, OMA.Mo354702.eU2 K,
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      OMA.Mo354702.su2_isSemisimple K, fun _ _ => rfl,
      OMA.Mo354702.u2_not_semisimple K, OMA.Mo354702.u2_not_abelian K,
      ?_, ?_, ?_, ?_, ?_, OMA.Mo354702.eSu2_surj K, ?_,
      ?_, ?_, OMA.Mo354702.eT1_surj K, ?_, ?_,
      ?_, ?_, OMA.Mo354702.eU2_surj K, ?_, ?_⟩
    · -- IsInjectiveHom iT1Su2
      intro X Y h
      funext i
      match i with
      | ⟨0, _⟩ =>
        have h2 := congrFun h OMA.Mo354702.f2_3
        simpa [OMA.Mo354702.iT1Su2, OMA.S_mo_354702.vecSmul, OMA.S_mo_354702.stdBasis,
          OMA.Mo354702.f0_1, OMA.Mo354702.f2_3, OMA.Mo354702.k_mul_one] using h2
      | ⟨k + 1, hk⟩ => exact absurd hk (by simp)
    · -- IsInjectiveHom iSu2U2
      intro X Y h
      funext i
      match i with
      | ⟨0, _⟩ => exact congrFun h OMA.Mo354702.f0_4
      | ⟨1, _⟩ => exact congrFun h OMA.Mo354702.f1_4
      | ⟨2, _⟩ => exact congrFun h OMA.Mo354702.f2_4
      | ⟨k + 3, hk⟩ => exact absurd hk (by simp)
    · -- IsInjectiveHom iT2U2
      intro X Y h
      funext i
      match i with
      | ⟨0, _⟩ => exact congrFun h OMA.Mo354702.f2_4
      | ⟨1, _⟩ => exact congrFun h OMA.Mo354702.f3_4
      | ⟨k + 2, hk⟩ => exact absurd hk (by simp)
    · -- eSu2_add
      intro m n
      apply OMA.Mo354702.diffH3_ext K; intro X Y
      dsimp only [OMA.Mo354702.eSu2, OMA.Mo354702.fAdd]
      rw [Int.mul_add, K.ofInt_add, OMA.Mo354702.k_add_mul]
    · -- eSu2_inj
      intro m n h
      have h2 := congrArg (fun d : OMA.S_mo_354702.DiffH3 (OMA.Mo354702.Gsu2 K) =>
        d.toInv.toSym.eval (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f2_3) (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f2_3)) h
      simp [OMA.Mo354702.eSu2, OMA.Mo354702.dot3, OMA.S_mo_354702.stdBasis, OMA.Mo354702.f2_3,
        OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one, K.zero_add] at h2
      have := K.ofInt_inj (2 * m) (2 * n) h2
      omega
    · -- Cartan 3-cocycle non-vanishing on eSu2 1
      refine ⟨OMA.S_mo_354702.stdBasis K OMA.Mo354702.f0_3, OMA.S_mo_354702.stdBasis K OMA.Mo354702.f1_3,
        OMA.S_mo_354702.stdBasis K OMA.Mo354702.f2_3, ?_⟩
      simp only [OMA.S_mo_354702.cartanThreeForm, OMA.Mo354702.Gsu2, OMA.Mo354702.su2Lie]
      rw [show OMA.S_mo_354702.su2Bracket K (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f0_3)
            (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f1_3) =
            OMA.S_mo_354702.stdBasis K OMA.Mo354702.f2_3 from (OMA.Mo354702.su2_basis_brackets K).1]
      simp [OMA.Mo354702.eSu2, OMA.Mo354702.dot3, OMA.S_mo_354702.stdBasis, OMA.Mo354702.f2_3,
        OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one, K.zero_add]
      exact OMA.Mo354702.k_two_ne_zero K
    · -- eT1_add
      intro a b
      apply OMA.Mo354702.diffH3_ext K; intro X Y
      dsimp only [OMA.Mo354702.eT1, OMA.Mo354702.fAdd]
      exact OMA.Mo354702.k_add_mul K _ _ _
    · -- eT1_inj
      intro a b h
      have h0 := congrArg (fun d : OMA.S_mo_354702.DiffH3 (OMA.Mo354702.Gt1 K) =>
        d.toInv.toSym.eval (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f0_1) (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f0_1)) h
      simpa [OMA.Mo354702.eT1, OMA.S_mo_354702.stdBasis, OMA.Mo354702.f0_1, OMA.Mo354702.k_mul_one] using h0
    · -- fMap iT1Su2 (eSu2 k) = eT1 (K.ofInt (2 * k))
      intro k
      apply OMA.Mo354702.diffH3_ext K; intro X Y
      simp [OMA.Mo354702.fMap, OMA.Mo354702.iT1Su2, OMA.Mo354702.eSu2, OMA.Mo354702.eT1,
        OMA.Mo354702.dot3, OMA.S_mo_354702.vecSmul, OMA.S_mo_354702.stdBasis, OMA.Mo354702.f2_3,
        OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one, K.zero_add]
    · -- non-surjectivity of pullback to t₁
      intro d hd
      obtain ⟨m, rfl⟩ := OMA.Mo354702.eSu2_surj K d
      have h0 := congrArg (fun z : OMA.S_mo_354702.DiffH3 (OMA.Mo354702.Gt1 K) =>
        z.toInv.toSym.eval (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f0_1) (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f0_1)) hd
      simp [OMA.Mo354702.fMap, OMA.Mo354702.iT1Su2, OMA.Mo354702.eSu2, OMA.Mo354702.eT1,
        OMA.Mo354702.dot3, OMA.S_mo_354702.vecSmul, OMA.S_mo_354702.stdBasis, OMA.Mo354702.f0_1,
        OMA.Mo354702.f2_3, OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one, K.zero_add] at h0
      rw [← K.ofInt_one] at h0
      have := K.ofInt_inj (2 * m) 1 h0
      omega
    · -- eU2_add
      intro p q
      apply OMA.Mo354702.diffH3_ext K; intro X Y
      dsimp only [OMA.Mo354702.eU2, OMA.Mo354702.fAdd]
      rw [Int.mul_add, K.ofInt_add, OMA.Mo354702.k_add_mul, OMA.Mo354702.k_add_mul]
      rw [K.add_assoc, K.add_assoc]; congr 1
      rw [← K.add_assoc, K.add_comm (K.mul (K.ofInt (2 * q.1)) _), K.add_assoc]
    · -- eU2_inj
      intro p q h
      have h2 := congrArg (fun d : OMA.S_mo_354702.DiffH3 (OMA.Mo354702.Gu2 K) =>
        d.toInv.toSym.eval (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f2_4) (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f2_4)) h
      have h3 := congrArg (fun d : OMA.S_mo_354702.DiffH3 (OMA.Mo354702.Gu2 K) =>
        d.toInv.toSym.eval (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f3_4) (OMA.S_mo_354702.stdBasis K OMA.Mo354702.f3_4)) h
      simp [OMA.Mo354702.eU2, OMA.Mo354702.dot3, OMA.Mo354702.proj3, OMA.S_mo_354702.stdBasis,
        OMA.Mo354702.f2_4, OMA.Mo354702.f3_4,
        OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one, K.zero_add, OMA.Mo354702.k_add_zero] at h2 h3
      cases p; cases q
      exact Prod.ext (by have := K.ofInt_inj _ _ h2; omega) h3
    · -- fMap iSu2U2 (eU2 (k, c)) = eSu2 k
      intro k c
      apply OMA.Mo354702.diffH3_ext K; intro X Y
      simp [OMA.Mo354702.fMap, OMA.Mo354702.iSu2U2, OMA.Mo354702.eU2, OMA.Mo354702.eSu2,
        OMA.Mo354702.dot3, OMA.Mo354702.proj3, OMA.Mo354702.f3_4, OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_add_zero]
      rfl
    · -- pullback to t₂
      intro k c hdim
      refine ⟨?_, ?_, ?_⟩
      · simp [OMA.Mo354702.fMap, OMA.Mo354702.iT2U2, OMA.Mo354702.eU2, OMA.Mo354702.dot3,
          OMA.Mo354702.proj3, OMA.Mo354702.f0_2, OMA.Mo354702.f1_2, OMA.Mo354702.f3_4,
          OMA.S_mo_354702.stdBasis, OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one,
          K.zero_add, OMA.Mo354702.k_add_zero]
      · simp [OMA.Mo354702.fMap, OMA.Mo354702.iT2U2, OMA.Mo354702.eU2, OMA.Mo354702.dot3,
          OMA.Mo354702.proj3, OMA.Mo354702.f0_2, OMA.Mo354702.f1_2, OMA.Mo354702.f3_4,
          OMA.S_mo_354702.stdBasis, OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one,
          K.zero_add, OMA.Mo354702.k_add_zero]
      · simp [OMA.Mo354702.fMap, OMA.Mo354702.iT2U2, OMA.Mo354702.eU2, OMA.Mo354702.dot3,
          OMA.Mo354702.proj3, OMA.Mo354702.f0_2, OMA.Mo354702.f1_2, OMA.Mo354702.f3_4,
          OMA.S_mo_354702.stdBasis, OMA.Mo354702.k_mul_zero, OMA.Mo354702.k_mul_one,
          K.zero_add, OMA.Mo354702.k_add_zero]
