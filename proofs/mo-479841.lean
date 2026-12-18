import OMAStatements.S_mo_479841

namespace OMA_mo_479841

open OMA.S_mo_479841

-- Part 1: FrobRing algebra and Drinfeld curve geometry

section FrobAlg

variable {K : Type} (R : FrobRing K)

private lemma r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma r_add_neg (a : K) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private lemma r_add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

private lemma r_mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma r_right_distrib (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma r_mul_zero (a : K) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel R h

private lemma r_zero_mul (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private lemma r_neg_eq {a b : K} (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, r_add_neg]

private lemma r_neg_zero : R.neg R.zero = R.zero :=
  (r_neg_eq R (R.zero_add R.zero)).symm

private lemma r_neg_neg (a : K) : R.neg (R.neg a) = a :=
  (r_neg_eq R (R.neg_add_cancel a)).symm

private lemma r_add_four (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private lemma r_neg_add (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply r_neg_eq R
  rw [r_add_four R a b (R.neg a) (R.neg b), r_add_neg, r_add_neg, R.zero_add]

private lemma r_mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_eq R
  rw [← R.left_distrib, r_add_neg, r_mul_zero]

private lemma r_neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private lemma r_neg_mul_neg (a b : K) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private lemma r_F_neg (a : K) : R.F (R.neg a) = R.neg (R.F a) := by
  apply r_neg_eq R
  rw [← R.F_add, r_add_neg, R.F_zero]

private lemma r_add_left_comm (a b c : K) : R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

private lemma r_mul_left_comm (a b c : K) : R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private lemma r_sub_eq_zero_iff (a b : K) : frobSub R a b = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => R.add x b) h
    simp only [frobSub] at h1
    rw [R.add_assoc, R.neg_add_cancel, r_add_zero, R.zero_add] at h1
    exact h1
  · intro h; subst h; exact r_add_neg R a

private lemma r_sub_mul_left (a b c : K) :
    R.mul a (frobSub R b c) = frobSub R (R.mul a b) (R.mul a c) := by
  simp only [frobSub, R.left_distrib, r_mul_neg]

private lemma r_sub_mul_right (a b c : K) :
    R.mul (frobSub R a b) c = frobSub R (R.mul a c) (R.mul b c) := by
  simp only [frobSub, r_right_distrib, r_neg_mul]

private lemma r_det_mul (a1 b1 c1 d1 a2 b2 c2 d2 : K) :
    frobSub R (R.mul (R.add (R.mul a1 a2) (R.mul b1 c2)) (R.add (R.mul c1 b2) (R.mul d1 d2)))
              (R.mul (R.add (R.mul a1 b2) (R.mul b1 d2)) (R.add (R.mul c1 a2) (R.mul d1 c2))) =
    R.mul (frobSub R (R.mul a1 d1) (R.mul b1 c1)) (frobSub R (R.mul a2 d2) (R.mul b2 c2)) := by
  -- Expand LHS = (t1 + t2) + (t3 + t4) - ((s1 + s2) + (s3 + s4)) where t1=s1 and t4=s4 cancel
  simp only [frobSub, R.left_distrib, r_right_distrib, r_neg_add]
  have h1 : R.mul (R.mul a1 a2) (R.mul c1 b2) = R.mul (R.mul a1 b2) (R.mul c1 a2) := by
    rw [R.mul_assoc, r_mul_left_comm R a2 c1 b2, ← R.mul_assoc, R.mul_comm a2 b2,
        R.mul_assoc a1 c1 (R.mul b2 a2), r_mul_left_comm R c1 b2 a2, ← R.mul_assoc a1 b2]
  have h4 : R.mul (R.mul b1 c2) (R.mul d1 d2) = R.mul (R.mul b1 d2) (R.mul d1 c2) := by
    rw [R.mul_assoc, r_mul_left_comm R c2 d1 d2, ← R.mul_assoc, R.mul_comm c2 d2,
        R.mul_assoc b1 d1 (R.mul d2 c2), r_mul_left_comm R d1 d2 c2, ← R.mul_assoc b1 d2]
  have h2 : R.mul (R.mul a1 a2) (R.mul d1 d2) = R.mul (R.mul a1 d1) (R.mul a2 d2) := by
    rw [R.mul_assoc, r_mul_left_comm R a2 d1 d2, ← R.mul_assoc]
  have h3 : R.mul (R.mul b1 c2) (R.mul c1 b2) = R.mul (R.mul b1 c1) (R.mul b2 c2) := by
    rw [R.mul_assoc, r_mul_left_comm R c2 c1 b2, ← R.mul_assoc, R.mul_comm c2 b2]
  have hs2 : R.mul (R.mul a1 b2) (R.mul d1 c2) = R.mul (R.mul a1 d1) (R.mul b2 c2) := by
    rw [R.mul_assoc, r_mul_left_comm R b2 d1 c2, ← R.mul_assoc]
  have hs3 : R.mul (R.mul b1 d2) (R.mul c1 a2) = R.mul (R.mul b1 c1) (R.mul a2 d2) := by
    rw [R.mul_assoc, r_mul_left_comm R d2 c1 a2, ← R.mul_assoc, R.mul_comm d2 a2]
  rw [h1, h4, h2, h3, hs2, hs3, r_mul_neg, r_neg_mul, r_neg_mul, r_mul_neg, r_neg_neg]
  let X1 := R.mul (R.mul a1 b2) (R.mul c1 a2)
  let X4 := R.mul (R.mul b1 d2) (R.mul d1 c2)
  let P1 := R.mul (R.mul a1 d1) (R.mul a2 d2)
  let P2 := R.mul (R.mul b1 c1) (R.mul b2 c2)
  let Q1 := R.mul (R.mul a1 d1) (R.mul b2 c2)
  let Q2 := R.mul (R.mul b1 c1) (R.mul a2 d2)
  change R.add (R.add (R.add X1 P2) (R.add P1 X4))
    (R.add (R.add (R.neg X1) (R.neg Q2)) (R.add (R.neg Q1) (R.neg X4))) =
    R.add (R.add P1 (R.neg Q2)) (R.add (R.neg Q1) P2)
  rw [r_add_four R (R.add X1 P2) (R.add P1 X4) (R.add (R.neg X1) (R.neg Q2)) (R.add (R.neg Q1) (R.neg X4))]
  rw [r_add_four R X1 P2 (R.neg X1) (R.neg Q2), r_add_neg, R.zero_add]
  rw [r_add_four R P1 X4 (R.neg Q1) (R.neg X4), r_add_neg, r_add_zero]
  rw [r_add_four R P2 (R.neg Q2) P1 (R.neg Q1), R.add_comm P2 P1,
      r_add_four R P1 P2 (R.neg Q2) (R.neg Q1), R.add_comm P2 (R.neg Q1)]

private lemma part1 :
    IsSL2Fixed R (sl2MatOne R) ∧
    (∀ g h, IsSL2Fixed R g → IsSL2Fixed R h → IsSL2Fixed R (sl2MatMul R g h)) ∧
    (∀ g, IsSL2Fixed R g → IsSL2Fixed R (sl2MatInv R g)) ∧
    (∀ g p, IsSL2Fixed R g → dlDet R (sl2Act R g p) = dlDet R p) ∧
    (IsCoxeterTorus R R.one ∧
     ∀ t₁ t₂, IsCoxeterTorus R t₁ → IsCoxeterTorus R t₂ → IsCoxeterTorus R (R.mul t₁ t₂)) ∧
    (∀ t p, IsCoxeterTorus R t → OnDrinfeldCurve R p → OnDrinfeldCurve R (torusAct R t p)) ∧
    (∀ g t p, sl2Act R g (torusAct R t p) = torusAct R t (sl2Act R g p)) ∧
    (∀ p q, OnDrinfeldCurve R p → OnDrinfeldCurve R q →
      (R.mul p.1 q.2 = R.mul p.2 q.1 ↔
        ∃ t, IsCoxeterTorus R t ∧ torusAct R t p = q ∧
          ∀ t', torusAct R t' p = q → t' = t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sl2MatOne
    refine ⟨R.F_one, R.F_zero, R.F_zero, R.F_one, ?_⟩
    simp only [sl2MatOne, frobSub, R.one_mul, r_mul_zero, r_neg_zero, r_add_zero]
  · -- sl2MatMul
    intro g h ⟨hga, hgb, hgc, hgd, hgdet⟩ ⟨hha, hhb, hhc, hhd, hhdet⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [sl2MatMul, R.F_add, R.F_mul, hga, hgb, hha, hhc]
    · simp only [sl2MatMul, R.F_add, R.F_mul, hga, hgb, hhb, hhd]
    · simp only [sl2MatMul, R.F_add, R.F_mul, hgc, hgd, hha, hhc]
    · simp only [sl2MatMul, R.F_add, R.F_mul, hgc, hgd, hhb, hhd]
    · simp only [sl2MatMul]
      rw [r_det_mul R g.a g.b g.c g.d h.a h.b h.c h.d, hgdet, hhdet, R.one_mul]
  · -- sl2MatInv
    intro g ⟨hga, hgb, hgc, hgd, hgdet⟩
    refine ⟨hgd, ?_, ?_, hga, ?_⟩
    · simp only [sl2MatInv, r_F_neg, hgb]
    · simp only [sl2MatInv, r_F_neg, hgc]
    · simp only [sl2MatInv, r_neg_mul_neg]
      rw [R.mul_comm g.d g.a]
      exact hgdet
  · -- dlDet invariant under sl2Act
    intro g ⟨x, y⟩ ⟨hga, hgb, hgc, hgd, hgdet⟩
    simp only [dlDet, sl2Act, R.F_add, R.F_mul, hga, hgb, hgc, hgd]
    have h := r_det_mul R g.a g.b g.c g.d (R.F x) x (R.F y) y
    rw [h, hgdet, R.one_mul]
  · -- IsCoxeterTorus 1 and closure under mul
    refine ⟨?_, ?_⟩
    · simp only [IsCoxeterTorus, R.F_one, R.one_mul]
    · intro t₁ t₂ h1 h2
      simp only [IsCoxeterTorus] at h1 h2 ⊢
      rw [R.F_mul, R.mul_assoc, r_mul_left_comm R t₂ (R.F t₁) (R.F t₂), ← R.mul_assoc, h1, R.one_mul, h2]
  · -- torusAct preserves OnDrinfeldCurve
    intro t ⟨x, y⟩ ht hp
    simp only [OnDrinfeldCurve, dlDet, torusAct, IsCoxeterTorus] at ht hp ⊢
    rw [R.F_mul, R.F_mul]
    have h1 : R.mul (R.mul (R.F t) (R.F x)) (R.mul t y) = R.mul (R.mul t (R.F t)) (R.mul (R.F x) y) := by
      rw [R.mul_assoc, r_mul_left_comm R (R.F x) t y, ← R.mul_assoc, R.mul_comm (R.F t) t]
    have h2 : R.mul (R.mul t x) (R.mul (R.F t) (R.F y)) = R.mul (R.mul t (R.F t)) (R.mul x (R.F y)) := by
      rw [R.mul_assoc, r_mul_left_comm R x (R.F t) (R.F y), ← R.mul_assoc]
    rw [h1, h2, ht, R.one_mul, R.one_mul]
    exact hp
  · -- sl2Act and torusAct commute
    intro g t ⟨x, y⟩
    simp only [sl2Act, torusAct, R.left_distrib]
    congr 1
    · rw [r_mul_left_comm R g.a t x, r_mul_left_comm R g.b t y]
    · rw [r_mul_left_comm R g.c t x, r_mul_left_comm R g.d t y]
  · -- Free T_s-torsor fibers
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ hp hq
    constructor
    · intro hcol
      let t := frobSub R (R.mul (R.F x1) y2) (R.mul (R.F y1) x2)
      have htx : R.mul t x1 = x2 := by
        simp only [t, r_sub_mul_right]
        have h1 : R.mul (R.mul (R.F x1) y2) x1 = R.mul (R.mul (R.F x1) y1) x2 := by
          rw [R.mul_assoc, R.mul_comm y2 x1, hcol, ← R.mul_assoc]
        have h2 : R.mul (R.mul (R.F y1) x2) x1 = R.mul (R.mul x1 (R.F y1)) x2 := by
          rw [R.mul_assoc, R.mul_comm x2 x1, ← R.mul_assoc, R.mul_comm (R.F y1) x1]
        rw [h1, h2, ← r_sub_mul_right]
        exact (congrArg (fun z => R.mul z x2) hp).trans (R.one_mul x2)
      have hty : R.mul t y1 = y2 := by
        simp only [t, r_sub_mul_right]
        have h1 : R.mul (R.mul (R.F x1) y2) y1 = R.mul (R.mul (R.F x1) y1) y2 := by
          rw [R.mul_assoc, R.mul_comm y2 y1, ← R.mul_assoc]
        have h2 : R.mul (R.mul (R.F y1) x2) y1 = R.mul (R.mul x1 (R.F y1)) y2 := by
          rw [R.mul_assoc, R.mul_comm x2 y1, ← hcol, R.mul_comm x1 y2, ← R.mul_assoc,
              R.mul_comm (R.F y1) y2, R.mul_assoc, R.mul_comm (R.F y1) x1, ← R.mul_assoc,
              R.mul_assoc, R.mul_comm y2 (R.mul x1 (R.F y1))]
        rw [h1, h2, ← r_sub_mul_right]
        exact (congrArg (fun z => R.mul z y2) hp).trans (R.one_mul y2)
      have hact : torusAct R t (x1, y1) = (x2, y2) := Prod.ext htx hty
      have ht_torus : IsCoxeterTorus R t := by
        have hdl : dlDet R (torusAct R t (x1, y1)) = R.one := by rw [hact]; exact hq
        simp only [dlDet, torusAct] at hdl
        rw [R.F_mul, R.F_mul] at hdl
        have h1 : R.mul (R.mul (R.F t) (R.F x1)) (R.mul t y1) = R.mul (R.mul t (R.F t)) (R.mul (R.F x1) y1) := by
          rw [R.mul_assoc, r_mul_left_comm R (R.F x1) t y1, ← R.mul_assoc, R.mul_comm (R.F t) t]
        have h2 : R.mul (R.mul t x1) (R.mul (R.F t) (R.F y1)) = R.mul (R.mul t (R.F t)) (R.mul x1 (R.F y1)) := by
          rw [R.mul_assoc, r_mul_left_comm R x1 (R.F t) (R.F y1), ← R.mul_assoc]
        rw [h1, h2, ← r_sub_mul_left] at hdl
        change R.mul (R.mul t (R.F t)) (dlDet R (x1, y1)) = R.one at hdl
        rw [hp, r_mul_one] at hdl
        exact hdl
      refine ⟨t, ht_torus, hact, ?_⟩
      intro t' ht'
      have hx' : R.mul t' x1 = x2 := congrArg Prod.fst ht'
      have hy' : R.mul t' y1 = y2 := congrArg Prod.snd ht'
      have hcalc : t' = R.mul t' (dlDet R (x1, y1)) := by rw [hp, r_mul_one]
      rw [hcalc]
      simp only [dlDet, r_sub_mul_left, t]
      congr 1
      · rw [r_mul_left_comm R t' (R.F x1) y1, hy']
      · rw [← R.mul_assoc, hx', R.mul_comm x2 (R.F y1)]
    · rintro ⟨t, _, hact, _⟩
      have hx : R.mul t x1 = x2 := congrArg Prod.fst hact
      have hy : R.mul t y1 = y2 := congrArg Prod.snd hact
      dsimp only
      rw [← hx, ← hy, r_mul_left_comm R x1 t y1, R.mul_comm x1 y1, r_mul_left_comm R t y1 x1]

end FrobAlg

-- Part 2 & Part 3: sumFin helpers

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]

private lemma sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

private lemma sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin]; rw [ih]; omega

private lemma sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin]; rw [ih, Int.mul_add]

private lemma sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin]; rw [ih, Int.add_mul]

private lemma sumFin_comm {m n : Nat} (F : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => F i j)) = sumFin (fun j => sumFin (fun i => F i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ihn =>
      have h := ihn (fun i j => F i j.castSucc)
      simp only [sumFin] at h ⊢
      omega
  | succ m ihm =>
    simp only [sumFin]
    rw [ihm, ← sumFin_add]

private lemma sumFin_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

private lemma sumFin_single {n : Nat} (i₀ : Fin n) (c : Int) :
    sumFin (fun i : Fin n => if i = i₀ then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [sumFin]
    by_cases hlast : i₀.val = n
    · have hi0 : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hi0
      have h0 : sumFin (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        have hfun : (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = fun _ => 0 := by
          funext i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [if_neg hne]
        rw [hfun, sumFin_zero]
      rw [h0, if_pos rfl, Int.zero_add]
    · have hlt : i₀.val < n := by omega
      let i₀' : Fin n := ⟨i₀.val, hlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i₀ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ite_false, Int.add_zero]
      have hcongr : (fun i : Fin n => if i.castSucc = i₀ then c else 0) =
          (fun i : Fin n => if i = i₀' then c else 0) := by
        funext i
        by_cases h : i = i₀'
        · have h' : i.castSucc = i₀ := Fin.ext (by rw [h]; rfl)
          rw [if_pos h', if_pos h]
        · have h' : i.castSucc ≠ i₀ := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
          rw [if_neg h', if_neg h]
      rw [hcongr, ih i₀']

private lemma sumFin_perm {n : Nat} (σ : Fin n → Fin n) (hσ : IsBijection σ) (f : Fin n → Int) :
    sumFin (fun i => f (σ i)) = sumFin f := by
  have hL : sumFin (fun i => f (σ i)) =
      sumFin (fun i => sumFin (fun j => if j = σ i then f j else 0)) := by
    apply sumFin_congr; intro i
    rw [← sumFin_single (σ i) (f (σ i))]
    apply sumFin_congr; intro j
    by_cases h : j = σ i
    · subst h; simp
    · simp [h]
  rw [hL, sumFin_comm]
  apply sumFin_congr; intro j
  obtain ⟨i₀, hi₀⟩ := hσ.2 j
  have hcongr : (fun i => if j = σ i then f j else 0) =
      (fun i => if i = i₀ then f j else 0) := by
    funext i
    by_cases h : i = i₀
    · subst h; simp [hi₀]
    · have hne : j ≠ σ i := fun heq => h (hσ.1 i i₀ (heq.symm.trans hi₀.symm))
      simp [h, hne]
  rw [hcongr, sumFin_single]

-- Part 2: Direct-sum decomposition H_c^0(X(1)) = 1 + St

private lemma part2 (q : Nat) (σ : Fin (q + 1) → Fin (q + 1)) (hσ : IsBijection σ) :
    (∀ f : Fin (q + 1) → Int, IsConst f → IsConst (fun i => f (σ i))) ∧
    (∀ f : Fin (q + 1) → Int, IsSteinberg f → IsSteinberg (fun i => f (σ i))) ∧
    (∀ f : Fin (q + 1) → Int, IsConst f → IsSteinberg f → ∀ i, f i = 0) ∧
    (∀ f : Fin (q + 1) → Int,
      ∃ f₁ fSt : Fin (q + 1) → Int,
        IsConst f₁ ∧ IsSteinberg fSt ∧
        (∀ i, ((q + 1 : Nat) : Int) * f i = f₁ i + fSt i) ∧
        (∀ g₁ gSt : Fin (q + 1) → Int,
          IsConst g₁ → IsSteinberg gSt →
          (∀ i, ((q + 1 : Nat) : Int) * f i = g₁ i + gSt i) →
          (∀ i, g₁ i = f₁ i) ∧ (∀ i, gSt i = fSt i)) ∧
        (∀ h₁ hSt : Fin (q + 1) → Int,
          IsConst h₁ → IsSteinberg hSt →
          (∀ i, ((q + 1 : Nat) : Int) * f (σ i) = h₁ i + hSt i) →
          (∀ i, h₁ i = f₁ (σ i)) ∧ (∀ i, hSt i = fSt (σ i)))) := by
  have hconst_st : ∀ f : Fin (q + 1) → Int, IsConst f → IsSteinberg f → ∀ i, f i = 0 := by
    intro f hfc hfst i
    have hsum : sumFin f = ((q + 1 : Nat) : Int) * f i := by
      rw [← sumFin_const (q + 1) (f i)]
      exact sumFin_congr (fun j => hfc j i)
    rw [hfst] at hsum
    have hpos : ((q + 1 : Nat) : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hsum.symm with h0 | h0
    · exact absurd h0 hpos
    · exact h0
  refine ⟨fun f hf i j => hf (σ i) (σ j),
          fun f hf => by rw [IsSteinberg, sumFin_perm σ hσ f]; exact hf,
          hconst_st, ?_⟩
  intro f
  let f₁ : Fin (q + 1) → Int := fun _ => sumFin f
  let fSt : Fin (q + 1) → Int := fun i => ((q + 1 : Nat) : Int) * f i - sumFin f
  have hf₁ : IsConst f₁ := fun _ _ => rfl
  have hfSt : IsSteinberg fSt := by
    simp only [IsSteinberg, fSt]
    have hsub : (fun i : Fin (q + 1) => ((q + 1 : Nat) : Int) * f i - sumFin f) =
        (fun i => ((q + 1 : Nat) : Int) * f i + (-sumFin f)) := funext fun _ => by omega
    rw [hsub, sumFin_add, sumFin_mul_left, sumFin_const]
    have : ((q + 1 : Nat) : Int) * (-sumFin f) = -(((q + 1 : Nat) : Int) * sumFin f) :=
      Int.mul_neg _ _
    omega
  have hsum : ∀ i, ((q + 1 : Nat) : Int) * f i = f₁ i + fSt i := fun i => by
    simp only [f₁, fSt]; omega
  have huniq : ∀ (g₁ gSt : Fin (q + 1) → Int),
      IsConst g₁ → IsSteinberg gSt →
      (∀ i, ((q + 1 : Nat) : Int) * f i = g₁ i + gSt i) →
      (∀ i, g₁ i = f₁ i) ∧ (∀ i, gSt i = fSt i) := by
    intro g₁ gSt hg₁ hgSt hgs
    let d : Fin (q + 1) → Int := fun i => g₁ i - f₁ i
    have hdc : IsConst d := fun i j => by simp only [d, hg₁ i j, hf₁ i j]
    have hdst : IsSteinberg d := by
      have hdeq : d = fun i => fSt i + (-gSt i) := funext fun i => by
        have h1 := hsum i; have h2 := hgs i; simp only [d]; omega
      rw [IsSteinberg, hdeq, sumFin_add, hfSt]
      have hneg : sumFin (fun i => -gSt i) = -sumFin gSt := by
        have h1 : (fun i => -gSt i) = (fun i => (-1 : Int) * gSt i) := funext fun _ => by omega
        rw [h1, sumFin_mul_left]; omega
      rw [hneg, hgSt]; omega
    have hd0 : ∀ i, g₁ i = f₁ i := fun i => by
      have h := hconst_st d hdc hdst i; simp only [d] at h; omega
    exact ⟨hd0, fun i => by have h1 := hsum i; have h2 := hgs i; have h3 := hd0 i; omega⟩
  refine ⟨f₁, fSt, hf₁, hfSt, hsum, huniq, ?_⟩
  intro h₁ hSt hh₁ hhSt hhs
  let d : Fin (q + 1) → Int := fun i => h₁ i - f₁ (σ i)
  have hdc : IsConst d := fun i j => by simp only [d, hh₁ i j, hf₁ (σ i) (σ j)]
  have hdst : IsSteinberg d := by
    have hdeq : d = fun i => fSt (σ i) + (-hSt i) := funext fun i => by
      have h1 := hsum (σ i); have h2 := hhs i; simp only [d]; omega
    rw [IsSteinberg, hdeq, sumFin_add, sumFin_perm σ hσ fSt, hfSt]
    have hneg : sumFin (fun i => -hSt i) = -sumFin hSt := by
      have h1 : (fun i => -hSt i) = (fun i => (-1 : Int) * hSt i) := funext fun _ => by omega
      rw [h1, sumFin_mul_left]; omega
    rw [hneg, hhSt]; omega
  have hd0 : ∀ i, h₁ i = f₁ (σ i) := fun i => by
    have h := hconst_st d hdc hdst i; simp only [d] at h; omega
  exact ⟨hd0, fun i => by have h1 := hsum (σ i); have h2 := hhs i; have h3 := hd0 i; omega⟩

-- Part 3: General finite-group Lefschetz character theory

private lemma innerZ_sum_left {N m : Nat} (G : FinGroup N)
    (F : Fin m → Fin N → Int) (ψ : Fin N → Int) :
    innerZ G (fun g => sumFin (fun i => F i g)) ψ =
      sumFin (fun i => innerZ G (F i) ψ) := by
  simp only [innerZ]
  rw [← sumFin_comm]
  apply sumFin_congr; intro g
  rw [sumFin_mul_right]

private lemma innerZ_sum_right {N m : Nat} (G : FinGroup N)
    (χ : Fin N → Int) (F : Fin m → Fin N → Int) :
    innerZ G χ (fun g => sumFin (fun i => F i g)) =
      sumFin (fun i => innerZ G χ (F i)) := by
  simp only [innerZ]
  rw [← sumFin_comm]
  apply sumFin_congr; intro g
  rw [sumFin_mul_left]

private lemma innerZ_smul_left {N : Nat} (G : FinGroup N) (c : Int) (χ ψ : Fin N → Int) :
    innerZ G (fun g => c * χ g) ψ = c * innerZ G χ ψ := by
  simp only [innerZ]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro g
  exact Int.mul_assoc c (χ g) (ψ (G.inv g))

private lemma innerZ_smul_right {N : Nat} (G : FinGroup N) (c : Int) (χ ψ : Fin N → Int) :
    innerZ G χ (fun g => c * ψ g) = c * innerZ G χ ψ := by
  simp only [innerZ]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro g
  rw [← Int.mul_assoc, Int.mul_comm (χ g) c, Int.mul_assoc]

private lemma altSign_sq (i : Nat) : altSign i * altSign i = 1 := by
  simp only [altSign]
  by_cases h : i % 2 = 0 <;> simp [h]

private lemma sumFin_sq_nonneg {r : Nat} (a : Fin r → Nat) :
    0 ≤ sumFin (fun ρ : Fin r => (a ρ : Int) * (a ρ : Int)) := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih =>
    simp only [sumFin]
    have h1 := ih (fun ρ => a ρ.castSucc)
    have h2 : 0 ≤ (a ⟨r, Nat.lt_succ_self r⟩ : Int) * (a ⟨r, Nat.lt_succ_self r⟩ : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega

private lemma sumFin_sq_eq_one {r : Nat} (a : Fin r → Nat) :
    sumFin (fun ρ : Fin r => (a ρ : Int) * (a ρ : Int)) = 1 ↔
      ∃ ρ, a ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → a ρ' = 0 := by
  constructor
  · intro h
    induction r with
    | zero => simp [sumFin] at h
    | succ r ih =>
      simp only [sumFin] at h
      have h1 := sumFin_sq_nonneg (fun ρ : Fin r => a ρ.castSucc)
      have hlast_nn : 0 ≤ (a ⟨r, Nat.lt_succ_self r⟩ : Int) * (a ⟨r, Nat.lt_succ_self r⟩ : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      by_cases ha : a ⟨r, Nat.lt_succ_self r⟩ = 0
      · simp only [ha, Int.ofNat_zero, Int.mul_zero, Int.add_zero] at h
        obtain ⟨ρ₀, hρ₀, hrest⟩ := ih (fun ρ => a ρ.castSucc) h
        refine ⟨ρ₀.castSucc, hρ₀, ?_⟩
        intro ρ' hne
        by_cases hlt : ρ'.val < r
        · have hne' : (⟨ρ'.val, hlt⟩ : Fin r) ≠ ρ₀ := fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))
          exact hrest ⟨ρ'.val, hlt⟩ hne'
        · have heq : ρ' = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := ρ'.isLt; dsimp; omega)
          rw [heq]; exact ha
      · have hge1 : 1 ≤ a ⟨r, Nat.lt_succ_self r⟩ := by omega
        have hsq : 1 ≤ (a ⟨r, Nat.lt_succ_self r⟩ : Int) * (a ⟨r, Nat.lt_succ_self r⟩ : Int) := by
          have h1' : (1 : Int) ≤ (a ⟨r, Nat.lt_succ_self r⟩ : Int) := by omega
          exact Int.mul_le_mul h1' h1' (by omega) (by omega)
        have hsum0 : sumFin (fun ρ : Fin r => (a ρ.castSucc : Int) * (a ρ.castSucc : Int)) = 0 := by omega
        have hlast1 : (a ⟨r, Nat.lt_succ_self r⟩ : Int) * (a ⟨r, Nat.lt_succ_self r⟩ : Int) = 1 := by omega
        have ha1 : a ⟨r, Nat.lt_succ_self r⟩ = 1 := by
          match hval : a ⟨r, Nat.lt_succ_self r⟩ with
          | 0 => exact absurd hval ha
          | 1 => rfl
          | k + 2 =>
            have hval' : (a ⟨r, Nat.lt_succ_self r⟩ : Int) = ((k + 2 : Nat) : Int) := congrArg Nat.cast hval
            rw [hval'] at hlast1
            have h2' : (2 : Int) ≤ ((k + 2 : Nat) : Int) := by omega
            have h4 : (4 : Int) ≤ ((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int) :=
              Int.mul_le_mul h2' h2' (by omega) (by omega)
            omega
        refine ⟨⟨r, Nat.lt_succ_self r⟩, ha1, ?_⟩
        have hall0 : ∀ (q : Nat) (b : Fin q → Nat),
            sumFin (fun ρ : Fin q => (b ρ : Int) * (b ρ : Int)) = 0 → ∀ ρ, b ρ = 0 := by
          intro q
          induction q with
          | zero => intro _ _ ρ; exact Fin.elim0 ρ
          | succ q ihq =>
            intro b hb ρ
            simp only [sumFin] at hb
            have hp1 := sumFin_sq_nonneg (fun ρ : Fin q => b ρ.castSucc)
            have hp2 : 0 ≤ (b ⟨q, Nat.lt_succ_self q⟩ : Int) * (b ⟨q, Nat.lt_succ_self q⟩ : Int) :=
              Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            by_cases hlt : ρ.val < q
            · exact ihq (fun ρ => b ρ.castSucc) (by omega) ⟨ρ.val, hlt⟩
            · have heq : ρ = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext (by have := ρ.isLt; dsimp; omega)
              rw [heq]
              have hsq0 : (b ⟨q, Nat.lt_succ_self q⟩ : Int) * (b ⟨q, Nat.lt_succ_self q⟩ : Int) = 0 := by omega
              rcases Int.mul_eq_zero.mp hsq0 with hz | hz <;> omega
        intro ρ' hne
        have hlt : ρ'.val < r := by
          have : ρ'.val ≠ r := fun heq => hne (Fin.ext heq)
          omega
        exact hall0 r (fun ρ => a ρ.castSucc) hsum0 ⟨ρ'.val, hlt⟩
  · rintro ⟨ρ₀, h1, h0⟩
    have hcongr : (fun ρ : Fin r => (a ρ : Int) * (a ρ : Int)) =
        (fun ρ : Fin r => if ρ = ρ₀ then (1 : Int) else 0) := by
      funext ρ
      by_cases h : ρ = ρ₀
      · subst h; simp [h1]
      · simp [h, h0 ρ h]
    rw [hcongr, sumFin_single]

private lemma part3 (N D r : Nat) (G : FinGroup N) (irred : Fin r → Fin N → Int)
    (hN : 0 < N) (horth : IsOrthonormal G irred) :
    (∀ (mult : Fin (D + 1) → Fin r → Nat) (ρ : Fin r),
      innerZ G (lefschetzChar irred mult) (irred ρ) =
        (N : Int) * sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int))) ∧
    (∀ (mult : Fin (D + 1) → Fin r → Nat),
      (∀ ρ i j, 0 < mult i ρ → 0 < mult j ρ → i = j) →
      (∀ ρ i, 0 < mult i ρ →
        innerZ G (lefschetzChar irred mult) (irred ρ) =
          altSign i.val * (N : Int) * (mult i ρ : Int) ∧
        innerZ G (lefschetzChar irred mult) (irred ρ) ≠ 0) ∧
      (∀ ρ, (∀ i, mult i ρ = 0) →
        innerZ G (lefschetzChar irred mult) (irred ρ) = 0)) ∧
    (∀ (mult : Fin (D + 1) → Fin r → Nat) (d : Fin (D + 1)),
      (∀ i, i ≠ d → ∀ ρ, mult i ρ = 0) →
      (∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
          (N : Int) * (mult d ρ : Int)) ∧
      innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
        (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) ∧
      (innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) = (N : Int) ↔
        ∃ ρ, mult d ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → mult d ρ' = 0)) ∧
    (1 ≤ D → 1 ≤ r →
      ∃ m₁ m₂ : Fin (D + 1) → Fin r → Nat,
        m₁ ≠ m₂ ∧ ∀ g, lefschetzChar irred m₁ g = lefschetzChar irred m₂ g) := by
  have hdeg : ∀ (mult : Fin (D + 1) → Fin r → Nat) (i : Fin (D + 1)) (ρ : Fin r),
      innerZ G (degChar irred mult i) (irred ρ) = (mult i ρ : Int) * (N : Int) := by
    intro mult i ρ
    unfold degChar
    rw [innerZ_sum_left]
    have hcongr : (fun ρ' : Fin r => innerZ G (fun g => (mult i ρ' : Int) * irred ρ' g) (irred ρ)) =
        (fun ρ' : Fin r => if ρ' = ρ then (mult i ρ : Int) * (N : Int) else 0) := by
      funext ρ'
      rw [innerZ_smul_left, horth ρ' ρ]
      by_cases h : ρ' = ρ
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg h, Int.mul_zero]
    rw [hcongr, sumFin_single]
  have hlef : ∀ (mult : Fin (D + 1) → Fin r → Nat) (ρ : Fin r),
      innerZ G (lefschetzChar irred mult) (irred ρ) =
        (N : Int) * sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int)) := by
    intro mult ρ
    unfold lefschetzChar
    rw [innerZ_sum_left, ← sumFin_mul_left]
    apply sumFin_congr; intro i
    rw [innerZ_smul_left, hdeg, ← Int.mul_assoc, Int.mul_comm (altSign i.val * (mult i ρ : Int)) (N : Int)]
  refine ⟨hlef, ?_, ?_, ?_⟩
  · -- Degree-disjointness
    intro mult hdisj
    refine ⟨?_, ?_⟩
    · intro ρ i hpos
      rw [hlef]
      have hcongr : (fun j : Fin (D + 1) => altSign j.val * (mult j ρ : Int)) =
          (fun j : Fin (D + 1) => if j = i then altSign i.val * (mult i ρ : Int) else 0) := by
        funext j
        by_cases h : j = i
        · subst h; rw [if_pos rfl]
        · have hj0 : mult j ρ = 0 := by
            match hval : mult j ρ with
            | 0 => rfl
            | k + 1 => exact absurd (hdisj ρ j i (by omega) hpos) h
          rw [if_neg h, hj0]; simp
      rw [hcongr, sumFin_single]
      have heq : (N : Int) * (altSign i.val * (mult i ρ : Int)) =
          altSign i.val * (N : Int) * (mult i ρ : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm (N : Int) (altSign i.val)]
      refine ⟨heq, ?_⟩
      rw [heq]
      intro h0
      have halt : altSign i.val ≠ 0 := by simp only [altSign]; by_cases h : i.val % 2 = 0 <;> simp [h]
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · rcases Int.mul_eq_zero.mp h1 with h3 | h4
        · exact halt h3
        · omega
      · omega
    · intro ρ hall0
      rw [hlef]
      have h0 : sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int)) = 0 := by
        rw [← sumFin_zero (D + 1)]
        apply sumFin_congr; intro i; simp [hall0 i]
      rw [h0, Int.mul_zero]
  · -- Single-degree concentration
    intro mult d hconc
    have hlef_d : ∀ g, lefschetzChar irred mult g = altSign d.val * degChar irred mult d g := by
      intro g
      simp only [lefschetzChar]
      have hcongr : (fun i : Fin (D + 1) => altSign i.val * degChar irred mult i g) =
          (fun i : Fin (D + 1) => if i = d then altSign d.val * degChar irred mult d g else 0) := by
        funext i
        by_cases h : i = d
        · subst h; rw [if_pos rfl]
        · have hd0 : degChar irred mult i g = 0 := by
            simp only [degChar]
            rw [← sumFin_zero r]
            apply sumFin_congr; intro ρ; simp [hconc i h ρ]
          rw [if_neg h, hd0, Int.mul_zero]
      rw [hcongr, sumFin_single]
    have h1 : ∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
        (N : Int) * (mult d ρ : Int) := by
      intro ρ
      have hl : lefschetzChar irred mult = fun g => altSign d.val * degChar irred mult d g :=
        funext hlef_d
      rw [hl, innerZ_smul_left, ← Int.mul_assoc, altSign_sq, Int.one_mul, hdeg, Int.mul_comm]
    have hnorm : innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
        (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) := by
      have hl : lefschetzChar irred mult = fun g => altSign d.val * degChar irred mult d g :=
        funext hlef_d
      rw [hl, innerZ_smul_left, innerZ_smul_right, ← Int.mul_assoc, altSign_sq, Int.one_mul]
      unfold degChar
      rw [innerZ_sum_right, ← sumFin_mul_left]
      apply sumFin_congr; intro ρ
      rw [innerZ_smul_right]
      change (mult d ρ : Int) * innerZ G (degChar irred mult d) (irred ρ) = _
      rw [hdeg, ← Int.mul_assoc, Int.mul_comm ((mult d ρ : Int) * (mult d ρ : Int)) (N : Int)]
    refine ⟨h1, hnorm, ?_⟩
    rw [hnorm]
    have hN0 : (N : Int) ≠ 0 := by omega
    constructor
    · intro heq
      have hmul : (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) =
          (N : Int) * 1 := by rw [Int.mul_one]; exact heq
      have hsub : (N : Int) * (sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) - 1) = 0 := by
        rw [Int.mul_sub, Int.mul_one]; omega
      rcases Int.mul_eq_zero.mp hsub with h0 | h0
      · exact absurd h0 hN0
      · exact (sumFin_sq_eq_one (mult d)).mp (by omega)
    · intro hex
      rw [(sumFin_sq_eq_one (mult d)).mpr hex, Int.mul_one]
  · -- Cancellation obstruction
    intro hD hr
    let m₁ : Fin (D + 1) → Fin r → Nat := fun _ _ => 0
    let m₂ : Fin (D + 1) → Fin r → Nat := fun i ρ => if (i.val = 0 ∨ i.val = 1) ∧ ρ.val = 0 then 1 else 0
    refine ⟨m₁, m₂, ?_, ?_⟩
    · intro heq
      have h := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [m₁, m₂] at h
    · intro g
      have h1 : lefschetzChar irred m₁ g = 0 := by
        simp only [lefschetzChar, degChar, m₁]
        rw [← sumFin_zero (D + 1)]
        apply sumFin_congr; intro i
        have h0 : sumFin (fun ρ : Fin r => ((0 : Nat) : Int) * irred ρ g) = 0 := by
          rw [← sumFin_zero r]; apply sumFin_congr; intro _; simp
        rw [h0, Int.mul_zero]
      have h2 : lefschetzChar irred m₂ g = 0 := by
        simp only [lefschetzChar]
        let i0 : Fin (D + 1) := ⟨0, by omega⟩
        let i1 : Fin (D + 1) := ⟨1, by omega⟩
        let ρ0 : Fin r := ⟨0, by omega⟩
        have hsplit : (fun i : Fin (D + 1) => altSign i.val * degChar irred m₂ i g) =
            (fun i => (if i = i0 then irred ρ0 g else 0) + (if i = i1 then -(irred ρ0 g) else 0)) := by
          funext i
          by_cases h0 : i = i0
          · subst h0
            have hne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hdeg0 : degChar irred m₂ i0 g = irred ρ0 g := by
              simp only [degChar]
              have hc : (fun ρ : Fin r => (m₂ i0 ρ : Int) * irred ρ g) =
                  (fun ρ : Fin r => if ρ = ρ0 then irred ρ0 g else 0) := by
                funext ρ
                by_cases hρ : ρ = ρ0
                · subst hρ; simp [m₂, i0, ρ0]
                · have hρne : ρ.val ≠ 0 := fun hv => hρ (Fin.ext hv)
                  simp [m₂, hρ, hρne]
              rw [hc, sumFin_single]
            rw [hdeg0, if_pos rfl, if_neg hne]
            simp [altSign, i0]
          · by_cases h1' : i = i1
            · subst h1'
              have hdeg1 : degChar irred m₂ i1 g = irred ρ0 g := by
                simp only [degChar]
                have hc : (fun ρ : Fin r => (m₂ i1 ρ : Int) * irred ρ g) =
                    (fun ρ : Fin r => if ρ = ρ0 then irred ρ0 g else 0) := by
                  funext ρ
                  by_cases hρ : ρ = ρ0
                  · subst hρ; simp [m₂, i1, ρ0]
                  · have hρne : ρ.val ≠ 0 := fun hv => hρ (Fin.ext hv)
                    simp [m₂, hρ, hρne]
                rw [hc, sumFin_single]
              rw [hdeg1, if_neg h0, if_pos rfl]
              simp [altSign, i1]
            · have hi0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
              have hi1 : i.val ≠ 1 := fun hv => h1' (Fin.ext hv)
              have hdegi : degChar irred m₂ i g = 0 := by
                simp only [degChar]
                rw [← sumFin_zero r]
                apply sumFin_congr; intro ρ
                simp only [m₂, hi0, hi1, or_self, false_and, ite_false, Int.ofNat_zero, Int.zero_mul]
              rw [hdegi, if_neg h0, if_neg h1']; simp
        rw [hsplit, sumFin_add, sumFin_single, sumFin_single]
        omega
      rw [h1, h2]

-- Part 4: Concrete instantiation on SL_2(F_2) and X_tilde(s)(F_4)

private def drinfeldPtsF4 : Fin 6 → F4 × F4
  | ⟨0, _⟩ => (.w, .z1)
  | ⟨1, _⟩ => (.w2, .z1)
  | ⟨2, _⟩ => (.z1, .w)
  | ⟨3, _⟩ => (.z1, .w2)
  | ⟨4, _⟩ => (.w, .w2)
  | ⟨5, _⟩ => (.w2, .w)

private lemma part4 :
    (∀ i : Fin 6, IsSL2Fixed f4FrobRing (sl2F2Mat i)) ∧
    (∀ g : SL2Mat F4, IsSL2Fixed f4FrobRing g →
      ∃ i : Fin 6, sl2F2Mat i = g ∧ ∀ j : Fin 6, sl2F2Mat j = g → j = i) ∧
    (∀ i j : Fin 6, sl2F2Mat (sl2F2Group.mul i j) = sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)) ∧
    (∃ pts : Fin 6 → F4 × F4,
      (∀ i j, pts i = pts j → i = j) ∧
      (∀ i, OnDrinfeldCurve f4FrobRing (pts i)) ∧
      (∀ p, OnDrinfeldCurve f4FrobRing p → ∃ i, pts i = p)) ∧
    (∀ t : F4, IsCoxeterTorus f4FrobRing t ↔ (t = .z1 ∨ t = .w ∨ t = .w2)) ∧
    IsOrthonormal sl2F2Group sl2F2Irred ∧
    sumFin (fun ρ : Fin 3 => sl2F2Irred ρ sl2F2Group.one * sl2F2Irred ρ sl2F2Group.one) = 6 ∧
    (∀ g : Fin 6, degChar sl2F2Irred multX1 ⟨0, by decide⟩ g = sl2F2PermChar g) ∧
    innerZ sl2F2Group (lefschetzChar sl2F2Irred multX1) (lefschetzChar sl2F2Irred multX1) = 12 ∧
    innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsTriv) (lefschetzChar sl2F2Irred multXsTriv) = 12 ∧
    innerZ sl2F2Group (lefschetzChar sl2F2Irred multX1) (lefschetzChar sl2F2Irred multXsTriv) = 0 ∧
    innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multXsCusp) = 6 ∧
    innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multX1) = 0 ∧
    innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multXsTriv) = 0 ∧
    (∀ ρ : Fin 3, ∃ i : Fin 3, 0 < multX1 i ρ ∨ 0 < multXsTriv i ρ ∨ 0 < multXsCusp i ρ) := by
  refine ⟨by intro i; simp only [IsSL2Fixed, frobSub]; revert i; decide, ?_, ?_, ?_, ?_,
          by unfold IsOrthonormal; decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hidx : ∀ j : Fin 6, sl2F2Index (sl2F2Mat j) = j := by decide
    have hsurj : ∀ g : SL2Mat F4, IsSL2Fixed f4FrobRing g → sl2F2Mat (sl2F2Index g) = g := by
      rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd, hdet⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        first | rfl | (exfalso; revert ha hb hc hd hdet; decide)
    intro g hg
    refine ⟨sl2F2Index g, hsurj g hg, fun j hj => by rw [← hidx j, hj]⟩
  · intro i j
    have ha : (sl2F2Mat (sl2F2Group.mul i j)).a = (sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)).a := by
      revert i j; decide
    have hb : (sl2F2Mat (sl2F2Group.mul i j)).b = (sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)).b := by
      revert i j; decide
    have hc : (sl2F2Mat (sl2F2Group.mul i j)).c = (sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)).c := by
      revert i j; decide
    have hd : (sl2F2Mat (sl2F2Group.mul i j)).d = (sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)).d := by
      revert i j; decide
    cases h1 : sl2F2Mat (sl2F2Group.mul i j)
    cases h2 : sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)
    rw [h1, h2] at ha hb hc hd
    dsimp only at ha hb hc hd
    subst ha; subst hb; subst hc; subst hd; rfl
  · refine ⟨drinfeldPtsF4, by decide, by intro i; simp only [OnDrinfeldCurve, dlDet, frobSub]; revert i; decide, ?_⟩
    rintro ⟨x, y⟩ h
    simp only [OnDrinfeldCurve, dlDet, frobSub] at h
    cases x <;> cases y
    all_goals first
      | (exfalso; revert h; decide)
      | exact ⟨⟨0, by decide⟩, rfl⟩
      | exact ⟨⟨1, by decide⟩, rfl⟩
      | exact ⟨⟨2, by decide⟩, rfl⟩
      | exact ⟨⟨3, by decide⟩, rfl⟩
      | exact ⟨⟨4, by decide⟩, rfl⟩
      | exact ⟨⟨5, by decide⟩, rfl⟩
  · intro t; simp only [IsCoxeterTorus]; cases t <;> decide

end OMA_mo_479841

theorem OMA.solution : type_of% @OMA.S_mo_479841.main :=
  ⟨fun _ R => OMA_mo_479841.part1 R, OMA_mo_479841.part2, OMA_mo_479841.part3, OMA_mo_479841.part4⟩
