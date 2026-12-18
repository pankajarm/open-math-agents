import OMAStatements.S_mo_328197
import Mathlib.Tactic.Linarith

namespace OMA_mo_328197

open OMA.S_mo_328197

-- OrderedField helpers
private lemma of_add_zero (F : OrderedField) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma of_neg_add (F : OrderedField) (a : F.Carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private lemma of_mul_zero (F : OrderedField) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h
  rw [F.add_assoc, F.add_neg, of_add_zero] at h2
  exact h2

private lemma of_zero_mul (F : OrderedField) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, of_mul_zero]

private lemma of_mul_neg (F : OrderedField) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, of_mul_zero]
  have h2 := congrArg (fun z => F.add (F.neg (F.mul a b)) z) h
  rw [← F.add_assoc, of_neg_add, F.zero_add, of_add_zero] at h2
  exact h2

private lemma of_neg_mul (F : OrderedField) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, of_mul_neg, F.mul_comm]

private lemma of_neg_neg (F : OrderedField) (a : F.Carrier) : F.neg (F.neg a) = a := by
  have h := F.add_neg (F.neg a)
  have h2 := congrArg (fun z => F.add a z) h
  rw [← F.add_assoc, F.add_neg, F.zero_add, of_add_zero] at h2
  exact h2

private lemma of_zero_lt_one (F : OrderedField) : F.lt F.zero F.one := by
  rcases F.lt_trichotomy F.zero F.one with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · have hneg : F.lt F.zero (F.neg F.one) := by
      have := F.add_lt_add_left (F.neg F.one) F.one F.zero h
      rw [of_neg_add, of_add_zero] at this
      exact this
    have hmul := F.mul_pos (F.neg F.one) (F.neg F.one) hneg hneg
    rw [of_neg_mul, of_mul_neg, of_neg_neg, F.one_mul] at hmul
    exact hmul

private lemma ofNat_pos (F : OrderedField) (n : Nat) (hn : 0 < n) : F.lt F.zero (ofNat F n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [ofNat, F.zero_add]
      exact of_zero_lt_one F
    | succ m =>
      have h1 := ih (by omega)
      have h2 := F.add_lt_add_left (ofNat F (m + 1)) F.zero F.one (of_zero_lt_one F)
      rw [of_add_zero] at h2
      exact F.lt_trans _ _ _ h1 h2

private lemma ofInt_ne_zero (F : OrderedField) (z : Int) (hz : z ≠ 0) : ofInt F z ≠ F.zero := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hz
    | succ k =>
      intro h
      have hpos := ofNat_pos F (k + 1) (Nat.zero_lt_succ k)
      rw [show ofInt F (Int.ofNat (k + 1)) = ofNat F (k + 1) from rfl] at h
      rw [h] at hpos
      exact F.lt_irrefl _ hpos
  | negSucc n =>
    intro h
    have hpos := ofNat_pos F (n + 1) (by omega)
    have h0 : ofNat F (n + 1) = F.zero := by
      have := congrArg F.neg h
      dsimp only [ofInt] at this
      rw [of_neg_neg] at this
      have hneg0 : F.neg F.zero = F.zero := by
        have := F.add_neg F.zero; rw [F.zero_add] at this; exact this
      rw [hneg0] at this
      exact this
    rw [h0] at hpos
    exact F.lt_irrefl _ hpos

-- RatPair helpers
private lemma isIntRat_zero : IsIntRat ratZero := ⟨0, rfl⟩

private lemma isIntRat_ratAdd {p q : RatPair} (hp : IsIntRat p) (hq : IsIntRat q) :
    IsIntRat (ratAdd p q) := by
  rcases hp with ⟨kp, hkp⟩
  rcases hq with ⟨kq, hkq⟩
  refine ⟨kp + kq, ?_⟩
  dsimp only [ratAdd]
  rw [hkp, hkq, Int.natCast_mul]
  linarith [Int.add_mul kp kq ((p.den : Int) * (q.den : Int)),
            Int.mul_assoc kp (p.den : Int) (q.den : Int),
            Int.mul_assoc kq (q.den : Int) (p.den : Int),
            Int.mul_comm (q.den : Int) (p.den : Int)]

private lemma isIntRat_ratMulInt (c : Int) {q : RatPair} (hq : IsIntRat q) :
    IsIntRat (ratMulInt c q) := by
  rcases hq with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  dsimp only [ratMulInt]
  rw [hk, Int.mul_assoc]

private lemma isIntRat_of_ratAdd_left {p q : RatPair} (hpq : IsIntRat (ratAdd p q)) (hp : IsIntRat p) :
    IsIntRat q := by
  rcases hpq with ⟨k, hk⟩
  rcases hp with ⟨kp, hkp⟩
  dsimp only [ratAdd] at hk
  rw [hkp, Int.natCast_mul] at hk
  have hden : (p.den : Int) ≠ 0 := by have := p.den_pos; omega
  have h1 : q.num * (p.den : Int) = ((k - kp) * (q.den : Int)) * (p.den : Int) := by
    have : kp * (p.den : Int) * (q.den : Int) = (kp * (q.den : Int)) * (p.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (p.den : Int) (q.den : Int), ← Int.mul_assoc]
    have : k * ((p.den : Int) * (q.den : Int)) = (k * (q.den : Int)) * (p.den : Int) := by
      rw [Int.mul_comm (p.den : Int) (q.den : Int), ← Int.mul_assoc]
    have : (k - kp) * (q.den : Int) = k * (q.den : Int) - kp * (q.den : Int) := Int.sub_mul _ _ _
    have : (k * (q.den : Int) - kp * (q.den : Int)) * (p.den : Int) =
        k * (q.den : Int) * (p.den : Int) - kp * (q.den : Int) * (p.den : Int) := Int.sub_mul _ _ _
    linarith
  exact ⟨k - kp, Int.eq_of_mul_eq_mul_right hden h1⟩

private lemma isIntRat_of_ratAdd_right {p q : RatPair} (hpq : IsIntRat (ratAdd p q)) (hq : IsIntRat q) :
    IsIntRat p := by
  have hcomm : IsIntRat (ratAdd q p) := by
    rcases hpq with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp only [ratAdd] at hk ⊢
    rw [Int.add_comm, Int.natCast_mul, Int.mul_comm (q.den : Int) (p.den : Int), ← Int.natCast_mul]
    exact hk
  exact isIntRat_of_ratAdd_left hcomm hq

private lemma finSumRat_isInt_of_all {n : Nat} (f : Fin n → RatPair) (hf : ∀ i, IsIntRat (f i)) :
    IsIntRat (finSumRat f) := by
  induction n with
  | zero => exact isIntRat_zero
  | succ m ih =>
    exact isIntRat_ratAdd (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf ⟨m, Nat.lt_succ_self m⟩)

private lemma finSumRat_isInt_at {n : Nat} (f : Fin n → RatPair) (i0 : Fin n)
    (hother : ∀ j, j ≠ i0 → IsIntRat (f j)) (htot : IsIntRat (finSumRat f)) :
    IsIntRat (f i0) := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    by_cases hlast : i0 = ⟨m, Nat.lt_succ_self m⟩
    · subst hlast
      have hprev : IsIntRat (finSumRat (fun j : Fin m => f j.castSucc)) :=
        finSumRat_isInt_of_all _ (fun j => hother j.castSucc (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
      exact isIntRat_of_ratAdd_left htot hprev
    · have hi0 : i0.val < m := by
        have := i0.isLt
        have : i0.val ≠ m := fun h => hlast (Fin.ext h)
        omega
      have hlast_int : IsIntRat (f ⟨m, Nat.lt_succ_self m⟩) := hother _ (Ne.symm hlast)
      have hprev_int : IsIntRat (finSumRat (fun j : Fin m => f j.castSucc)) :=
        isIntRat_of_ratAdd_right htot hlast_int
      exact ih (fun j => f j.castSucc) ⟨i0.val, hi0⟩
        (fun j hj => hother j.castSucc (fun h => hj (Fin.ext (by simpa [Fin.ext_iff] using h)))) hprev_int

private lemma finSumRat_pair_isInt {n : Nat} (f : Fin n → RatPair) (i0 j0 : Fin n) (hij : i0 ≠ j0)
    (hother : ∀ k, k ≠ i0 → k ≠ j0 → IsIntRat (f k)) (hpair : IsIntRat (ratAdd (f i0) (f j0))) :
    IsIntRat (finSumRat f) := by
  -- Use rational value: sum of num/den as Int after clearing denominators
  -- Simpler: prove by induction on n
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    by_cases hi : i0 = last
    · subst hi
      have hj : j0.val < m := by
        have := j0.isLt; have : j0.val ≠ m := fun h => hij (Fin.ext h.symm); omega
      -- finSumRat f = ratAdd (finSumRat f') (f last)
      -- where f' has only j0 non-int, and ratAdd (f last) (f j0) is int
      -- Helper: if all terms except j0 are int, then ratAdd (finSumRat f') q is int iff ratAdd (f' j0) q is int
      have haux : ∀ (r : Nat) (g : Fin r → RatPair) (idx : Fin r) (q : RatPair),
          (∀ k, k ≠ idx → IsIntRat (g k)) → IsIntRat (ratAdd (g idx) q) →
          IsIntRat (ratAdd (finSumRat g) q) := by
        intro r
        induction r with
        | zero => intro _ idx; exact Fin.elim0 idx
        | succ r' ihr =>
          intro g idx q hoth hq
          by_cases hidx : idx = ⟨r', Nat.lt_succ_self r'⟩
          · subst hidx
            have hprev : IsIntRat (finSumRat (fun k : Fin r' => g k.castSucc)) :=
              finSumRat_isInt_of_all _ (fun k => hoth k.castSucc (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
            have hassoc : IsIntRat (ratAdd (finSumRat (fun k : Fin r' => g k.castSucc)) (ratAdd (g ⟨r', Nat.lt_succ_self r'⟩) q)) :=
              isIntRat_ratAdd hprev hq
            rcases hassoc with ⟨K, hK⟩
            refine ⟨K, ?_⟩
            dsimp only [finSumRat, ratAdd] at hK ⊢
            simp only [Int.natCast_mul] at hK ⊢
            linarith
          · have hidx' : idx.val < r' := by
              have := idx.isLt; have : idx.val ≠ r' := fun h => hidx (Fin.ext h); omega
            have hstep := ihr (fun k => g k.castSucc) ⟨idx.val, hidx'⟩ q
              (fun k hk => hoth k.castSucc (fun h => hk (Fin.ext (by simpa [Fin.ext_iff] using h)))) hq
            have hlast_g : IsIntRat (g ⟨r', Nat.lt_succ_self r'⟩) := hoth _ (Ne.symm hidx)
            have hcomb := isIntRat_ratAdd hstep hlast_g
            rcases hcomb with ⟨K, hK⟩
            refine ⟨K, ?_⟩
            dsimp only [finSumRat, ratAdd] at hK ⊢
            simp only [Int.natCast_mul] at hK ⊢
            linarith
      have hcomm : IsIntRat (ratAdd (f j0) (f last)) := by
        rcases hpair with ⟨K, hK⟩
        refine ⟨K, ?_⟩
        dsimp only [ratAdd] at hK ⊢
        simp only [Int.natCast_mul] at hK ⊢
        linarith
      exact haux m (fun k => f k.castSucc) ⟨j0.val, hj⟩ (f last)
        (fun k hk => hother k.castSucc
          (by intro h; have h1 := congrArg Fin.val h; have := k.isLt; dsimp [last] at h1; omega)
          (fun h => hk (Fin.ext (by simpa [Fin.ext_iff] using h)))) hcomm
    · by_cases hj : j0 = last
      · subst hj
        have hi' : i0.val < m := by
          have := i0.isLt; have : i0.val ≠ m := fun h => hi (Fin.ext h); omega
        have haux : ∀ (r : Nat) (g : Fin r → RatPair) (idx : Fin r) (q : RatPair),
            (∀ k, k ≠ idx → IsIntRat (g k)) → IsIntRat (ratAdd (g idx) q) →
            IsIntRat (ratAdd (finSumRat g) q) := by
          intro r
          induction r with
          | zero => intro _ idx; exact Fin.elim0 idx
          | succ r' ihr =>
            intro g idx q hoth hq
            by_cases hidx : idx = ⟨r', Nat.lt_succ_self r'⟩
            · subst hidx
              have hprev : IsIntRat (finSumRat (fun k : Fin r' => g k.castSucc)) :=
                finSumRat_isInt_of_all _ (fun k => hoth k.castSucc (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
              have hassoc := isIntRat_ratAdd hprev hq
              rcases hassoc with ⟨K, hK⟩
              refine ⟨K, ?_⟩
              dsimp only [finSumRat, ratAdd] at hK ⊢
              simp only [Int.natCast_mul] at hK ⊢
              linarith
            · have hidx' : idx.val < r' := by
                have := idx.isLt; have : idx.val ≠ r' := fun h => hidx (Fin.ext h); omega
              have hstep := ihr (fun k => g k.castSucc) ⟨idx.val, hidx'⟩ q
                (fun k hk => hoth k.castSucc (fun h => hk (Fin.ext (by simpa [Fin.ext_iff] using h)))) hq
              have hlast_g : IsIntRat (g ⟨r', Nat.lt_succ_self r'⟩) := hoth _ (Ne.symm hidx)
              have hcomb := isIntRat_ratAdd hstep hlast_g
              rcases hcomb with ⟨K, hK⟩
              refine ⟨K, ?_⟩
              dsimp only [finSumRat, ratAdd] at hK ⊢
              simp only [Int.natCast_mul] at hK ⊢
              linarith
        exact haux m (fun k => f k.castSucc) ⟨i0.val, hi'⟩ (f last)
          (fun k hk => hother k.castSucc (fun h => hk (Fin.ext (by simpa [Fin.ext_iff] using h)))
            (by intro h; have h1 := congrArg Fin.val h; have := k.isLt; dsimp [last] at h1; omega)) hpair
      · have hi' : i0.val < m := by
          have := i0.isLt; have : i0.val ≠ m := fun h => hi (Fin.ext h); omega
        have hj' : j0.val < m := by
          have := j0.isLt; have : j0.val ≠ m := fun h => hj (Fin.ext h); omega
        have hprev := ih (fun k => f k.castSucc) ⟨i0.val, hi'⟩ ⟨j0.val, hj'⟩
          (fun h => hij (Fin.ext (by simpa [Fin.ext_iff] using h)))
          (fun k hki hkj => hother k.castSucc (fun h => hki (Fin.ext (by simpa [Fin.ext_iff] using h)))
            (fun h => hkj (Fin.ext (by simpa [Fin.ext_iff] using h))))
          hpair
        exact isIntRat_ratAdd hprev (hother last (Ne.symm hi) (Ne.symm hj))

-- Part 1: Smoothness criterion
private lemma part1 (F : OrderedField) (D : HypertoricDatum4 F) :
    IsSmooth4 D ↔
      (∀ i, D.u i = 0 → D.lam i ≠ F.zero) ∧
      (∀ i, D.u i ≠ 0 → D.u i = 1 ∨ D.u i = -1) ∧
      (∀ i j, i ≠ j → D.u i ≠ 0 → D.u j ≠ 0 →
        ∀ x, ¬ (onHyperplane D i x ∧ onHyperplane D j x)) := by
  constructor
  · intro hsmooth
    have hcond1 : ∀ i, D.u i = 0 → D.lam i ≠ F.zero := by
      intro i hui hlam
      let S : Fin D.n → Prop := fun j => j = i
      have hreal : IsRealizable D S := by
        refine ⟨F.zero, fun j hj => ?_⟩
        dsimp only [S] at hj
        subst j
        dsimp only [onHyperplane]
        rw [hui, hlam, of_add_zero]
        exact of_zero_mul F F.zero
      let half : RatPair := ⟨1, 2, by omega⟩
      let t : Fin D.n → RatPair := fun j => if j = i then half else ratZero
      have hstab : InStabilizer D S t := by
        constructor
        · intro j hj; dsimp only [S] at hj; simp only [t, hj, ↓reduceIte]; exact isIntRat_zero
        · apply finSumRat_isInt_of_all
          intro j
          by_cases hji : j = i
          · subst hji; simp only [t, ↓reduceIte, hui]
            exact ⟨0, by dsimp [ratMulInt, half]⟩
          · simp only [t, hji, ↓reduceIte]
            exact isIntRat_ratMulInt _ isIntRat_zero
      have hint := hsmooth S hreal t hstab i
      simp only [t, ↓reduceIte] at hint
      rcases hint with ⟨k, hk⟩
      dsimp only [half] at hk
      omega
    have hcond2 : ∀ i, D.u i ≠ 0 → D.u i = 1 ∨ D.u i = -1 := by
      intro i hui
      by_contra hne
      have hd : 2 ≤ (D.u i).natAbs := by omega
      let S : Fin D.n → Prop := fun j => j = i
      have hreal : IsRealizable D S := by
        let x := F.mul (F.neg (D.lam i)) (F.inv (ofInt F (D.u i)))
        refine ⟨x, fun j hj => ?_⟩
        dsimp only [S] at hj
        subst j
        dsimp only [onHyperplane, x]
        rw [F.mul_comm (F.neg (D.lam i)), ← F.mul_assoc, F.mul_inv_cancel _ (ofInt_ne_zero F (D.u i) hui),
            F.one_mul, of_neg_add]
      let q : RatPair := ⟨1, (D.u i).natAbs, by omega⟩
      let t : Fin D.n → RatPair := fun j => if j = i then q else ratZero
      have hstab : InStabilizer D S t := by
        constructor
        · intro j hj; dsimp only [S] at hj; simp only [t, hj, ↓reduceIte]; exact isIntRat_zero
        · apply finSumRat_isInt_of_all
          intro j
          by_cases hji : j = i
          · subst hji; simp only [t, ↓reduceIte]
            by_cases hpos : 0 ≤ D.u j
            · refine ⟨1, ?_⟩; dsimp [ratMulInt, q]; omega
            · refine ⟨-1, ?_⟩; dsimp [ratMulInt, q]; omega
          · simp only [t, hji, ↓reduceIte]
            exact isIntRat_ratMulInt _ isIntRat_zero
      have hint := hsmooth S hreal t hstab i
      simp only [t, ↓reduceIte] at hint
      rcases hint with ⟨k, hk⟩
      dsimp only [q] at hk
      have h1 : k.natAbs * (D.u i).natAbs = 1 := by
        have h := congrArg Int.natAbs hk
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h
        exact h.symm
      have : (D.u i).natAbs ≤ 1 := by
        rcases hka : k.natAbs with _ | k'
        · rw [hka] at h1; simp at h1
        · rw [hka] at h1; nlinarith
      omega
    refine ⟨hcond1, hcond2, ?_⟩
    intro i j hij hui huj x ⟨hxi, hxj⟩
    let S : Fin D.n → Prop := fun k => k = i ∨ k = j
    have hreal : IsRealizable D S := ⟨x, fun k hk => hk.elim (fun h => h ▸ hxi) (fun h => h ▸ hxj)⟩
    let half : RatPair := ⟨1, 2, by omega⟩
    let t : Fin D.n → RatPair := fun k => if k = i ∨ k = j then half else ratZero
    have hstab : InStabilizer D S t := by
      constructor
      · intro k hk; dsimp only [S] at hk; simp only [t, hk, ↓reduceIte]; exact isIntRat_zero
      · apply finSumRat_pair_isInt _ i j hij
        · intro k hki hkj
          have hk : ¬ (k = i ∨ k = j) := fun h => h.elim hki hkj
          simp only [t, hk, ↓reduceIte]
          exact isIntRat_ratMulInt _ isIntRat_zero
        · simp only [t, true_or, or_true, ↓reduceIte]
          rcases hcond2 i hui with hi1 | hi1 <;> rcases hcond2 j huj with hj1 | hj1
          · exact ⟨1, by dsimp [ratAdd, ratMulInt, half]; rw [hi1, hj1]; rfl⟩
          · exact ⟨0, by dsimp [ratAdd, ratMulInt, half]; rw [hi1, hj1]; rfl⟩
          · exact ⟨0, by dsimp [ratAdd, ratMulInt, half]; rw [hi1, hj1]; rfl⟩
          · exact ⟨-1, by dsimp [ratAdd, ratMulInt, half]; rw [hi1, hj1]; rfl⟩
    have hint := hsmooth S hreal t hstab i
    simp only [t, true_or, ↓reduceIte] at hint
    rcases hint with ⟨k, hk⟩
    dsimp only [half] at hk
    omega
  · rintro ⟨h1, h2, h3⟩ S ⟨x, hx⟩ t ⟨ht_out, ht_sum⟩ i
    by_cases hSi : S i
    · have hui : D.u i ≠ 0 := by
        intro h0
        have hxi := hx i hSi
        dsimp only [onHyperplane] at hxi
        rw [h0, show ofInt F 0 = F.zero from rfl, of_zero_mul, F.zero_add] at hxi
        exact h1 i h0 hxi
      have hother : ∀ j, j ≠ i → IsIntRat (ratMulInt (D.u j) (t j)) := by
        intro j hji
        have hSj : ¬ S j := by
          intro hSj
          have huj : D.u j ≠ 0 := by
            intro h0
            have hxj := hx j hSj
            dsimp only [onHyperplane] at hxj
            rw [h0, show ofInt F 0 = F.zero from rfl, of_zero_mul, F.zero_add] at hxj
            exact h1 j h0 hxj
          exact h3 j i hji huj hui x ⟨hx j hSj, hx i hSi⟩
        exact isIntRat_ratMulInt (D.u j) (ht_out j hSj)
      have hui_int := finSumRat_isInt_at (fun j => ratMulInt (D.u j) (t j)) i hother ht_sum
      rcases h2 i hui with hu1 | hu1
      · rcases hui_int with ⟨k, hk⟩
        dsimp only [ratMulInt] at hk
        rw [hu1, Int.one_mul] at hk
        exact ⟨k, hk⟩
      · rcases hui_int with ⟨k, hk⟩
        dsimp only [ratMulInt] at hk
        rw [hu1] at hk
        exact ⟨-k, by rw [Int.neg_mul]; omega⟩
    · exact ht_out i hSi

-- Part 2: Reduction to m ≥ 1 strictly ordered points
private def insertSorted {α : Type} (lt : α → α → Prop) [DecidableRel lt] (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if lt a b then a :: b :: bs else b :: insertSorted lt a bs

private def sortList {α : Type} (lt : α → α → Prop) [DecidableRel lt] : List α → List α
  | [] => []
  | a :: as => insertSorted lt a (sortList lt as)

private lemma mem_insertSorted {α : Type} (lt : α → α → Prop) [DecidableRel lt] (a x : α) (l : List α) :
    x ∈ insertSorted lt a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    simp only [insertSorted]
    split_ifs
    · simp [or_left_comm]
    · simp only [List.mem_cons, ih]
      tauto

private lemma mem_sortList {α : Type} (lt : α → α → Prop) [DecidableRel lt] (x : α) (l : List α) :
    x ∈ sortList lt l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons a as ih => simp [sortList, mem_insertSorted, ih]

private lemma nodup_insertSorted {α : Type} (lt : α → α → Prop) [DecidableRel lt] (a : α) (l : List α)
    (ha : a ∉ l) (hl : l.Nodup) : (insertSorted lt a l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons b bs ih =>
    simp only [insertSorted]
    simp only [List.mem_cons, not_or] at ha
    rw [List.nodup_cons] at hl
    split_ifs
    · rw [List.nodup_cons]
      exact ⟨by simp [ha.1, ha.2], List.nodup_cons.mpr hl⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ih ha.2 hl.2⟩
      rw [mem_insertSorted]
      intro h; rcases h with rfl | h
      · exact ha.1 rfl
      · exact hl.1 h

private lemma nodup_sortList {α : Type} (lt : α → α → Prop) [DecidableRel lt] (l : List α)
    (hl : l.Nodup) : (sortList lt l).Nodup := by
  induction l with
  | nil => simp [sortList]
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    exact nodup_insertSorted lt a (sortList lt as) (by rw [mem_sortList]; exact hl.1) (ih hl.2)

private lemma finSumInt_eq_zero_of_all {n : Nat} (f : Fin n → Int) (hf : ∀ i, f i = 0) :
    finSumInt f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf ⟨m, Nat.lt_succ_self m⟩]
    rfl

private lemma part2 (F : OrderedField) (D : HypertoricDatum4 F) (hsmooth : IsSmooth4 D) :
    ∃ (m : Nat) (p : Fin m → F.Carrier) (toIdx : Fin m → Fin D.n),
      0 < m ∧
      (∀ j1 j2 : Fin m, j1.val < j2.val → F.lt (p j1) (p j2)) ∧
      (∀ j, D.u (toIdx j) ≠ 0) ∧
      (∀ j, onHyperplane D (toIdx j) (p j)) ∧
      (∀ j1 j2, toIdx j1 = toIdx j2 → j1 = j2) ∧
      (∀ i, D.u i ≠ 0 → ∃ j, toIdx j = i) := by
  obtain ⟨_, h2, h3⟩ := (part1 F D).mp hsmooth
  let pos : Fin D.n → F.Carrier := fun i => if D.u i = 1 then F.neg (D.lam i) else D.lam i
  have hpos_on : ∀ i, D.u i ≠ 0 → onHyperplane D i (pos i) := by
    intro i hui
    dsimp only [onHyperplane, pos]
    rcases h2 i hui with hu1 | hu1
    · simp only [hu1, ↓reduceIte]
      have h1 : ofInt F 1 = F.one := by simp [ofInt, ofNat, F.zero_add]
      rw [h1, F.one_mul, of_neg_add]
    · rw [hu1]
      simp only [show (-1 : Int) ≠ 1 by omega, ↓reduceIte]
      have hm1 : ofInt F (-1) = F.neg F.one := by
        change F.neg (F.add F.zero F.one) = F.neg F.one
        rw [F.zero_add]
      rw [hm1, of_neg_mul, F.one_mul, of_neg_add]
  have hpos_inj : ∀ i j, D.u i ≠ 0 → D.u j ≠ 0 → pos i = pos j → i = j := by
    intro i j hui huj heq
    by_contra hij
    exact h3 i j hij hui huj (pos i) ⟨hpos_on i hui, heq ▸ hpos_on j huj⟩
  let raw : List (Fin D.n) := (List.finRange D.n).filter (fun i => decide (D.u i ≠ 0))
  have hraw_nodup : raw.Nodup := (List.nodup_finRange D.n).filter _
  have hraw_mem : ∀ i : Fin D.n, i ∈ raw ↔ D.u i ≠ 0 := by
    intro i; simp [raw, List.mem_finRange]
  let ltIdx : Fin D.n → Fin D.n → Prop := fun i j => F.lt (pos i) (pos j)
  haveI : DecidableRel ltIdx := fun i j => F.decLt (pos i) (pos j)
  let sorted : List (Fin D.n) := sortList ltIdx raw
  have hsorted_mem : ∀ i : Fin D.n, i ∈ sorted ↔ D.u i ≠ 0 := by
    intro i; rw [mem_sortList, hraw_mem]
  have hsorted_nodup : sorted.Nodup := nodup_sortList ltIdx raw hraw_nodup
  have hsorted_pw : sorted.Pairwise ltIdx := by
    -- We need totality on elements of raw; prove directly on raw!
    have hpw_sub : ∀ l : List (Fin D.n), l.Nodup → (∀ i ∈ l, D.u i ≠ 0) → (sortList ltIdx l).Pairwise ltIdx := by
      intro l
      induction l with
      | nil => intro _ _; simp [sortList]
      | cons a as ih =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        have hih := ih hnd.2 (fun i hi => hmem i (List.mem_cons_of_mem _ hi))
        have ha_mem : a ∉ sortList ltIdx as := by rw [mem_sortList]; exact hnd.1
        have ha_u : D.u a ≠ 0 := hmem a List.mem_cons_self
        have has_u : ∀ i ∈ sortList ltIdx as, D.u i ≠ 0 := by
          intro i hi; rw [mem_sortList] at hi; exact hmem i (List.mem_cons_of_mem _ hi)
        -- Insertion preserves pairwise ltIdx when all elements have D.u ≠ 0
        have hins : ∀ (s : List (Fin D.n)), a ∉ s → (∀ i ∈ s, D.u i ≠ 0) → s.Pairwise ltIdx →
            (insertSorted ltIdx a s).Pairwise ltIdx := by
          intro s
          induction s with
          | nil => intro _ _ _; simp [insertSorted]
          | cons b bs ihs =>
            intro ha' hs_u hpw
            simp only [insertSorted]
            simp only [List.mem_cons, not_or] at ha'
            rw [List.pairwise_cons] at hpw
            split_ifs with hab
            · rw [List.pairwise_cons]
              refine ⟨?_, List.pairwise_cons.mpr hpw⟩
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hab
              · exact F.lt_trans _ _ _ hab (hpw.1 x hx)
            · rw [List.pairwise_cons]
              refine ⟨?_, ihs ha'.2 (fun i hi => hs_u i (List.mem_cons_of_mem _ hi)) hpw.2⟩
              intro x hx
              rw [mem_insertSorted] at hx
              rcases hx with hxa | hx
              · subst hxa
                rcases F.lt_trichotomy (pos x) (pos b) with hlt | heq | hgt
                · exact absurd hlt hab
                · exact absurd (hpos_inj x b ha_u (hs_u b List.mem_cons_self) heq) ha'.1
                · exact hgt
              · exact hpw.1 x hx
        exact hins (sortList ltIdx as) ha_mem has_u hih
    exact hpw_sub raw hraw_nodup (fun i hi => (hraw_mem i).mp hi)
  have hnonempty : 0 < sorted.length := by
    by_contra h0
    have hnil : sorted = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hall0 : ∀ i : Fin D.n, D.u i = 0 := by
      intro i
      by_contra hui
      have hmem := (hsorted_mem i).mpr hui
      rw [hnil] at hmem
      simp at hmem
    obtain ⟨v, hv⟩ := D.surj
    have hsum0 : finSumInt (fun i => D.u i * v i) = 0 :=
      finSumInt_eq_zero_of_all _ (fun i => by rw [hall0 i, Int.zero_mul])
    omega
  let m := sorted.length
  let toIdx : Fin m → Fin D.n := fun j => sorted[j.val]'j.isLt
  let p : Fin m → F.Carrier := fun j => pos (toIdx j)
  refine ⟨m, p, toIdx, hnonempty, ?_, ?_, ?_, ?_, ?_⟩
  · intro j1 j2 hlt
    exact List.pairwise_iff_getElem.mp hsorted_pw j1.val j2.val j1.isLt j2.isLt hlt
  · intro j
    exact (hsorted_mem (toIdx j)).mp (List.getElem_mem j.isLt)
  · intro j
    exact hpos_on (toIdx j) ((hsorted_mem (toIdx j)).mp (List.getElem_mem j.isLt))
  · intro j1 j2 heq
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : F.lt (pos (toIdx j1)) (pos (toIdx j2)) :=
        List.pairwise_iff_getElem.mp hsorted_pw j1.val j2.val j1.isLt j2.isLt hlt
      exact F.lt_irrefl _ (heq ▸ hlt')
    · have hlt' : F.lt (pos (toIdx j2)) (pos (toIdx j1)) :=
        List.pairwise_iff_getElem.mp hsorted_pw j2.val j1.val j2.isLt j1.isLt hgt
      exact F.lt_irrefl _ (heq ▸ hlt')
  · intro i hui
    have hmem := (hsorted_mem i).mpr hui
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, hk⟩, hget⟩

-- Part 3: Affinization isomorphism with ℂ² / ℤ_m
private def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => finSumNat (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

private lemma finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSumNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma finSumNat_const {n : Nat} (c : Nat) :
    finSumNat (fun _ : Fin n => c) = c * n := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    dsimp only [finSumNat]
    rw [ih, Nat.mul_succ]

private lemma finSumNat_single {n : Nat} (i0 : Fin n) (c : Nat) :
    finSumNat (fun i : Fin n => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    dsimp only [finSumNat]
    by_cases hlast : i0 = ⟨m, Nat.lt_succ_self m⟩
    · subst hlast
      have h0 : finSumNat (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then c else 0) = 0 := by
        have : (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then c else 0) = fun _ => 0 := by
          funext i; simp [Fin.ext_iff]; omega
        rw [this, finSumNat_const]; simp
      rw [h0]; simp
    · have hi0 : i0.val < m := by
        have := i0.isLt; have : i0.val ≠ m := fun h => hlast (Fin.ext h); omega
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i0 := Ne.symm hlast
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have heq : (fun i : Fin m => if i.castSucc = i0 then c else 0) =
          (fun i : Fin m => if i = ⟨i0.val, hi0⟩ then c else 0) := by
        funext i; simp [Fin.ext_iff]
      rw [heq, ih ⟨i0.val, hi0⟩]

private lemma finSumNat_diff {n : Nat} (a b : Fin n → Nat) (d : Int)
    (h : ∀ i, (a i : Int) - (b i : Int) = d) :
    (finSumNat a : Int) - (finSumNat b : Int) = d * (n : Int) := by
  induction n with
  | zero => simp [finSumNat]
  | succ m ih =>
    dsimp only [finSumNat]
    have hih := ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => h i.castSucc)
    have hlast := h ⟨m, Nat.lt_succ_self m⟩
    have hmul : d * ((m + 1 : Nat) : Int) = d * (m : Int) + d := by
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
    omega

private lemma momentStep_sum {m : Nat} {p q : Monomial m} (h : MomentStep p q) :
    finSumNat p.a = finSumNat q.a ∧ finSumNat p.b = finSumNat q.b := by
  rcases h with ⟨i, j, base, hpa, hpb, hqa, hqb⟩
  have ha : p.a = fun k => base.a k + if k = i then 1 else 0 := funext hpa
  have hb : p.b = fun k => base.b k + if k = i then 1 else 0 := funext hpb
  have ha' : q.a = fun k => base.a k + if k = j then 1 else 0 := funext hqa
  have hb' : q.b = fun k => base.b k + if k = j then 1 else 0 := funext hqb
  rw [ha, hb, ha', hb', finSumNat_add, finSumNat_add, finSumNat_add, finSumNat_add,
      finSumNat_single, finSumNat_single]
  exact ⟨rfl, rfl⟩

private lemma momentEq_sum {m : Nat} {p q : Monomial m} (h : MomentEq p q) :
    finSumNat p.a = finSumNat q.a ∧ finSumNat p.b = finSumNat q.b := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step hs => exact momentStep_sum hs
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

private lemma momentEq_transfer {m : Nat} (hm : 0 < m) (i : Fin m) (p : Monomial m)
    (c : Nat) (ha : c ≤ p.a i) (hb : c ≤ p.b i) :
    MomentEq p
      { a := fun k => (if k = ⟨0, hm⟩ then p.a k + c else p.a k) - (if k = i then c else 0)
        b := fun k => (if k = ⟨0, hm⟩ then p.b k + c else p.b k) - (if k = i then c else 0) } := by
  by_cases hi0 : i = ⟨0, hm⟩
  · subst hi0
    have heq : { a := fun k => (if k = ⟨0, hm⟩ then p.a k + c else p.a k) - (if k = ⟨0, hm⟩ then c else 0)
                 b := fun k => (if k = ⟨0, hm⟩ then p.b k + c else p.b k) - (if k = ⟨0, hm⟩ then c else 0) : Monomial m } = p := by
      cases p; simp only [Monomial.mk.injEq]; constructor <;> (funext k; split_ifs <;> omega)
    rw [heq]; exact MomentEq.refl p
  · induction c generalizing p with
    | zero =>
      have heq : { a := fun k => (if k = ⟨0, hm⟩ then p.a k + 0 else p.a k) - (if k = i then 0 else 0)
                   b := fun k => (if k = ⟨0, hm⟩ then p.b k + 0 else p.b k) - (if k = i then 0 else 0) : Monomial m } = p := by
        cases p; simp only [Monomial.mk.injEq]; constructor <;> (funext k; split_ifs <;> omega)
      rw [heq]; exact MomentEq.refl p
    | succ c' ih =>
      let p1 : Monomial m :=
        { a := fun k => if k = ⟨0, hm⟩ then p.a k + 1 else if k = i then p.a k - 1 else p.a k
          b := fun k => if k = ⟨0, hm⟩ then p.b k + 1 else if k = i then p.b k - 1 else p.b k }
      have hstep : MomentStep p p1 := by
        let base : Monomial m :=
          { a := fun k => if k = i then p.a k - 1 else p.a k
            b := fun k => if k = i then p.b k - 1 else p.b k }
        refine ⟨i, ⟨0, hm⟩, base, ?_, ?_, ?_, ?_⟩
        · intro k; dsimp only [base]; split_ifs with hk
          · subst hk; omega
          · omega
        · intro k; dsimp only [base]; split_ifs with hk
          · subst hk; omega
          · omega
        · intro k; dsimp only [base, p1]; split_ifs with h1 h2
          · exact absurd (h2.symm.trans h1) hi0
          · rfl
          · omega
          · omega
        · intro k; dsimp only [base, p1]; split_ifs with h1 h2
          · exact absurd (h2.symm.trans h1) hi0
          · rfl
          · omega
          · omega
      have ha1 : c' ≤ p1.a i := by dsimp only [p1]; simp only [hi0, ↓reduceIte]; omega
      have hb1 : c' ≤ p1.b i := by dsimp only [p1]; simp only [hi0, ↓reduceIte]; omega
      have hrest := ih p1 ha1 hb1
      have hfinal :
          { a := fun k => (if k = ⟨0, hm⟩ then p1.a k + c' else p1.a k) - (if k = i then c' else 0)
            b := fun k => (if k = ⟨0, hm⟩ then p1.b k + c' else p1.b k) - (if k = i then c' else 0) : Monomial m } =
          { a := fun k => (if k = ⟨0, hm⟩ then p.a k + (c' + 1) else p.a k) - (if k = i then c' + 1 else 0)
            b := fun k => (if k = ⟨0, hm⟩ then p.b k + (c' + 1) else p.b k) - (if k = i then c' + 1 else 0) } := by
        simp only [Monomial.mk.injEq]
        constructor <;> (funext k; dsimp only [p1]; split_ifs <;> omega)
      rw [hfinal] at hrest
      exact MomentEq.trans (MomentEq.step hstep) hrest

private lemma momentEq_collapse {m : Nat} (hm : 0 < m) (p : Monomial m) (baseA baseB : Nat)
    (hbase : ∀ i : Fin m, baseA ≤ p.a i ∧ baseB ≤ p.b i ∧ p.a i - baseA = p.b i - baseB) :
    MomentEq p
      { a := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => p.a i - baseA) + baseA else baseA
        b := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => p.b i - baseB) + baseB else baseB } := by
  -- Transfer excess from each index t = m-1, ..., 1 to 0 by induction on prefix length r ≤ m
  have hgen : ∀ (r : Nat) (hr : r ≤ m) (q : Monomial m),
      (∀ i : Fin m, baseA ≤ q.a i ∧ baseB ≤ q.b i ∧ q.a i - baseA = q.b i - baseB) →
      (∀ i : Fin m, r ≤ i.val → i ≠ ⟨0, hm⟩ → q.a i = baseA ∧ q.b i = baseB) →
      MomentEq q
        { a := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => q.a i - baseA) + baseA else baseA
          b := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => q.b i - baseB) + baseB else baseB } := by
    intro r
    induction r with
    | zero =>
      intro _ q hqb hrest
      have heq : q = { a := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => q.a i - baseA) + baseA else baseA
                       b := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => q.b i - baseB) + baseB else baseB } := by
        cases q with | mk qa qb =>
        simp only [Monomial.mk.injEq]
        have ha_s : finSumNat (fun i => qa i - baseA) = qa ⟨0, hm⟩ - baseA := by
          have : (fun i : Fin m => qa i - baseA) = fun i => if i = ⟨0, hm⟩ then qa ⟨0, hm⟩ - baseA else 0 := by
            funext i
            by_cases h0 : i = ⟨0, hm⟩
            · subst h0; simp
            · have h1 : qa i = baseA := (hrest i (Nat.zero_le _) h0).1; simp [h0, h1]
          rw [this, finSumNat_single]
        have hb_s : finSumNat (fun i => qb i - baseB) = qb ⟨0, hm⟩ - baseB := by
          have : (fun i : Fin m => qb i - baseB) = fun i => if i = ⟨0, hm⟩ then qb ⟨0, hm⟩ - baseB else 0 := by
            funext i
            by_cases h0 : i = ⟨0, hm⟩
            · subst h0; simp
            · have h2 : qb i = baseB := (hrest i (Nat.zero_le _) h0).2; simp [h0, h2]
          rw [this, finSumNat_single]
        constructor
        · funext k; by_cases h0 : k = ⟨0, hm⟩
          · subst h0; simp [ha_s]; have := (hqb ⟨0, hm⟩).1; dsimp only at this; omega
          · have h1 : qa k = baseA := (hrest k (Nat.zero_le _) h0).1
            simp [h0, h1]
        · funext k; by_cases h0 : k = ⟨0, hm⟩
          · subst h0; simp [hb_s]; have := (hqb ⟨0, hm⟩).2.1; dsimp only at this; omega
          · have h2 : qb k = baseB := (hrest k (Nat.zero_le _) h0).2
            simp [h0, h2]
      rw [← heq]; exact MomentEq.refl q
    | succ r' ih =>
      intro hr q hqb hrest
      let idx : Fin m := ⟨r', hr⟩
      let c := q.a idx - baseA
      have hc_b : q.b idx - baseB = c := (hqb idx).2.2.symm
      have htr := momentEq_transfer hm idx q c (by omega) (by omega)
      set q1 : Monomial m :=
        { a := fun k => (if k = ⟨0, hm⟩ then q.a k + c else q.a k) - (if k = idx then c else 0)
          b := fun k => (if k = ⟨0, hm⟩ then q.b k + c else q.b k) - (if k = idx then c else 0) }
      have hsum_eq := momentEq_sum htr
      have hq1_b : ∀ i : Fin m, baseA ≤ q1.a i ∧ baseB ≤ q1.b i ∧ q1.a i - baseA = q1.b i - baseB := by
        intro i
        have hi := hqb i
        have hidx := hqb idx
        dsimp only [q1, c]
        split_ifs with h1 h2 h3
        · subst h2; omega
        · omega
        · subst h3; omega
        · omega
      have hq1_rest : ∀ i : Fin m, r' ≤ i.val → i ≠ ⟨0, hm⟩ → q1.a i = baseA ∧ q1.b i = baseB := by
        intro i hi hi0
        dsimp only [q1]
        by_cases hidx : i = idx
        · subst hidx; simp only [hi0, ↓reduceIte]; have := hqb idx; omega
        · have hi' : r' + 1 ≤ i.val := by
            have : i.val ≠ r' := fun h => hidx (Fin.ext h); omega
          have := hrest i hi' hi0
          simp only [hi0, hidx, ↓reduceIte]; omega
      have hih := ih (Nat.le_of_succ_le hr) q1 hq1_b hq1_rest
      have hsumA : finSumNat (fun i => q1.a i - baseA) = finSumNat (fun i => q.a i - baseA) := by
        have h1 : finSumNat (fun i => q1.a i - baseA) + baseA * m = finSumNat q1.a := by
          rw [← finSumNat_const baseA, ← finSumNat_add]
          congr 1; funext i; have := (hq1_b i).1; omega
        have h2 : finSumNat (fun i => q.a i - baseA) + baseA * m = finSumNat q.a := by
          rw [← finSumNat_const baseA, ← finSumNat_add]
          congr 1; funext i; have := (hqb i).1; omega
        omega
      have hsumB : finSumNat (fun i => q1.b i - baseB) = finSumNat (fun i => q.b i - baseB) := by
        have h1 : finSumNat (fun i => q1.b i - baseB) + baseB * m = finSumNat q1.b := by
          rw [← finSumNat_const baseB, ← finSumNat_add]
          congr 1; funext i; have := (hq1_b i).2.1; omega
        have h2 : finSumNat (fun i => q.b i - baseB) + baseB * m = finSumNat q.b := by
          rw [← finSumNat_const baseB, ← finSumNat_add]
          congr 1; funext i; have := (hqb i).2.1; omega
        omega
      rw [hsumA, hsumB] at hih
      exact MomentEq.trans htr hih
  exact hgen m (Nat.le_refl m) p hbase (fun i hi => by have := i.isLt; omega)

private lemma monPow_genZ (m : Nat) (hm : 0 < m) (k : Nat) :
    monPow (genZ m hm) k =
      { a := fun i => if i = ⟨0, hm⟩ then k else 0
        b := fun i => if i = ⟨0, hm⟩ then k else 0 } := by
  induction k with
  | zero =>
    simp only [monPow, Monomial.mk.injEq]
    constructor <;> (funext i; simp)
  | succ r ih =>
    rw [monPow, ih]
    simp only [monMul, genZ, Monomial.mk.injEq]
    constructor <;> (funext i; split_ifs <;> omega)

private lemma part3 (m : Nat) (hm : 0 < m) :
    MomentEq (monMul (genX m) (genY m)) (monPow (genZ m hm) m) ∧
    ∃ (toK : {p : Monomial m // IsKInv p} → KleinianMonomial m)
      (fromK : KleinianMonomial m → {p : Monomial m // IsKInv p}),
      (∀ p q, MomentEq p.val q.val ↔ toK p = toK q) ∧
      (∀ p, MomentEq (fromK (toK p)).val p.val) ∧
      (∀ u, toK (fromK u) = u) ∧
      (∀ p q hpq, toK ⟨monMul p.val q.val, hpq⟩ = kleinianMul (toK p) (toK q)) := by
  have hXY : MomentEq (monMul (genX m) (genY m)) (monPow (genZ m hm) m) := by
    have hc := momentEq_collapse hm (monMul (genX m) (genY m)) 0 0 (fun _ => by simp [monMul, genX, genY])
    have heq : { a := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => (monMul (genX m) (genY m)).a i - 0) + 0 else 0
                 b := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => (monMul (genX m) (genY m)).b i - 0) + 0 else 0 : Monomial m } =
               monPow (genZ m hm) m := by
      rw [monPow_genZ]
      simp only [monMul, genX, genY, Nat.sub_zero, Nat.add_zero, Nat.zero_add, finSumNat_const, Nat.one_mul]
    rw [heq] at hc
    exact hc
  let toK : {p : Monomial m // IsKInv p} → KleinianMonomial m := fun ⟨p, hp⟩ =>
    { r := finSumNat p.a
      s := finSumNat p.b
      inv := by
        rcases hp with ⟨d, hd⟩
        exact ⟨d, finSumNat_diff p.a p.b d hd⟩ }
  let fromK : KleinianMonomial m → {p : Monomial m // IsKInv p} := fun u =>
    if hle : u.s ≤ u.r then
      let dNat := (u.r - u.s) / m
      ⟨{ a := fun i => (if i = ⟨0, hm⟩ then u.s else 0) + dNat
         b := fun i => if i = ⟨0, hm⟩ then u.s else 0 },
       ⟨(dNat : Int), fun i => by dsimp only; omega⟩⟩
    else
      let dNat := (u.s - u.r) / m
      ⟨{ a := fun i => if i = ⟨0, hm⟩ then u.r else 0
         b := fun i => (if i = ⟨0, hm⟩ then u.r else 0) + dNat },
       ⟨-(dNat : Int), fun i => by dsimp only; omega⟩⟩
  have hfrom_to : ∀ p : {p : Monomial m // IsKInv p}, MomentEq (fromK (toK p)).val p.val := by
    intro ⟨p, d, hd⟩
    have hdiff := finSumNat_diff p.a p.b d hd
    apply MomentEq.symm
    by_cases hd0 : 0 ≤ d
    · have hle : finSumNat p.b ≤ finSumNat p.a := by
        have : 0 ≤ d * (m : Int) := Int.mul_nonneg hd0 (by omega)
        omega
      have hc := momentEq_collapse hm p d.toNat 0 (fun i => by have := hd i; omega)
      have heq : { a := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => p.a i - d.toNat) + d.toNat else d.toNat
                   b := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => p.b i - 0) + 0 else 0 : Monomial m } =
                 (fromK (toK ⟨p, d, hd⟩)).val := by
        dsimp only [fromK, toK]
        simp only [hle, ↓reduceDIte, Monomial.mk.injEq]
        have hd_eq : (finSumNat p.a - finSumNat p.b) / m = d.toNat := by
          have h1 : ((d.toNat * m : Nat) : Int) = (finSumNat p.a : Int) - (finSumNat p.b : Int) := by
            rw [Int.natCast_mul, Int.toNat_of_nonneg hd0, ← hdiff]
          have : finSumNat p.a - finSumNat p.b = d.toNat * m := by omega
          rw [this, Nat.mul_div_cancel _ hm]
        have ha_eq : finSumNat (fun i => p.a i - d.toNat) = finSumNat p.b := by
          congr 1; funext i; have := hd i; omega
        rw [hd_eq, ha_eq]
        constructor <;> (funext k; split_ifs <;> simp)
      rw [heq] at hc
      exact hc
    · have hlt : ¬ (finSumNat p.b ≤ finSumNat p.a) := by
        have : d * (m : Int) < 0 := by nlinarith
        omega
      have hc := momentEq_collapse hm p 0 (-d).toNat (fun i => by have := hd i; omega)
      have heq : { a := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => p.a i - 0) + 0 else 0
                   b := fun k => if k = ⟨0, hm⟩ then finSumNat (fun i => p.b i - (-d).toNat) + (-d).toNat else (-d).toNat : Monomial m } =
                 (fromK (toK ⟨p, d, hd⟩)).val := by
        dsimp only [fromK, toK]
        simp only [hlt, ↓reduceDIte, Monomial.mk.injEq]
        have hd_eq : (finSumNat p.b - finSumNat p.a) / m = (-d).toNat := by
          have h1 : (((-d).toNat * m : Nat) : Int) = (finSumNat p.b : Int) - (finSumNat p.a : Int) := by
            rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.neg_mul, ← hdiff]; omega
          have : finSumNat p.b - finSumNat p.a = (-d).toNat * m := by omega
          rw [this, Nat.mul_div_cancel _ hm]
        have hb_eq : finSumNat (fun i => p.b i - (-d).toNat) = finSumNat p.a := by
          congr 1; funext i; have := hd i; omega
        rw [hd_eq, hb_eq]
        constructor <;> (funext k; split_ifs <;> simp)
      rw [heq] at hc
      exact hc
  refine ⟨hXY, toK, fromK, ?_, hfrom_to, ?_, ?_⟩
  · intro p q
    constructor
    · intro heq
      have hs := momentEq_sum heq
      dsimp only [toK]
      simp only [KleinianMonomial.mk.injEq]
      exact hs
    · intro hto
      have h1 := hfrom_to p
      have h2 := hfrom_to q
      rw [hto] at h1
      exact MomentEq.trans (MomentEq.symm h1) h2
  · intro ⟨r, s, d, hd⟩
    dsimp only [toK, fromK]
    split_ifs with hle
    · simp only [KleinianMonomial.mk.injEq, finSumNat_add, finSumNat_single, finSumNat_const]
      have hd0 : 0 ≤ d := by nlinarith
      have hdm : r - s = d.toNat * m := by
        have h1 : ((d.toNat * m : Nat) : Int) = (r : Int) - (s : Int) := by
          rw [Int.natCast_mul, Int.toNat_of_nonneg hd0, ← hd]
        omega
      have hdiv : (r - s) / m * m = r - s := by
        rw [hdm, Nat.mul_div_cancel _ hm]
      refine ⟨by omega, trivial⟩
    · simp only [KleinianMonomial.mk.injEq, finSumNat_add, finSumNat_single, finSumNat_const]
      have hd0 : 0 ≤ -d := by nlinarith
      have hdm : s - r = (-d).toNat * m := by
        have h1 : (((-d).toNat * m : Nat) : Int) = (s : Int) - (r : Int) := by
          rw [Int.natCast_mul, Int.toNat_of_nonneg hd0, Int.neg_mul, ← hd]; omega
        omega
      have hdiv : (s - r) / m * m = s - r := by
        rw [hdm, Nat.mul_div_cancel _ hm]
      refine ⟨trivial, by omega⟩
  · intro p q hpq
    dsimp only [toK, kleinianMul, monMul]
    simp only [finSumNat_add]

-- Part 4: Core bounded chambers & negative-definite A_{m-1} Cartan form
private lemma finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma finSumInt_single {n : Nat} (i0 : Fin n) (c : Int) :
    finSumInt (fun i : Fin n => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    dsimp only [finSumInt]
    by_cases hlast : i0 = ⟨m, Nat.lt_succ_self m⟩
    · subst hlast
      have h0 : finSumInt (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then c else 0) = 0 :=
        finSumInt_eq_zero_of_all _ (fun i => by simp [Fin.ext_iff]; omega)
      rw [h0]; simp
    · have hi0 : i0.val < m := by
        have := i0.isLt; have : i0.val ≠ m := fun h => hlast (Fin.ext h); omega
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i0 := Ne.symm hlast
      simp only [hne, ↓reduceIte, Int.add_zero]
      have heq : (fun i : Fin m => if i.castSucc = i0 then c else 0) =
          (fun i : Fin m => if i = ⟨i0.val, hi0⟩ then c else 0) := by
        funext i; simp [Fin.ext_iff]
      rw [heq, ih ⟨i0.val, hi0⟩]

private def cartanEntry (r : Nat) (k l : Fin r) : Int :=
  if k = l then -2 else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0

private lemma cartan_quad_formula (r : Nat) (v : Fin r → Int) :
    finSumInt (fun k => finSumInt (fun l => v k * cartanEntry r k l * v l)) =
      match r with
      | 0 => 0
      | m + 1 =>
        -(v ⟨0, Nat.zero_lt_succ m⟩ * v ⟨0, Nat.zero_lt_succ m⟩) -
        finSumInt (fun k : Fin m =>
          (v k.castSucc - v k.succ) * (v k.castSucc - v k.succ)) -
        v ⟨m, Nat.lt_succ_self m⟩ * v ⟨m, Nat.lt_succ_self m⟩ := by
  induction r with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only [finSumInt, cartanEntry]
      simp only [↓reduceIte]
      linarith
    | succ s =>
      let v' : Fin (s + 1) → Int := fun k => v k.castSucc
      have hih := ih v'
      let last : Fin (s + 2) := ⟨s + 1, Nat.lt_succ_self (s + 1)⟩
      let prev : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
      -- Expand outer finSumInt
      have houter : finSumInt (fun k : Fin (s + 2) => finSumInt (fun l : Fin (s + 2) => v k * cartanEntry (s + 2) k l * v l)) =
          finSumInt (fun k : Fin (s + 1) => finSumInt (fun l : Fin (s + 1) => v' k * cartanEntry (s + 1) k l * v' l)) +
          2 * (v prev.castSucc * v last) - 2 * (v last * v last) := by
        have hunfold : finSumInt (fun k : Fin (s + 2) => finSumInt (fun l : Fin (s + 2) => v k * cartanEntry (s + 2) k l * v l)) =
            finSumInt (fun k : Fin (s + 1) =>
              finSumInt (fun l : Fin (s + 1) => v k.castSucc * cartanEntry (s + 2) k.castSucc l.castSucc * v l.castSucc) +
              v k.castSucc * cartanEntry (s + 2) k.castSucc last * v last) +
            (finSumInt (fun l : Fin (s + 1) => v last * cartanEntry (s + 2) last l.castSucc * v l.castSucc) +
             v last * cartanEntry (s + 2) last last * v last) := rfl
        rw [hunfold]
        have h1 : finSumInt (fun k : Fin (s + 1) =>
            finSumInt (fun l : Fin (s + 1) => v k.castSucc * cartanEntry (s + 2) k.castSucc l.castSucc * v l.castSucc) +
            v k.castSucc * cartanEntry (s + 2) k.castSucc last * v last) =
            finSumInt (fun k : Fin (s + 1) =>
              finSumInt (fun l : Fin (s + 1) => v' k * cartanEntry (s + 1) k l * v' l)) +
            v prev.castSucc * v last := by
          rw [finSumInt_add]
          congr 1
          · congr 1; funext k; congr 1; funext l
            dsimp only [v', cartanEntry]; simp [Fin.ext_iff]
          · have hsingle : (fun k : Fin (s + 1) => v k.castSucc * cartanEntry (s + 2) k.castSucc last * v last) =
                (fun k : Fin (s + 1) => if k = prev then v prev.castSucc * v last else 0) := by
              funext k
              by_cases hkp : k = prev
              · subst hkp
                have hne : prev.castSucc ≠ last := by intro h; have := congrArg Fin.val h; dsimp [prev, last] at this; omega
                have hval : prev.castSucc.val + 1 = last.val := rfl
                simp only [cartanEntry, hne, hval, true_or, ↓reduceIte, Int.mul_one]
              · have hne : k.castSucc ≠ last := by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
                have hna : ¬ (k.castSucc.val + 1 = last.val ∨ last.val + 1 = k.castSucc.val) := by
                  have := k.isLt; have : k.val ≠ s := fun h => hkp (Fin.ext h); dsimp [last]; omega
                simp only [cartanEntry, hne, hna, hkp, ↓reduceIte, Int.mul_zero, Int.zero_mul]
            rw [hsingle, finSumInt_single]
        have h2 : finSumInt (fun l : Fin (s + 1) => v last * cartanEntry (s + 2) last l.castSucc * v l.castSucc) =
            v prev.castSucc * v last := by
          have hsingle : (fun l : Fin (s + 1) => v last * cartanEntry (s + 2) last l.castSucc * v l.castSucc) =
              (fun l : Fin (s + 1) => if l = prev then v prev.castSucc * v last else 0) := by
            funext l
            by_cases hlp : l = prev
            · subst hlp
              have hne : last ≠ prev.castSucc := by intro h; have := congrArg Fin.val h; dsimp [prev, last] at this; omega
              have hval : prev.castSucc.val + 1 = last.val := rfl
              simp only [cartanEntry, hne, hval, or_true, ↓reduceIte, Int.mul_one]
              exact Int.mul_comm _ _
            · have hne : last ≠ l.castSucc := by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
              have hna : ¬ (last.val + 1 = l.castSucc.val ∨ l.castSucc.val + 1 = last.val) := by
                have := l.isLt; have : l.val ≠ s := fun h => hlp (Fin.ext h); dsimp [last]; omega
              simp only [cartanEntry, hne, hna, hlp, ↓reduceIte, Int.mul_zero, Int.zero_mul]
          rw [hsingle, finSumInt_single]
        have h3 : v last * cartanEntry (s + 2) last last * v last = -(2 * (v last * v last)) := by
          simp [cartanEntry]; linarith
        rw [h1, h2, h3]
        linarith
      rw [houter, hih]
      dsimp only
      have h0 : v' ⟨0, Nat.zero_lt_succ s⟩ = v ⟨0, Nat.zero_lt_succ (s + 1)⟩ := rfl
      have hsum_eq : finSumInt (fun k : Fin (s + 1) => (v k.castSucc - v k.succ) * (v k.castSucc - v k.succ)) =
          finSumInt (fun k : Fin s => (v' k.castSucc - v' k.succ) * (v' k.castSucc - v' k.succ)) +
          (v prev.castSucc - v last) * (v prev.castSucc - v last) := rfl
      have hprev_eq : v' prev = v prev.castSucc := rfl
      rw [h0, hsum_eq, hprev_eq]
      nlinarith

private lemma part4 (F : OrderedField) (m : Nat) (p : Fin m → F.Carrier)
    (hinc : ∀ j1 j2 : Fin m, j1.val < j2.val → F.lt (p j1) (p j2)) :
    (∀ k l : Fin (m - 1),
      coreInter m p k l =
        if k = l then -2
        else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1
        else 0) ∧
    (∀ v : Fin (m - 1) → Int,
      (∃ k, v k ≠ 0) →
      finSumInt (fun k => finSumInt (fun l => v k * coreInter m p k l * v l)) < 0) := by
  have hpinj : ∀ a b : Fin m, p a = p b → a = b := by
    intro a b hab
    by_contra hne
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact F.lt_irrefl _ (hab ▸ hinc a b hlt)
    · exact F.lt_irrefl _ (hab ▸ hinc b a hgt)
  have hcore : ∀ k l : Fin (m - 1), coreInter m p k l = cartanEntry (m - 1) k l := by
    intro k l
    dsimp only [coreInter, cartanEntry]
    by_cases hkl : k = l
    · simp only [hkl, ↓reduceIte]
    · simp only [hkl, ↓reduceIte]
      have hiff : (p ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ = p ⟨l.val + 1, Nat.add_lt_of_lt_sub l.isLt⟩ ∨
          p ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = p ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.sub_le m 1)⟩) ↔
          (k.val + 1 = l.val ∨ l.val + 1 = k.val) := by
        constructor
        · rintro (h | h)
          · exact Or.inr (congrArg Fin.val (hpinj _ _ h)).symm
          · exact Or.inl (congrArg Fin.val (hpinj _ _ h))
        · rintro (h | h)
          · exact Or.inr (congrArg p (Fin.ext h))
          · exact Or.inl (congrArg p (Fin.ext h.symm))
      by_cases h2 : k.val + 1 = l.val ∨ l.val + 1 = k.val
      · have h1 := hiff.mpr h2
        simp only [h1, h2, ↓reduceIte]
      · have h1 : ¬ (p ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ = p ⟨l.val + 1, Nat.add_lt_of_lt_sub l.isLt⟩ ∨
            p ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = p ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.sub_le m 1)⟩) :=
          fun h => h2 (hiff.mp h)
        simp only [h1, h2, ↓reduceIte]
  refine ⟨hcore, ?_⟩
  have hneg_def : ∀ (r : Nat) (v : Fin r → Int), (∃ k, v k ≠ 0) →
      finSumInt (fun k => finSumInt (fun l => v k * cartanEntry r k l * v l)) < 0 := by
    intro r v ⟨k0, hk0⟩
    rw [cartan_quad_formula]
    cases r with
    | zero => exact Fin.elim0 k0
    | succ s =>
      have hsq_sum_nonneg : ∀ (n : Nat) (f : Fin n → Int), 0 ≤ finSumInt (fun i => f i * f i) := by
        intro n
        induction n with
        | zero => intro _; exact le_refl 0
        | succ t iht =>
          intro f; dsimp only [finSumInt]
          have := iht (fun i => f i.castSucc)
          nlinarith [sq_nonneg (f ⟨t, Nat.lt_succ_self t⟩)]
      have hdiff_nn := hsq_sum_nonneg s (fun k : Fin s => v k.castSucc - v k.succ)
      by_contra hge
      dsimp only at hge
      have h0 : v ⟨0, Nat.zero_lt_succ s⟩ = 0 := by nlinarith
      have hdiff0 : finSumInt (fun k : Fin s => (v k.castSucc - v k.succ) * (v k.castSucc - v k.succ)) = 0 := by
        nlinarith
      have hall_diff0 : ∀ (n : Nat) (f : Fin n → Int),
          finSumInt (fun i => f i * f i) = 0 → ∀ i, f i = 0 := by
        intro n
        induction n with
        | zero => intro _ _ i; exact Fin.elim0 i
        | succ t iht =>
          intro f hf i
          dsimp only [finSumInt] at hf
          have hprev_nn := hsq_sum_nonneg t (fun j => f j.castSucc)
          have hlast0 : f ⟨t, Nat.lt_succ_self t⟩ = 0 := by nlinarith
          have hprev0 : finSumInt (fun j : Fin t => f j.castSucc * f j.castSucc) = 0 := by nlinarith
          by_cases hil : i = ⟨t, Nat.lt_succ_self t⟩
          · subst hil; exact hlast0
          · have hi : i.val < t := by
              have := i.isLt; have : i.val ≠ t := fun h => hil (Fin.ext h); omega
            exact iht (fun j => f j.castSucc) hprev0 ⟨i.val, hi⟩
      have hstep0 := hall_diff0 s (fun k : Fin s => v k.castSucc - v k.succ) hdiff0
      have hall0 : ∀ j : Nat, (hj : j < s + 1) → v ⟨j, hj⟩ = 0 := by
        intro j
        induction j with
        | zero => intro _; exact h0
        | succ t iht =>
          intro ht
          have h1 := iht (by omega)
          have h2 : v ⟨t, by omega⟩ - v ⟨t + 1, ht⟩ = 0 := hstep0 ⟨t, by omega⟩
          omega
      exact hk0 (hall0 k0.val k0.isLt)
  intro v hv
  have hrew : finSumInt (fun k => finSumInt (fun l => v k * coreInter m p k l * v l)) =
      finSumInt (fun k => finSumInt (fun l => v k * cartanEntry (m - 1) k l * v l)) := by
    congr 1; funext k; congr 1; funext l; rw [hcore]
  rw [hrew]
  exact hneg_def (m - 1) v hv

end OMA_mo_328197

theorem OMA.solution : type_of% @OMA.S_mo_328197.main := by
  exact ⟨OMA_mo_328197.part1, OMA_mo_328197.part2, OMA_mo_328197.part3, OMA_mo_328197.part4⟩
