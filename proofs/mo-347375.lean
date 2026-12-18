import OMAStatements.S_mo_347375

namespace OMA.P_mo_347375

open OMA.S_mo_347375

/-! ### 1. Basic `AbGrp` and `QVec` helpers -/

private lemma ab_add_zero (A : AbGrp) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGrp) (x : A.carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_cancel (A : AbGrp) {x y z : A.carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private lemma ab_neg_neg (A : AbGrp) (x : A.carrier) : A.neg (A.neg x) = x := by
  apply ab_add_left_cancel A (x := A.neg x)
  rw [ab_add_right_neg, A.add_left_neg]

private lemma ab_neg_add (A : AbGrp) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_add_left_cancel A (x := A.add x y)
  rw [ab_add_right_neg, A.add_assoc, ← A.add_assoc y (A.neg x), A.add_comm y (A.neg x),
      A.add_assoc (A.neg x) y (A.neg y), ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private lemma ab_sub_eq_zero_iff (A : AbGrp) (x y : A.carrier) :
    A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => A.add t y) h
    rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
    exact h1
  · intro h; subst h; exact ab_add_right_neg A x

private lemma hom_zero {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  apply ab_add_left_cancel B (x := f A.zero)
  rw [ab_add_zero, ← h]

private lemma hom_neg {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.carrier) :
    f (A.neg x) = B.neg (f x) := by
  apply ab_add_left_cancel B (x := f x)
  rw [ab_add_right_neg, ← hf, ab_add_right_neg, hom_zero f hf]

private lemma hom_nsmul {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (n : Nat) (x : A.carrier) :
    f (nsmul A.zero A.add n x) = nsmul B.zero B.add n (f x) := by
  induction n with
  | zero => exact hom_zero f hf
  | succ n ih => simp only [nsmul]; rw [hf, ih]

private lemma nsmul_zero (A : AbGrp) (n : Nat) : nsmul A.zero A.add n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsmul, ih, A.zero_add]

private lemma nsmul_add (A : AbGrp) (n : Nat) (x y : A.carrier) :
    nsmul A.zero A.add n (A.add x y) = A.add (nsmul A.zero A.add n x) (nsmul A.zero A.add n y) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
      simp only [nsmul, ih]
      rw [A.add_assoc, ← A.add_assoc (nsmul A.zero A.add n y) x y,
          A.add_comm (nsmul A.zero A.add n y) x, A.add_assoc, ← A.add_assoc]

private lemma divPos_zero (V : QVec) (m : Nat) (hm : 0 < m) : V.divPos m hm V.zero = V.zero := by
  have h := V.divPos_nsmul m hm V.zero
  rw [nsmul_zero V.toAbGrp m] at h
  exact h

private lemma divPos_add (V : QVec) (m : Nat) (hm : 0 < m) (x y : V.carrier) :
    V.divPos m hm (V.add x y) = V.add (V.divPos m hm x) (V.divPos m hm y) := by
  have h : V.add x y = nsmul V.zero V.add m (V.add (V.divPos m hm x) (V.divPos m hm y)) := by
    rw [nsmul_add V.toAbGrp, V.nsmul_divPos, V.nsmul_divPos]
  rw [h, V.divPos_nsmul]

private lemma divPos_hom {V W : QVec} (f : V.carrier → W.carrier)
    (hf : ∀ x y, f (V.add x y) = W.add (f x) (f y))
    (m : Nat) (hm : 0 < m) (x : V.carrier) :
    f (V.divPos m hm x) = W.divPos m hm (f x) := by
  have h : f x = nsmul W.zero W.add m (f (V.divPos m hm x)) := by
    rw [← hom_nsmul (A := V.toAbGrp) (B := W.toAbGrp) f hf m, V.nsmul_divPos]
  rw [h, W.divPos_nsmul]

/-! ### 2. `finSum` helpers and bijection reindexing -/

private lemma finSum_congr (A : AbGrp) {n : Nat} (f g : Fin n → A.carrier)
    (h : ∀ i, f i = g i) : finSum A f = finSum A g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih _ _ (fun i => h _), h]

private lemma finSum_zero (A : AbGrp) (n : Nat) : finSum A (fun _ : Fin n => A.zero) = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, A.zero_add]

private lemma finSum_const (A : AbGrp) (n : Nat) (x : A.carrier) :
    finSum A (fun _ : Fin n => x) = nsmul A.zero A.add n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, nsmul, ih]

private lemma finSum_add (A : AbGrp) {n : Nat} (f g : Fin n → A.carrier) :
    finSum A (fun i => A.add (f i) (g i)) = A.add (finSum A f) (finSum A g) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
      simp only [finSum, ih]
      rw [A.add_assoc, ← A.add_assoc (finSum A (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
          A.add_comm (finSum A (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
          A.add_assoc, ← A.add_assoc]

private lemma finSum_hom {A B : AbGrp} (h : A.carrier → B.carrier)
    (hh : ∀ x y, h (A.add x y) = B.add (h x) (h y)) {n : Nat} (f : Fin n → A.carrier) :
    h (finSum A f) = finSum B (fun i => h (f i)) := by
  induction n with
  | zero => exact hom_zero h hh
  | succ n ih => simp only [finSum]; rw [hh, ih]

private lemma finSum_update (A : AbGrp) {n : Nat} (f : Fin n → A.carrier)
    (t : Fin n) (v : A.carrier) :
    finSum A (fun i => if i = t then v else f i) =
      A.add (finSum A f) (A.add v (A.neg (f t))) := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
      simp only [finSum]
      by_cases ht : t = ⟨n, Nat.lt_succ_self n⟩
      · subst ht
        have h1 : finSum A (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else f i.castSucc) =
            finSum A (fun i : Fin n => f i.castSucc) := by
          apply finSum_congr; intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [Fin.castSucc] at this; omega
          simp [hne]
        rw [h1]
        simp only [↓reduceIte]
        rw [A.add_assoc, ← A.add_assoc (f ⟨n, Nat.lt_succ_self n⟩) v,
            A.add_comm (f ⟨n, Nat.lt_succ_self n⟩) v, A.add_assoc v, ab_add_right_neg, ab_add_zero]
      · have htlt : t.val < n := by
          have := t.isLt
          have hne : t.val ≠ n := fun h => ht (Fin.ext h)
          omega
        let t' : Fin n := ⟨t.val, htlt⟩
        have hne' : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ t := fun h => ht h.symm
        simp only [hne', ↓reduceIte]
        have h1 : finSum A (fun i : Fin n => if i.castSucc = t then v else f i.castSucc) =
            finSum A (fun i : Fin n => if i = t' then v else f i.castSucc) := by
          apply finSum_congr; intro i
          have hiff : i.castSucc = t ↔ i = t' := by
            constructor
            · intro h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
            · intro h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          simp [hiff]
        rw [h1, ih (fun i => f i.castSucc) t']
        have hft : f t'.castSucc = f t := congrArg f (Fin.ext rfl)
        rw [hft, A.add_assoc, A.add_comm (A.add v (A.neg (f t))), ← A.add_assoc]

private lemma finSum_swap (A : AbGrp) {n : Nat} (f : Fin n → A.carrier) (a b : Fin n) :
    finSum A (fun i => if i = a then f b else if i = b then f a else f i) = finSum A f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_congr; intro i
    by_cases h : i = a <;> simp [h]
  · let g : Fin n → A.carrier := fun i => if i = b then f a else f i
    have h1 : (fun i => if i = a then f b else if i = b then f a else f i) =
        (fun i => if i = a then f b else g i) := rfl
    rw [h1, finSum_update A g a (f b)]
    have hga : g a = f a := by simp [g, hab]
    rw [hga, finSum_update A f b (f a)]
    rw [A.add_assoc, A.add_assoc, ← A.add_assoc (A.neg (f b)) (f b), A.add_left_neg,
        A.zero_add, ab_add_right_neg, ab_add_zero]

private lemma finSum_bij (A : AbGrp) {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → A.carrier) :
    finSum A (fun i => f (σ i)) = finSum A f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let a : Fin (n + 1) := τ last
      let σ' : Fin (n + 1) → Fin (n + 1) := fun i =>
        if i = a then σ last else if i = last then σ a else σ i
      have hswap : finSum A (fun i => f (σ' i)) = finSum A (fun i => f (σ i)) := by
        have h1 : (fun i => f (σ' i)) =
            (fun i => if i = a then f (σ last) else if i = last then f (σ a) else f (σ i)) := by
          funext i; by_cases h1 : i = a <;> by_cases h2 : i = last <;> simp [σ', h1, h2]
          by_cases h3 : last = a <;> simp [h3]
        rw [h1]
        exact finSum_swap A (fun i => f (σ i)) a last
      rw [← hswap]
      have hσ'_last : σ' last = last := by
        by_cases hal : a = last
        · have h1 := congrArg σ hal; rw [hστ] at h1; simp [σ', hal]; exact h1.symm
        · simp [σ', Ne.symm hal, a, hστ]
      let τ' : Fin (n + 1) → Fin (n + 1) := fun j =>
        if τ j = a then last else if τ j = last then a else τ j
      have hσ'τ' : ∀ j, σ' (τ' j) = j := by
        intro j
        by_cases h1 : τ j = a
        · simp [τ', h1, hσ'_last]
          have := congrArg σ h1; rw [hστ] at this; rw [this, hστ]
        · by_cases h2 : τ j = last
          · simp [τ', h1, h2, σ']
            have := congrArg σ h2; rw [hστ] at this; exact this.symm
          · simp [τ', h1, h2, σ', hστ]
      have hτ'σ' : ∀ i, τ' (σ' i) = i := by
        intro i
        by_cases h1 : i = a
        · subst h1
          by_cases h2 : a = last
          · simp [σ', τ', h2, hτσ]
          · simp [σ', τ', h2, hτσ]
        · by_cases h2 : i = last
          · subst h2
            simp [σ', τ', h1, hτσ]
          · simp [σ', τ', h1, h2, hτσ]
      have hσ'_lt : ∀ i : Fin n, (σ' i.castSucc).val < n := by
        intro i
        have hne : σ' i.castSucc ≠ last := fun h => by
          have := congrArg τ' h
          rw [hτ'σ', ← hσ'_last, hτ'σ'] at this
          have := congrArg Fin.val this; dsimp [Fin.castSucc, last] at this; omega
        have := (σ' i.castSucc).isLt
        have hne' : (σ' i.castSucc).val ≠ n := fun h => hne (Fin.ext h)
        omega
      have hτ'_lt : ∀ j : Fin n, (τ' j.castSucc).val < n := by
        intro j
        have hne : τ' j.castSucc ≠ last := fun h => by
          have := congrArg σ' h
          rw [hσ'τ', hσ'_last] at this
          have := congrArg Fin.val this; dsimp [Fin.castSucc, last] at this; omega
        have := (τ' j.castSucc).isLt
        have hne' : (τ' j.castSucc).val ≠ n := fun h => hne (Fin.ext h)
        omega
      let σ0 : Fin n → Fin n := fun i => ⟨(σ' i.castSucc).val, hσ'_lt i⟩
      let τ0 : Fin n → Fin n := fun j => ⟨(τ' j.castSucc).val, hτ'_lt j⟩
      have hσ0τ0 : ∀ j, σ0 (τ0 j) = j := fun j => Fin.ext (by
        change (σ' (τ' j.castSucc)).val = j.val; rw [hσ'τ']; rfl)
      have hτ0σ0 : ∀ i, τ0 (σ0 i) = i := fun i => Fin.ext (by
        change (τ' (σ' i.castSucc)).val = i.val; rw [hτ'σ']; rfl)
      simp only [finSum]
      have hlast_eq : f (σ' last) = f last := congrArg f hσ'_last
      rw [hlast_eq]
      congr 1
      have hcast : (fun i : Fin n => f (σ' i.castSucc)) = (fun i : Fin n => f (σ0 i).castSucc) := by
        funext i; exact congrArg f (Fin.ext rfl)
      rw [hcast]
      exact ih σ0 τ0 hσ0τ0 hτ0σ0 (fun i => f i.castSucc)

/-! ### 3. Part 1: Reynolds operator and Global Quotient Invariance -/

private lemma reynolds_inv {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier) :
    IsInvariant G V.toAbGrp α (reynolds G V α x) := by
  intro h
  simp only [reynolds]
  rw [divPos_hom (V := V) (W := V) (α.act h) (α.act_add h) m G.pos]
  congr 1
  rw [finSum_hom (A := V.toAbGrp) (B := V.toAbGrp) (α.act h) (α.act_add h)]
  have h1 : (fun g => α.act h (α.act g x)) = (fun g => α.act (G.mul h g) x) := by
    funext g; exact (α.act_mul h g x).symm
  rw [h1]
  exact finSum_bij V.toAbGrp (fun g => G.mul h g) (fun g => G.mul (G.inv h) g)
    (fun g => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
    (fun g => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    (fun g => α.act g x)

private lemma reynolds_of_inv {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier) (hx : IsInvariant G V.toAbGrp α x) :
    reynolds G V α x = x := by
  simp only [reynolds]
  rw [finSum_congr V.toAbGrp _ (fun _ => x) hx, finSum_const, V.divPos_nsmul]

private lemma reynolds_idem {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier) :
    reynolds G V α (reynolds G V α x) = reynolds G V α x :=
  reynolds_of_inv G V α _ (reynolds_inv G V α x)

private lemma d_reynolds {m : Nat} (G : FinGroup m) (C : GQCochain G) (i : Nat)
    (x : (C.obj i).carrier) :
    C.d i (reynolds G (C.obj i) (C.action i) x) =
      reynolds G (C.obj (i + 1)) (C.action (i + 1)) (C.d i x) := by
  simp only [reynolds]
  rw [divPos_hom (V := C.obj i) (W := C.obj (i + 1)) (C.d i) (C.d_add i) m G.pos]
  congr 1
  rw [finSum_hom (A := (C.obj i).toAbGrp) (B := (C.obj (i + 1)).toAbGrp) (C.d i) (C.d_add i)]
  exact finSum_congr (C.obj (i + 1)).toAbGrp _ _ (fun g => C.d_equiv i g x)

private lemma cohomRel_refl (C : AbCochain) (i : Nat) (x : Cocycle C i) :
    CohomRel C i x x := by
  cases i with
  | zero => exact ab_add_right_neg (C.obj 0) x.1
  | succ k =>
      exact ⟨(C.obj k).zero, by
        rw [hom_zero (A := C.obj k) (B := C.obj (k + 1)) (C.d k) (C.d_add k), ab_add_right_neg]⟩

private lemma cohomRel_symm (C : AbCochain) (i : Nat) {x y : Cocycle C i}
    (h : CohomRel C i x y) : CohomRel C i y x := by
  have hneg : (C.obj i).add y.1 ((C.obj i).neg x.1) =
      (C.obj i).neg ((C.obj i).add x.1 ((C.obj i).neg y.1)) := by
    rw [ab_neg_add, ab_neg_neg, (C.obj i).add_comm]
  cases i with
  | zero =>
      change (C.obj 0).add y.1 ((C.obj 0).neg x.1) = (C.obj 0).zero
      rw [hneg, h, ab_neg_zero]
  | succ k =>
      rcases h with ⟨b, hb⟩
      exact ⟨(C.obj k).neg b, by
        rw [hom_neg (A := C.obj k) (B := C.obj (k + 1)) (C.d k) (C.d_add k), hb, ← hneg]⟩

private lemma cohomRel_trans (C : AbCochain) (i : Nat) {x y z : Cocycle C i}
    (h1 : CohomRel C i x y) (h2 : CohomRel C i y z) : CohomRel C i x z := by
  have hsum : (C.obj i).add x.1 ((C.obj i).neg z.1) =
      (C.obj i).add ((C.obj i).add x.1 ((C.obj i).neg y.1))
        ((C.obj i).add y.1 ((C.obj i).neg z.1)) := by
    rw [(C.obj i).add_assoc, ← (C.obj i).add_assoc ((C.obj i).neg y.1) y.1,
        (C.obj i).add_left_neg, (C.obj i).zero_add]
  cases i with
  | zero =>
      change (C.obj 0).add x.1 ((C.obj 0).neg z.1) = (C.obj 0).zero
      rw [hsum, h1, h2, (C.obj 0).zero_add]
  | succ k =>
      rcases h1 with ⟨b1, hb1⟩
      rcases h2 with ⟨b2, hb2⟩
      exact ⟨(C.obj k).add b1 b2, by rw [C.d_add, hb1, hb2, ← hsum]⟩

private lemma cohomMk_eq_iff (C : AbCochain) (i : Nat) (x y : Cocycle C i) :
    cohomMk C i x = cohomMk C i y ↔ CohomRel C i x y := by
  constructor
  · intro h
    let P : Cohom C i → Prop :=
      Quot.lift (fun z => CohomRel C i x z)
        (fun a b hab => propext ⟨fun hxa => cohomRel_trans C i hxa hab,
          fun hxb => cohomRel_trans C i hxb (cohomRel_symm C i hab)⟩)
    have hP : P (cohomMk C i x) = P (cohomMk C i y) := congrArg P h
    exact hP.mp (cohomRel_refl C i x)
  · exact Quot.sound

private lemma inclCohom_bijective {m : Nat} (G : FinGroup m) (C : GQCochain G) (i : Nat) :
    IsBijective (inclCohom C.toGAbCochain i) := by
  constructor
  · -- Injective
    intro c1 c2 h
    refine Quot.inductionOn c1 (fun x h => Quot.inductionOn c2 (fun y h => ?_) h) h
    have hmk : cohomMk C.toGAbCochain.toAbCochain i ⟨x.1.1, congrArg Subtype.val x.2⟩ =
        cohomMk C.toGAbCochain.toAbCochain i ⟨y.1.1, congrArg Subtype.val y.2⟩ :=
      congrArg Subtype.val h
    have hrel := (cohomMk_eq_iff C.toGAbCochain.toAbCochain i _ _).mp hmk
    apply Quot.sound
    cases i with
    | zero => exact Subtype.ext hrel
    | succ k =>
        rcases hrel with ⟨b, hb⟩
        let b0 : (C.obj k).carrier := b
        let x0 : (C.obj (k + 1)).carrier := x.1.1
        let y0 : (C.obj (k + 1)).carrier := y.1.1
        have hb' : C.d k b0 = (C.obj (k + 1)).add x0 ((C.obj (k + 1)).neg y0) := hb
        refine ⟨⟨reynolds G (C.obj k) (C.action k) b0, reynolds_inv G (C.obj k) (C.action k) b0⟩,
          Subtype.ext ?_⟩
        change C.d k (reynolds G (C.obj k) (C.action k) b0) =
          (C.obj (k + 1)).add x0 ((C.obj (k + 1)).neg y0)
        rw [d_reynolds G C k b0, hb']
        apply reynolds_of_inv G (C.obj (k + 1)) (C.action (k + 1))
        intro g
        have hxg : (C.action (k + 1)).act g x0 = x0 := x.1.2 g
        have hyg : (C.action (k + 1)).act g y0 = y0 := y.1.2 g
        rw [(C.action (k + 1)).act_add,
            hom_neg (A := (C.obj (k + 1)).toAbGrp) (B := (C.obj (k + 1)).toAbGrp)
              ((C.action (k + 1)).act g) ((C.action (k + 1)).act_add g),
            hxg, hyg]
  · -- Surjective
    intro ⟨c, hc⟩
    refine Quot.inductionOn c (fun x hc => ?_) hc
    let rx : (C.obj i).carrier := reynolds G (C.obj i) (C.action i) x.1
    have hrx_inv : IsInvariant G (C.obj i).toAbGrp (C.action i) rx :=
      reynolds_inv G (C.obj i) (C.action i) x.1
    have hrx_coc : IsCocycle (invCochain C.toGAbCochain) i ⟨rx, hrx_inv⟩ := by
      apply Subtype.ext
      let x0 : (C.obj i).carrier := x.1
      have hx : C.d i x0 = (C.obj (i + 1)).zero := x.2
      change C.d i (reynolds G (C.obj i) (C.action i) x0) = (C.obj (i + 1)).zero
      rw [d_reynolds G C i x0, hx]
      simp only [reynolds]
      rw [finSum_congr (C.obj (i + 1)).toAbGrp _ (fun _ => (C.obj (i + 1)).zero) (fun g =>
        hom_zero (A := (C.obj (i + 1)).toAbGrp) (B := (C.obj (i + 1)).toAbGrp)
          ((C.action (i + 1)).act g) ((C.action (i + 1)).act_add g)),
        finSum_zero, divPos_zero]
    refine ⟨cohomMk (invCochain C.toGAbCochain) i ⟨⟨rx, hrx_inv⟩, hrx_coc⟩, ?_⟩
    apply Subtype.ext
    apply (cohomMk_eq_iff C.toGAbCochain.toAbCochain i _ _).mpr
    have hdiff_g : ∀ g : Fin m, IsCoboundary C.toGAbCochain.toAbCochain i
        ((C.obj i).add ((C.action i).act g x.1) ((C.obj i).neg x.1)) := fun g =>
      (cohomMk_eq_iff C.toGAbCochain.toAbCochain i _ x).mp (hc g)
    have hrx_sub : (C.obj i).add rx ((C.obj i).neg x.1) =
        (C.obj i).divPos m G.pos (finSum (C.obj i).toAbGrp (fun g =>
          (C.obj i).add ((C.action i).act g x.1) ((C.obj i).neg x.1))) := by
      rw [finSum_add, finSum_const, divPos_add, (C.obj i).divPos_nsmul]
      rfl
    cases i with
    | zero =>
        change (C.obj 0).add rx ((C.obj 0).neg x.1) = (C.obj 0).zero
        rw [hrx_sub, finSum_congr (C.obj 0).toAbGrp _ (fun _ => (C.obj 0).zero) hdiff_g,
            finSum_zero, divPos_zero]
    | succ k =>
        have hb : ∀ g : Fin m, ∃ b : (C.obj k).carrier,
            C.d k b = (C.obj (k + 1)).add ((C.action (k + 1)).act g x.1) ((C.obj (k + 1)).neg x.1) :=
          hdiff_g
        let b : Fin m → (C.obj k).carrier := fun g => Classical.choose (hb g)
        have hbd : ∀ g : Fin m,
            C.d k (b g) = (C.obj (k + 1)).add ((C.action (k + 1)).act g x.1) ((C.obj (k + 1)).neg x.1) :=
          fun g => Classical.choose_spec (hb g)
        refine ⟨(C.obj k).divPos m G.pos (finSum (C.obj k).toAbGrp b), ?_⟩
        change C.d k ((C.obj k).divPos m G.pos (finSum (C.obj k).toAbGrp b)) =
          (C.obj (k + 1)).add rx ((C.obj (k + 1)).neg x.1)
        rw [divPos_hom (V := C.obj k) (W := C.obj (k + 1)) (C.d k) (C.d_add k),
            finSum_hom (A := (C.obj k).toAbGrp) (B := (C.obj (k + 1)).toAbGrp) (C.d k) (C.d_add k),
            finSum_congr (C.obj (k + 1)).toAbGrp _ _ hbd, ← hrx_sub]

/-! ### 4. Part 2: Coarse Moduli & Morita Invariance -/

private lemma coarsePullback_bijective (G : Groupoid) (V : Type) :
    IsBijective (coarsePullback G V) := by
  constructor
  · intro φ₁ φ₂ h
    funext q
    refine Quot.inductionOn q (fun x => ?_)
    exact congrFun (congrArg Subtype.val h) x
  · intro f
    refine ⟨Quot.lift f.1 (fun _ _ ⟨h⟩ => f.2 h), Subtype.ext rfl⟩

private lemma pullbackInvSection_bijective {H G : Groupoid} (F : MoritaEquiv H G) (V : Type) :
    IsBijective (pullbackInvSection F.toGroupoidFunctor V) := by
  constructor
  · intro f₁ f₂ h
    apply Subtype.ext; funext x
    let p := F.essSurj x
    have h1 := f₁.2 p.2
    have h2 := f₂.2 p.2
    have h3 := congrFun (congrArg Subtype.val h) p.1
    exact h1.symm.trans (h3.trans h2)
  · intro g
    let f : G.Obj → V := fun x => g.1 (F.essSurj x).1
    have hf : ∀ {x₁ x₂ : G.Obj}, G.Hom x₁ x₂ → f x₁ = f x₂ := by
      intro x₁ x₂ β
      let p₁ := F.essSurj x₁
      let p₂ := F.essSurj x₂
      exact g.2 (F.full (G.comp p₁.2 (G.comp β (G.inv p₂.2))))
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    funext y
    let p := F.essSurj (F.onObj y)
    exact g.2 (F.full p.2)

/-! ### 5. Part 3: Equivariant Thom Isomorphism & Orientation Sharpness -/

private lemma pushInvCohom_bijective {m : Nat} (G : FinGroup m) (r : Nat)
    (CX CE : GQCochain G) (T : ThomData G r CX CE) (i : Nat) :
    IsBijective (pushInvCohom T i) := by
  let thomInv : Cohom (invCochain CX.toGAbCochain) i →
      Cohom (invCochain CE.toGAbCochain) (r + i) :=
    Quot.lift
      (fun x => cohomMk (invCochain CE.toGAbCochain) (r + i)
        ⟨⟨T.thom i x.1.1, fun g => by
            let x0 : (CX.obj i).carrier := x.1.1
            change (CE.action (r + i)).act g (T.thom i x0) = T.thom i x0
            have hxg : (CX.action i).act g x0 = x0 := x.1.2 g
            rw [← T.thom_equiv i g x0, hxg]⟩,
         Subtype.ext (by
            let x0 : (CX.obj i).carrier := x.1.1
            change CE.d (r + i) (T.thom i x0) = (CE.obj (r + (i + 1))).zero
            have hx : CX.d i x0 = (CX.obj (i + 1)).zero := congrArg Subtype.val x.2
            rw [← T.thom_d i x0, hx]
            exact hom_zero (A := (CX.obj (i + 1)).toAbGrp) (B := (CE.obj (r + (i + 1))).toAbGrp)
              (T.thom (i + 1)) (T.thom_add (i + 1)))⟩)
      (fun x y hxy => Quot.sound (by
        let x0 : (CX.obj i).carrier := x.1.1
        let y0 : (CX.obj i).carrier := y.1.1
        have hneg : T.thom i ((CX.obj i).neg y0) = (CE.obj (r + i)).neg (T.thom i y0) :=
          hom_neg (A := (CX.obj i).toAbGrp) (B := (CE.obj (r + i)).toAbGrp)
            (T.thom i) (T.thom_add i) y0
        cases i with
        | zero =>
            have h0 : (CX.obj 0).add x0 ((CX.obj 0).neg y0) = (CX.obj 0).zero :=
              congrArg Subtype.val hxy
            have h1 : (CE.obj (r + 0)).add (T.thom 0 x0) ((CE.obj (r + 0)).neg (T.thom 0 y0)) =
                (CE.obj (r + 0)).zero := by
              rw [← hneg, ← T.thom_add 0 x0 ((CX.obj 0).neg y0), h0]
              exact hom_zero (A := (CX.obj 0).toAbGrp) (B := (CE.obj (r + 0)).toAbGrp)
                (T.thom 0) (T.thom_add 0)
            cases r with
            | zero => exact Subtype.ext h1
            | succ r' =>
                refine ⟨⟨(CE.obj r').zero, fun g =>
                  hom_zero (A := (CE.obj r').toAbGrp) (B := (CE.obj r').toAbGrp)
                    ((CE.action r').act g) ((CE.action r').act_add g)⟩, Subtype.ext ?_⟩
                change CE.d r' (CE.obj r').zero =
                  (CE.obj (r' + 1 + 0)).add (T.thom 0 x0) ((CE.obj (r' + 1 + 0)).neg (T.thom 0 y0))
                rw [h1]
                exact hom_zero (A := (CE.obj r').toAbGrp) (B := (CE.obj (r' + 1)).toAbGrp)
                  (CE.d r') (CE.d_add r')
        | succ k =>
            rcases hxy with ⟨b, hb⟩
            let b0 : (CX.obj k).carrier := b.1
            let x0 : (CX.obj (k + 1)).carrier := x.1.1
            let y0 : (CX.obj (k + 1)).carrier := y.1.1
            have hb' : CX.d k b0 = (CX.obj (k + 1)).add x0 ((CX.obj (k + 1)).neg y0) :=
              congrArg Subtype.val hb
            refine ⟨⟨T.thom k b0, fun g => by
              change (CE.action (r + k)).act g (T.thom k b0) = T.thom k b0
              have hbg : (CX.action k).act g b0 = b0 := b.2 g
              rw [← T.thom_equiv k g b0, hbg]⟩, Subtype.ext ?_⟩
            change CE.d (r + k) (T.thom k b0) =
              (CE.obj (r + (k + 1))).add (T.thom (k + 1) x0)
                ((CE.obj (r + (k + 1))).neg (T.thom (k + 1) y0))
            rw [← T.thom_d k b0, hb', T.thom_add (k + 1),
                hom_neg (A := (CX.obj (k + 1)).toAbGrp) (B := (CE.obj (r + (k + 1))).toAbGrp)
                  (T.thom (k + 1)) (T.thom_add (k + 1))]))
  have hleft : ∀ c, thomInv (pushInvCohom T i c) = c := fun c => by
    refine Quot.inductionOn c (fun x => ?_)
    apply (inclCohom_bijective G CE (r + i)).1
    apply Subtype.ext
    exact Quot.sound (T.thom_push_cohom i ⟨x.1.1, congrArg Subtype.val x.2⟩)
  have hright : ∀ c, pushInvCohom T i (thomInv c) = c := fun c => by
    refine Quot.inductionOn c (fun x => ?_)
    apply (inclCohom_bijective G CX i).1
    apply Subtype.ext
    exact Quot.sound (T.push_thom_cohom i ⟨x.1.1, congrArg Subtype.val x.2⟩)
  exact ⟨fun x y h => by rw [← hleft x, ← hleft y, h], fun y => ⟨thomInv y, hright y⟩⟩

/-! ### 6. Concrete non-trivial `QVec` (`Q`) -/

private abbrev RatRep := Int × { d : Nat // 0 < d }

private def ratEq (a b : RatRep) : Prop :=
  a.1 * Int.ofNat b.2.1 = b.1 * Int.ofNat a.2.1

private abbrev RatQ : Type := Quot ratEq

private lemma int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private lemma int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private def ratAddRep (a b : RatRep) : RatRep :=
  (a.1 * Int.ofNat b.2.1 + b.1 * Int.ofNat a.2.1,
    ⟨a.2.1 * b.2.1, Nat.mul_pos a.2.2 b.2.2⟩)

private def ratNegRep (a : RatRep) : RatRep := (-a.1, a.2)

private def ratDivPosRep (m : Nat) (hm : 0 < m) (a : RatRep) : RatRep :=
  (a.1, ⟨m * a.2.1, Nat.mul_pos hm a.2.2⟩)

private lemma ratEq_refl (a : RatRep) : ratEq a a := rfl

private lemma ratEq_symm {a b : RatRep} (h : ratEq a b) : ratEq b a := h.symm

private lemma ratEq_trans {a b c : RatRep} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  have hb : (Int.ofNat b.2.1) ≠ 0 := by
    intro h0; have hpos := b.2.2; cases h : b.2.1 with
    | zero => omega
    | succ _ => rw [h] at h0; exact absurd (Int.ofNat.inj h0) (Nat.succ_ne_zero _)
  have hmul : (a.1 * Int.ofNat c.2.1) * Int.ofNat b.2.1 =
      (c.1 * Int.ofNat a.2.1) * Int.ofNat b.2.1 := by
    calc (a.1 * Int.ofNat c.2.1) * Int.ofNat b.2.1
        = (a.1 * Int.ofNat b.2.1) * Int.ofNat c.2.1 := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.2.1), ← Int.mul_assoc]
      _ = (b.1 * Int.ofNat a.2.1) * Int.ofNat c.2.1 := by rw [h1]
      _ = (b.1 * Int.ofNat c.2.1) * Int.ofNat a.2.1 := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.2.1), ← Int.mul_assoc]
      _ = (c.1 * Int.ofNat b.2.1) * Int.ofNat a.2.1 := by rw [h2]
      _ = (c.1 * Int.ofNat a.2.1) * Int.ofNat b.2.1 := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.2.1), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private lemma ratMk_eq_iff (a b : RatRep) :
    (Quot.mk ratEq a : RatQ) = Quot.mk ratEq b ↔ ratEq a b := by
  constructor
  · intro h
    let P : RatQ → Prop := Quot.lift (fun c => ratEq a c)
      (fun x y hxy => propext ⟨fun hax => ratEq_trans hax hxy,
        fun hay => ratEq_trans hay (ratEq_symm hxy)⟩)
    exact (congrArg P h).mp (ratEq_refl a)
  · exact Quot.sound

private def ratAdd : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk ratEq (ratAddRep a b))
      (fun b1 b2 hb => Quot.sound (by
        simp only [ratEq, ratAddRep]
        rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul]
        have h1 : a.1 * Int.ofNat b1.2.1 * (Int.ofNat a.2.1 * Int.ofNat b2.2.1) =
            a.1 * Int.ofNat b2.2.1 * (Int.ofNat a.2.1 * Int.ofNat b1.2.1) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (Int.ofNat b1.2.1),
              Int.mul_left_comm (Int.ofNat b2.2.1), Int.mul_comm (Int.ofNat b1.2.1)]
        have h2 : b1.1 * Int.ofNat a.2.1 * (Int.ofNat a.2.1 * Int.ofNat b2.2.1) =
            b2.1 * Int.ofNat a.2.1 * (Int.ofNat a.2.1 * Int.ofNat b1.2.1) := by
          calc b1.1 * Int.ofNat a.2.1 * (Int.ofNat a.2.1 * Int.ofNat b2.2.1)
              = (b1.1 * Int.ofNat b2.2.1) * (Int.ofNat a.2.1 * Int.ofNat a.2.1) := by
                  rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.2.1) (Int.ofNat b2.2.1),
                      ← Int.mul_assoc (Int.ofNat a.2.1), Int.mul_comm (Int.ofNat a.2.1) (Int.ofNat b2.2.1),
                      Int.mul_assoc (Int.ofNat b2.2.1), ← Int.mul_assoc]
            _ = (b2.1 * Int.ofNat b1.2.1) * (Int.ofNat a.2.1 * Int.ofNat a.2.1) := by rw [hb]
            _ = b2.1 * Int.ofNat a.2.1 * (Int.ofNat a.2.1 * Int.ofNat b1.2.1) := by
                  rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b1.2.1) (Int.ofNat a.2.1 * Int.ofNat a.2.1),
                      Int.mul_assoc (Int.ofNat a.2.1), ← Int.mul_assoc]
        rw [h1, h2])))
    (fun a1 a2 ha => by
      funext q
      refine Quot.inductionOn q (fun b => Quot.sound (by
        simp only [ratEq, ratAddRep]
        rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul]
        have h1 : a1.1 * Int.ofNat b.2.1 * (Int.ofNat a2.2.1 * Int.ofNat b.2.1) =
            a2.1 * Int.ofNat b.2.1 * (Int.ofNat a1.2.1 * Int.ofNat b.2.1) := by
          calc a1.1 * Int.ofNat b.2.1 * (Int.ofNat a2.2.1 * Int.ofNat b.2.1)
              = (a1.1 * Int.ofNat a2.2.1) * (Int.ofNat b.2.1 * Int.ofNat b.2.1) := by
                  rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b.2.1), ← Int.mul_assoc, Int.mul_assoc a1.1]
            _ = (a2.1 * Int.ofNat a1.2.1) * (Int.ofNat b.2.1 * Int.ofNat b.2.1) := by rw [ha]
            _ = a2.1 * Int.ofNat b.2.1 * (Int.ofNat a1.2.1 * Int.ofNat b.2.1) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat a1.2.1),
                      Int.mul_comm (Int.ofNat a1.2.1) (Int.ofNat b.2.1),
                      Int.mul_assoc (Int.ofNat b.2.1), ← Int.mul_assoc,
                      Int.mul_comm (Int.ofNat b.2.1) (Int.ofNat a1.2.1)]
        have h2 : b.1 * Int.ofNat a1.2.1 * (Int.ofNat a2.2.1 * Int.ofNat b.2.1) =
            b.1 * Int.ofNat a2.2.1 * (Int.ofNat a1.2.1 * Int.ofNat b.2.1) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (Int.ofNat a1.2.1)]
        rw [h1, h2])))

private def ratNeg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk ratEq (ratNegRep a))
    (fun a b hab => Quot.sound (by
      simp only [ratEq, ratNegRep, Int.neg_mul]; exact congrArg (- ·) hab))

private def ratDivPos (m : Nat) (hm : 0 < m) : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk ratEq (ratDivPosRep m hm a))
    (fun a b hab => Quot.sound (by
      simp only [ratEq, ratDivPosRep]
      rw [int_ofNat_mul, int_ofNat_mul, ← Int.mul_assoc, Int.mul_comm a.1, Int.mul_assoc,
          hab, ← Int.mul_assoc, Int.mul_comm (Int.ofNat m), Int.mul_assoc]))

private def ratQVec : QVec where
  carrier := RatQ
  zero := Quot.mk ratEq (0, ⟨1, by omega⟩)
  add := ratAdd
  neg := ratNeg
  add_assoc x y z := by
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c =>
      Quot.sound (by
        simp only [ratEq, ratAddRep]
        change ((a.1 * Int.ofNat b.2.1 + b.1 * Int.ofNat a.2.1) * Int.ofNat c.2.1 +
          c.1 * Int.ofNat (a.2.1 * b.2.1)) * Int.ofNat (a.2.1 * (b.2.1 * c.2.1)) =
          (a.1 * Int.ofNat (b.2.1 * c.2.1) + (b.1 * Int.ofNat c.2.1 + c.1 * Int.ofNat b.2.1) *
            Int.ofNat a.2.1) * Int.ofNat (a.2.1 * b.2.1 * c.2.1)
        have hden : Int.ofNat (a.2.1 * (b.2.1 * c.2.1)) = Int.ofNat (a.2.1 * b.2.1 * c.2.1) := by
          rw [Nat.mul_assoc]
        rw [hden]; congr 1
        rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
            Int.add_assoc]
        congr 1
        rw [Int.mul_comm (Int.ofNat a.2.1) (Int.ofNat b.2.1)]
        congr 1
        · rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.2.1), ← Int.mul_assoc]
        · rw [Int.mul_assoc]))))
  zero_add x := Quot.inductionOn x (fun a => Quot.sound (by
    simp only [ratEq, ratAddRep]
    change (0 * Int.ofNat a.2.1 + a.1 * Int.ofNat 1) * Int.ofNat a.2.1 =
      a.1 * Int.ofNat (1 * a.2.1)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]))
  add_comm x y := Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.sound (by
    simp only [ratEq, ratAddRep]
    change (a.1 * Int.ofNat b.2.1 + b.1 * Int.ofNat a.2.1) * Int.ofNat (b.2.1 * a.2.1) =
      (b.1 * Int.ofNat a.2.1 + a.1 * Int.ofNat b.2.1) * Int.ofNat (a.2.1 * b.2.1)
    rw [Int.add_comm (a.1 * Int.ofNat b.2.1), Nat.mul_comm b.2.1 a.2.1])))
  add_left_neg x := Quot.inductionOn x (fun a => Quot.sound (by
    simp only [ratEq, ratAddRep, ratNegRep]
    change (-a.1 * Int.ofNat a.2.1 + a.1 * Int.ofNat a.2.1) * Int.ofNat 1 =
      0 * Int.ofNat (a.2.1 * a.2.1)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]))
  divPos := ratDivPos
  nsmul_divPos m hm x := Quot.inductionOn x (fun a => by
    have hns : ∀ k : Nat, nsmul (Quot.mk ratEq (0, ⟨1, by omega⟩)) ratAdd k
        (Quot.mk ratEq (ratDivPosRep m hm a)) =
        Quot.mk ratEq (Int.ofNat k * a.1, ⟨m * a.2.1, Nat.mul_pos hm a.2.2⟩) := by
      intro k
      induction k with
      | zero =>
          exact Quot.sound (by simp only [ratEq]; change (0 : Int) * _ = (0 : Int) * _ * _; simp)
      | succ k ih =>
          simp only [nsmul, ih]
          exact Quot.sound (by
            simp only [ratEq, ratAddRep, ratDivPosRep]
            change (Int.ofNat k * a.1 * Int.ofNat (m * a.2.1) + a.1 * Int.ofNat (m * a.2.1)) *
              Int.ofNat (m * a.2.1) =
              Int.ofNat (k + 1) * a.1 * Int.ofNat (m * a.2.1 * (m * a.2.1))
            rw [int_ofNat_mul (m * a.2.1), int_ofNat_add,
                Int.add_mul (Int.ofNat k) (Int.ofNat 1) a.1,
                show Int.ofNat 1 * a.1 = a.1 from Int.one_mul a.1,
                Int.add_mul (Int.ofNat k * a.1) a.1, Int.add_mul,
                Int.mul_assoc, Int.mul_assoc, Int.mul_assoc])
    change nsmul (Quot.mk ratEq (0, ⟨1, by omega⟩)) ratAdd m (Quot.mk ratEq (ratDivPosRep m hm a)) = _
    rw [hns m]
    exact Quot.sound (by
      simp only [ratEq]
      change Int.ofNat m * a.1 * Int.ofNat a.2.1 = a.1 * Int.ofNat (m * a.2.1)
      rw [int_ofNat_mul, Int.mul_comm (Int.ofNat m) a.1, Int.mul_assoc]))
  divPos_nsmul m hm x := Quot.inductionOn x (fun a => by
    have hns : ∀ k : Nat, nsmul (Quot.mk ratEq (0, ⟨1, by omega⟩)) ratAdd k (Quot.mk ratEq a) =
        Quot.mk ratEq (Int.ofNat k * a.1, a.2) := by
      intro k
      induction k with
      | zero => exact Quot.sound (by simp only [ratEq]; change (0 : Int) * _ = (0 : Int) * _ * _; simp)
      | succ k ih =>
          simp only [nsmul, ih]
          exact Quot.sound (by
            simp only [ratEq, ratAddRep]
            change (Int.ofNat k * a.1 * Int.ofNat a.2.1 + a.1 * Int.ofNat a.2.1) * Int.ofNat a.2.1 =
              Int.ofNat (k + 1) * a.1 * Int.ofNat (a.2.1 * a.2.1)
            rw [int_ofNat_mul, int_ofNat_add,
                Int.add_mul (Int.ofNat k) (Int.ofNat 1) a.1,
                show Int.ofNat 1 * a.1 = a.1 from Int.one_mul a.1,
                Int.add_mul (Int.ofNat k * a.1) a.1, Int.add_mul,
                Int.mul_assoc, Int.mul_assoc, Int.mul_assoc])
    rw [hns m]
    exact Quot.sound (by
      simp only [ratEq, ratDivPosRep]
      change Int.ofNat m * a.1 * Int.ofNat a.2.1 = a.1 * Int.ofNat (m * a.2.1)
      rw [int_ofNat_mul, Int.mul_comm (Int.ofNat m) a.1, Int.mul_assoc]))

private lemma exists_nontrivial_qvec : ∃ V : QVec, ∃ x : V.carrier, x ≠ V.zero := by
  refine ⟨ratQVec, Quot.mk ratEq (1, ⟨1, by omega⟩), fun h => ?_⟩
  have h1 := (ratMk_eq_iff _ _).mp h
  change (1 : Int) * 1 = 0 * 1 at h1
  omega

/-! ### 7. Orientation Sharpness & Integral Sharpness -/

private lemma unoriented_no_bijection (V : QVec) (hV : ∃ x : V.carrier, x ≠ V.zero) :
    ¬ ∃ f : Cohom (invCochain (unorientedLineComplex V).toGAbCochain) 1 →
            Cohom (invCochain (pointComplex V).toGAbCochain) 0,
      IsBijective f := by
  rintro ⟨f, _, hsurj⟩
  rcases hV with ⟨v0, hv0⟩
  have hsub : ∀ a b : Cohom (invCochain (unorientedLineComplex V).toGAbCochain) 1, a = b := by
    intro a b
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    have hzero : ∀ z : (invAbGrp z2Group V.toAbGrp (signZ2Action V.toAbGrp)).carrier,
        z.1 = V.zero := fun z => by
      have h1 : V.neg z.1 = z.1 := z.2 ⟨1, by omega⟩
      have h2 : nsmul V.zero V.add 2 z.1 = V.zero := by
        simp only [nsmul, V.zero_add]
        conv => lhs; arg 2; rw [← h1]
        exact V.add_left_neg z.1
      have h3 := congrArg (V.divPos 2 (by omega)) h2
      rw [V.divPos_nsmul, divPos_zero] at h3
      exact h3
    exact congrArg (cohomMk _ 1) (Subtype.ext (Subtype.ext ((hzero x.1).trans (hzero y.1).symm)))
  let c0 : Cohom (invCochain (pointComplex V).toGAbCochain) 0 :=
    cohomMk _ 0 ⟨⟨V.zero, fun _ => rfl⟩, rfl⟩
  let c1 : Cohom (invCochain (pointComplex V).toGAbCochain) 0 :=
    cohomMk _ 0 ⟨⟨v0, fun _ => rfl⟩, rfl⟩
  have hne : c0 ≠ c1 := fun h => by
    have hrel := (cohomMk_eq_iff _ 0 _ _).mp h
    have hval : V.add V.zero (V.neg v0) = V.zero := congrArg Subtype.val hrel
    rw [V.zero_add] at hval
    have hneg := congrArg V.neg hval
    rw [ab_neg_neg V.toAbGrp, ab_neg_zero V.toAbGrp] at hneg
    exact hv0 hneg
  rcases hsurj c0 with ⟨a0, ha0⟩
  rcases hsurj c1 with ⟨a1, ha1⟩
  exact hne (ha0.symm.trans ((congrArg f (hsub a0 a1)).trans ha1))

private lemma intSwap_cohomInv_subsingleton (a b : CohomInv intSwapComplex 1) : a = b := by
  apply Subtype.ext
  refine Quot.inductionOn a.1 (fun x => Quot.inductionOn b.1 (fun y => ?_))
  apply Quot.sound
  let x0 : Int := x.1
  let y0 : Int := y.1
  exact ⟨(x0 - y0, 0), by change (x0 - y0) + 0 = x0 + (-y0); omega⟩

private lemma intSwap_two_distinct :
    ∃ c0 c1 : Cohom (invCochain intSwapComplex) 1, c0 ≠ c1 := by
  let c0 : Cohom (invCochain intSwapComplex) 1 :=
    cohomMk (invCochain intSwapComplex) 1 ⟨⟨(0 : Int), fun _ => rfl⟩, rfl⟩
  let c1 : Cohom (invCochain intSwapComplex) 1 :=
    cohomMk (invCochain intSwapComplex) 1 ⟨⟨(1 : Int), fun _ => rfl⟩, rfl⟩
  refine ⟨c0, c1, fun h => ?_⟩
  have hrel := (cohomMk_eq_iff (invCochain intSwapComplex) 1 _ _).mp h
  rcases hrel with ⟨b, hb⟩
  have hbeq : b.1.2 = b.1.1 := congrArg Prod.fst (b.2 ⟨1, by omega⟩)
  have hval : b.1.1 + b.1.2 = (0 : Int) + (-1) := congrArg Subtype.val hb
  omega

private lemma intSwap_not_injective : ¬ IsInjective (inclCohom intSwapComplex 1) := by
  intro hinj
  rcases intSwap_two_distinct with ⟨c0, c1, hne⟩
  exact hne (hinj c0 c1 (intSwap_cohomInv_subsingleton _ _))

private lemma intSwap_no_bijection :
    ¬ ∃ f : Cohom (invCochain intSwapComplex) 1 → CohomInv intSwapComplex 1,
      IsBijective f := by
  rintro ⟨f, hinj, _⟩
  rcases intSwap_two_distinct with ⟨c0, c1, hne⟩
  exact hne (hinj c0 c1 (intSwap_cohomInv_subsingleton _ _))

end OMA.P_mo_347375

theorem OMA.solution : type_of% @OMA.S_mo_347375.main := by
  refine ⟨fun G C => ⟨fun i x => OMA.P_mo_347375.reynolds_inv G (C.obj i) (C.action i) x,
    fun i x hx => OMA.P_mo_347375.reynolds_of_inv G (C.obj i) (C.action i) x hx,
    fun i x => OMA.P_mo_347375.reynolds_idem G (C.obj i) (C.action i) x,
    fun i x => OMA.P_mo_347375.d_reynolds G C i x,
    fun i => OMA.P_mo_347375.inclCohom_bijective G C i⟩,
    OMA.P_mo_347375.coarsePullback_bijective,
    fun F V => OMA.P_mo_347375.pullbackInvSection_bijective F V,
    fun G r CX CE T i => OMA.P_mo_347375.pushInvCohom_bijective G r CX CE T i,
    OMA.P_mo_347375.exists_nontrivial_qvec,
    OMA.P_mo_347375.unoriented_no_bijection,
    OMA.P_mo_347375.intSwap_not_injective,
    OMA.P_mo_347375.intSwap_no_bijection⟩
