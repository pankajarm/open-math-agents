import OMAStatements.S_mo_243620

namespace OMA.S_mo_243620

/-! ## General AbGroup and Quotient Helpers -/

private lemma quot_exact {α : Type} {r : α → α → Prop} (hr : Equivalence r) {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (r a) (fun x y hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
  exact (congrArg f h).mp (hr.refl a)

private lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero; rw [G.zero_add] at h; exact h

private lemma ab_add_left_neg (G : AbGroup) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private lemma ab_neg_add (G : AbGroup) (a b : G.carrier) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
        G.add_neg, G.add_zero, G.add_neg]
  have h2 := congrArg (G.add (G.neg (G.add a b))) h1
  rw [← G.add_assoc, ab_add_left_neg, G.zero_add, G.add_zero] at h2
  exact h2.symm

private lemma ab_neg_neg (G : AbGroup) (a : G.carrier) : G.neg (G.neg a) = a := by
  have h := congrArg (G.add a) (G.add_neg (G.neg a))
  rw [← G.add_assoc, G.add_neg, G.zero_add, G.add_zero] at h
  exact h

private lemma ab_sub_self (G : AbGroup) (a : G.carrier) : G.sub a a = G.zero := G.add_neg a

private lemma ab_sub_neg (G : AbGroup) (a b : G.carrier) : G.neg (G.sub a b) = G.sub b a := by
  unfold AbGroup.sub
  rw [ab_neg_add, ab_neg_neg, G.add_comm]

private lemma ab_sub_add_sub (G : AbGroup) (a b c : G.carrier) :
    G.add (G.sub a b) (G.sub b c) = G.sub a c := by
  unfold AbGroup.sub
  rw [G.add_assoc, ← G.add_assoc (G.neg b), ab_add_left_neg, G.zero_add]

private lemma ab_sub_eq_add_iff (G : AbGroup) (a b c : G.carrier) :
    G.sub a b = c ↔ a = G.add c b := by
  unfold AbGroup.sub
  constructor
  · intro h
    have h1 := congrArg (fun t => G.add t b) h
    rw [G.add_assoc, ab_add_left_neg, G.add_zero] at h1
    exact h1
  · intro h
    rw [h, G.add_assoc, G.add_neg, G.add_zero]

/-! ## Part 1: General Base-Change Exact Sequence -/

private lemma h1ModSRel_equiv (W : TorsionFreeWindow) : Equivalence (H1ModSRel W) where
  refl x := ⟨⟨W.C1.zero, W.d1_zero⟩, W.C0.zero, by rw [ab_sub_self, W.s1_zero, W.d0_zero, W.C1.zero_add]⟩
  symm {x y} := by
    rintro ⟨z, u, hzu⟩
    refine ⟨⟨W.C1.neg z.val, by rw [W.d1_neg, z.property, ab_neg_zero]⟩, W.C0.neg u, ?_⟩
    rw [← ab_sub_neg, hzu, ab_neg_add, W.s1_neg, W.d0_neg]
  trans {x y z} := by
    rintro ⟨z1, u1, h1⟩ ⟨z2, u2, h2⟩
    refine ⟨⟨W.C1.add z1.val z2.val, by rw [W.d1_add, z1.property, z2.property, W.C2.zero_add]⟩,
      W.C0.add u1 u2, ?_⟩
    rw [← ab_sub_add_sub W.C1 x.val y.val z.val, h1, h2, W.s1_add, W.d0_add,
        W.C1.add_assoc, ← W.C1.add_assoc (W.d0 u1), W.C1.add_comm (W.d0 u1),
        W.C1.add_assoc (W.s1 z2.val), ← W.C1.add_assoc]

private lemma h1RedRel_equiv (W : TorsionFreeWindow) : Equivalence (H1RedRel W) where
  refl x := ⟨W.C1.zero, W.C0.zero, by rw [ab_sub_self, W.s1_zero, W.d0_zero, W.C1.zero_add]⟩
  symm {x y} := by
    rintro ⟨w, u, hwu⟩
    refine ⟨W.C1.neg w, W.C0.neg u, ?_⟩
    rw [← ab_sub_neg, hwu, ab_neg_add, W.s1_neg, W.d0_neg]
  trans {x y z} := by
    rintro ⟨w1, u1, h1⟩ ⟨w2, u2, h2⟩
    refine ⟨W.C1.add w1 w2, W.C0.add u1 u2, ?_⟩
    rw [← ab_sub_add_sub W.C1 x.val y.val z.val, h1, h2, W.s1_add, W.d0_add,
        W.C1.add_assoc, ← W.C1.add_assoc (W.d0 u1), W.C1.add_comm (W.d0 u1),
        W.C1.add_assoc (W.s1 w2), ← W.C1.add_assoc]

private lemma h2Rel_equiv (W : TorsionFreeWindow) : Equivalence (H2Rel W) where
  refl x := ⟨W.C1.zero, by rw [ab_sub_self, W.d1_zero]⟩
  symm {x y} := by
    rintro ⟨u, hu⟩
    refine ⟨W.C1.neg u, ?_⟩
    rw [← ab_sub_neg, hu, W.d1_neg]
  trans {x y z} := by
    rintro ⟨u1, h1⟩ ⟨u2, h2⟩
    refine ⟨W.C1.add u1 u2, ?_⟩
    rw [← ab_sub_add_sub W.C2 x.val y.val z.val, h1, h2, W.d1_add]

private lemma part1 (W : TorsionFreeWindow) :
    (∀ a b : H1ModS W, baseChangeMap W a = baseChangeMap W b -> a = b) ∧
    (∀ c : H1Red W, ∃ h : H2 W, ConnectingRel W c h) ∧
    (∀ c : H1Red W, ∀ h1 h2 : H2 W,
      ConnectingRel W c h1 -> ConnectingRel W c h2 -> h1 = h2) ∧
    (∀ c : H1Red W, (∃ a : H1ModS W, baseChangeMap W a = c) ↔
      ConnectingRel W c (H2Zero W)) ∧
    (∀ y : Z2 W, IsSTorsionZ2 W y ->
      ∃ c : H1Red W, ConnectingRel W c (Quot.mk (H2Rel W) y)) ∧
    ((∀ c : H1Red W, ∃ a : H1ModS W, baseChangeMap W a = c) ↔
      H2STorsionFree W) := by
  have h1a : ∀ a b : H1ModS W, baseChangeMap W a = baseChangeMap W b -> a = b := by
    intro a b
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y h => ?_
    have hrel := quot_exact (h1RedRel_equiv W) h
    rcases hrel with ⟨w, u, hwu⟩
    have hdw : W.d1 w = W.C2.zero := by
      apply W.s2_inj
      rw [W.s2_zero, ← W.d1_s1]
      have h1 := congrArg W.d1 hwu
      unfold AbGroup.sub at h1
      rw [W.d1_add, W.d1_neg] at h1
      change W.C2.add (W.d1 x.val) (W.C2.neg (W.d1 y.val)) = W.d1 (W.C1.add (W.s1 w) (W.d0 u)) at h1
      rw [x.property, y.property, ab_neg_zero, W.C2.zero_add,
          W.d1_add, W.d1_d0, W.C2.add_zero] at h1
      exact h1.symm
    exact Quot.sound ⟨⟨w, hdw⟩, u, hwu⟩
  have h1b_ex : ∀ c : H1Red W, ∃ h : H2 W, ConnectingRel W c h := by
    intro c
    refine Quot.inductionOn c fun x => ?_
    rcases x.property with ⟨y, hy⟩
    have hdy : W.d2 y = W.C3.zero := by
      apply W.s3_inj
      rw [W.s3_zero, ← W.d2_s2, ← hy, W.d2_d1]
    exact ⟨Quot.mk (H2Rel W) ⟨y, hdy⟩, x, ⟨y, hdy⟩, rfl, rfl, hy⟩
  have h1b_uniq : ∀ c : H1Red W, ∀ h1 h2 : H2 W,
      ConnectingRel W c h1 -> ConnectingRel W c h2 -> h1 = h2 := by
    rintro c h1 h2 ⟨x1, y1, hc1, hh1, hd1⟩ ⟨x2, y2, hc2, hh2, hd2⟩
    rw [hh1, hh2]
    have hrel := quot_exact (h1RedRel_equiv W) (hc1.symm.trans hc2)
    rcases hrel with ⟨w, u, hwu⟩
    apply Quot.sound
    refine ⟨w, ?_⟩
    apply W.s2_inj
    unfold AbGroup.sub
    rw [W.s2_add, W.s2_neg, ← hd1, ← hd2, ← W.d1_neg, ← W.d1_add]
    have hsub : W.C1.add x1.val (W.C1.neg x2.val) = W.C1.add (W.s1 w) (W.d0 u) := hwu
    rw [hsub, W.d1_add, W.d1_d0, W.C2.add_zero, W.d1_s1]
  have h1b_exact : ∀ c : H1Red W, (∃ a : H1ModS W, baseChangeMap W a = c) ↔
      ConnectingRel W c (H2Zero W) := by
    intro c
    constructor
    · rintro ⟨a, ha⟩
      refine Quot.inductionOn a (fun x hx => ?_) ha
      exact ⟨liftZ1ToRed W x, ⟨W.C2.zero, W.d2_zero⟩, hx.symm, rfl,
        x.property.trans W.s2_zero.symm⟩
    · rintro ⟨x, y, hc, h0, hxy⟩
      have hrel := quot_exact (h2Rel_equiv W) h0.symm
      rcases hrel with ⟨u, hu⟩
      have hy : y.val = W.d1 u := by
        unfold AbGroup.sub at hu
        change W.C2.add y.val (W.C2.neg W.C2.zero) = W.d1 u at hu
        rw [ab_neg_zero, W.C2.add_zero] at hu
        exact hu
      let z_val := W.C1.sub x.val (W.s1 u)
      have hz : W.d1 z_val = W.C2.zero := by
        dsimp only [z_val, AbGroup.sub]
        rw [W.d1_add, W.d1_neg, W.d1_s1, ← hy, hxy, W.C2.add_neg]
      refine ⟨Quot.mk (H1ModSRel W) ⟨z_val, hz⟩, hc.symm ▸ Quot.sound ?_⟩
      refine ⟨W.C1.neg u, W.C0.zero, ?_⟩
      change W.C1.sub z_val x.val = W.C1.add (W.s1 (W.C1.neg u)) (W.d0 W.C0.zero)
      rw [W.d0_zero, W.C1.add_zero, W.s1_neg]
      dsimp only [z_val, AbGroup.sub]
      rw [W.C1.add_comm x.val, W.C1.add_assoc, W.C1.add_neg, W.C1.add_zero]
  have h1c : ∀ y : Z2 W, IsSTorsionZ2 W y ->
      ∃ c : H1Red W, ConnectingRel W c (Quot.mk (H2Rel W) y) := by
    rintro y ⟨x, hx⟩
    exact ⟨Quot.mk (H1RedRel W) ⟨x, ⟨y.val, hx.symm⟩⟩, ⟨x, ⟨y.val, hx.symm⟩⟩, y, rfl, rfl, hx.symm⟩
  have h1d : (∀ c : H1Red W, ∃ a : H1ModS W, baseChangeMap W a = c) ↔ H2STorsionFree W := by
    constructor
    · intro hsurj y htor
      obtain ⟨c, hc⟩ := h1c y htor
      have h0 : ConnectingRel W c (H2Zero W) := (h1b_exact c).mp (hsurj c)
      have heq : Quot.mk (H2Rel W) y = H2Zero W := h1b_uniq c _ _ hc h0
      rcases quot_exact (h2Rel_equiv W) heq with ⟨u, hu⟩
      unfold AbGroup.sub at hu
      rw [ab_neg_zero, W.C2.add_zero] at hu
      exact ⟨u, hu⟩
    · intro htf c
      rw [h1b_exact]
      obtain ⟨h, x, y, hc, hh, hxy⟩ := h1b_ex c
      have htor : IsSTorsionZ2 W y := ⟨x.val, hxy.symm⟩
      obtain ⟨u, hu⟩ := htf y htor
      have hy0 : Quot.mk (H2Rel W) y = H2Zero W := Quot.sound ⟨u, by
        unfold AbGroup.sub; rw [ab_neg_zero, W.C2.add_zero]; exact hu⟩
      exact ⟨x, y, hc, hy0.symm, hxy⟩
  exact ⟨h1a, h1b_ex, h1b_uniq, h1b_exact, h1c, h1d⟩

/-! ## Part 2: Helpers for `CommRingData K` and `Poly4 K R` -/

private lemma ring_neg_zero {K : Type} (R : CommRingData K) : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero; rw [R.zero_add] at h; exact h

private lemma ring_add_left_neg {K : Type} (R : CommRingData K) (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma ring_neg_add {K : Type} (R : CommRingData K) (a b : K) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
        R.add_neg, R.add_zero, R.add_neg]
  have h2 := congrArg (R.add (R.neg (R.add a b))) h1
  rw [← R.add_assoc, ring_add_left_neg, R.zero_add, R.add_zero] at h2
  exact h2.symm

private lemma ring_neg_neg {K : Type} (R : CommRingData K) (a : K) : R.neg (R.neg a) = a := by
  have h := congrArg (R.add a) (R.add_neg (R.neg a))
  rw [← R.add_assoc, R.add_neg, R.zero_add, R.add_zero] at h
  exact h

private lemma poly4_ext {K : Type} {R : CommRingData K} {f g : Poly4 K R}
    (h : ∀ i j k l, f.val i j k l = g.val i j k l) : f = g :=
  Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l => h i j k l)

private lemma poly1_ext {K : Type} {R : CommRingData K} {f g : Poly1 K R}
    (h : ∀ i, f.val i = g.val i) : f = g :=
  Subtype.ext (funext fun i => h i)

private lemma freeFiber_ext {K : Type} {R : CommRingData K} {a b : FreeFiber K R}
    (hu : a.eu = b.eu) (hy : ∀ k, a.ey k = b.ey k) (hz : ∀ l, a.ez l = b.ez l) : a = b := by
  cases a; cases b; congr; funext k; exact hy k; funext l; exact hz l

private lemma altSum_zero {K : Type} (R : CommRingData K) (g : Nat → K) (n : Nat)
    (h : ∀ r ≤ n, g r = R.zero) : altSum R g n = R.zero := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    unfold altSum
    rw [ih (fun r hr => h r (Nat.le_trans hr (Nat.le_succ m))), h (m + 1) (Nat.le_refl _)]
    split
    · exact R.zero_add R.zero
    · unfold CommRingData.sub; rw [ring_neg_zero, R.zero_add]

private lemma altSum_add {K : Type} (R : CommRingData K) (g₁ g₂ : Nat → K) (n : Nat) :
    altSum R (fun r => R.add (g₁ r) (g₂ r)) n = R.add (altSum R g₁ n) (altSum R g₂ n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold altSum
    rw [ih]
    split
    · rw [R.add_assoc, ← R.add_assoc (altSum R g₂ m), R.add_comm (altSum R g₂ m),
          R.add_assoc (g₁ (m + 1)), ← R.add_assoc]
    · unfold CommRingData.sub
      rw [ring_neg_add, R.add_assoc, ← R.add_assoc (altSum R g₂ m), R.add_comm (altSum R g₂ m),
          R.add_assoc (R.neg (g₁ (m + 1))), ← R.add_assoc]

private lemma altSum_congr {K : Type} (R : CommRingData K) {g₁ g₂ : Nat → K} {n : Nat}
    (h : ∀ r ≤ n, g₁ r = g₂ r) : altSum R g₁ n = altSum R g₂ n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    unfold altSum
    rw [ih (fun r hr => h r (Nat.le_trans hr (Nat.le_succ m))), h (m + 1) (Nat.le_refl _)]

/-- Telescoping alternating sum: `altSum (fun r => a r + a (r + 1)) n` when `a 0 = 0` and `a (n + 1) = 0`. -/
private lemma altSum_telescope {K : Type} (R : CommRingData K) (a : Nat → K) (n : Nat) :
    altSum R (fun r => R.add (a r) (a (r + 1))) n =
    if n % 2 = 0 then R.add (a 0) (a (n + 1)) else R.sub (a 0) (a (n + 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold altSum
    rw [ih]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      rw [if_pos hm, if_neg hm1, if_neg hm1]
      unfold CommRingData.sub
      rw [ring_neg_add, R.add_assoc (a 0), ← R.add_assoc (a (m + 1)),
          R.add_neg, R.zero_add]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      rw [if_neg hm, if_pos hm1, if_pos hm1]
      unfold CommRingData.sub
      rw [R.add_assoc (a 0), ← R.add_assoc (R.neg (a (m + 1))),
          ring_add_left_neg, R.zero_add]

/-- Shifted alternating sum: `altSum (fun r => g (r + 1)) n` relates to `altSum g (n + 1)`. -/
private lemma altSum_shift {K : Type} (R : CommRingData K) (g : Nat → K) (n : Nat) :
    R.add (g 0) (R.neg (altSum R (fun r => g (r + 1)) n)) = altSum R g (n + 1) := by
  induction n with
  | zero =>
    unfold altSum
    have h1 : (0 + 1) % 2 ≠ 0 := by decide
    rw [if_neg h1]; rfl
  | succ m ih =>
    have h1 : altSum R (fun r => g (r + 1)) (m + 1) =
        if (m + 1) % 2 = 0 then R.add (altSum R (fun r => g (r + 1)) m) (g (m + 2))
        else R.sub (altSum R (fun r => g (r + 1)) m) (g (m + 2)) := rfl
    have h2 : altSum R g (m + 2) =
        if (m + 2) % 2 = 0 then R.add (altSum R g (m + 1)) (g (m + 2))
        else R.sub (altSum R g (m + 1)) (g (m + 2)) := rfl
    rw [h1, h2]
    by_cases hm : (m + 1) % 2 = 0
    · have hm2 : (m + 2) % 2 ≠ 0 := by omega
      rw [if_pos hm, if_neg hm2, ring_neg_add, ← R.add_assoc, ih]; rfl
    · have hm2 : (m + 2) % 2 = 0 := by omega
      rw [if_neg hm, if_pos hm2]
      unfold CommRingData.sub
      rw [ring_neg_add, ring_neg_neg, ← R.add_assoc, ih]

private lemma altSum_zero_tail {K : Type} (R : CommRingData K) (g : Nat → K) (n : Nat)
    (h : ∀ r ≥ 1, r ≤ n → g r = R.zero) : altSum R g n = g 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold altSum
    rw [ih (fun r hr1 hr2 => h r hr1 (Nat.le_trans hr2 (Nat.le_succ m))),
        h (m + 1) (by omega) (Nat.le_refl _)]
    split
    · exact R.add_zero _
    · unfold CommRingData.sub; rw [ring_neg_zero, R.add_zero]

/-! ### Part 2a: Flatness of `E = A/I` over `K[t]` -/

private lemma skewNormalForm_mulT {K : Type} (R : CommRingData K) (f : Poly4 K R) :
    skewNormalForm R (Poly4.mulT R f) = FreeFiber.mulT R (skewNormalForm R f) := by
  apply freeFiber_ext
  · apply poly1_ext; intro i
    cases i with
    | zero => rfl
    | succ i' =>
      change altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) (i' + 1) =
        altSum R (fun r => f.val (i' - r) (r + 1) 0 0) i'
      have hlast : (Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1 + 1) 0 0 = R.zero := by
        rw [Nat.sub_self]; rfl
      have hcongr : altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) i' =
          altSum R (fun r => f.val (i' - r) (r + 1) 0 0) i' := by
        apply altSum_congr; intro r hr
        have hsub : i' + 1 - r = (i' - r) + 1 := by omega
        rw [hsub]; rfl
      change (if (i' + 1) % 2 = 0 then
          R.add (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) i')
            ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1 + 1) 0 0)
        else
          R.sub (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) (r + 1) 0 0) i')
            ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1 + 1) 0 0)) =
        altSum R (fun r => f.val (i' - r) (r + 1) 0 0) i'
      rw [hcongr, hlast]
      split
      · exact R.add_zero _
      · unfold CommRingData.sub; rw [ring_neg_zero, R.add_zero]
  · intro k; apply poly1_ext; intro i
    cases i <;> rfl
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero => cases i <;> rfl
    | succ l' =>
      cases i with
      | zero => rfl
      | succ i' =>
        change altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) (i' + 1) =
          altSum R (fun r => f.val (i' - r) r 0 (l' + 1)) i'
        have hlast : (Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1) 0 (l' + 1) = R.zero := by
          rw [Nat.sub_self]; rfl
        have hcongr : altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) i' =
            altSum R (fun r => f.val (i' - r) r 0 (l' + 1)) i' := by
          apply altSum_congr; intro r hr
          have hsub : i' + 1 - r = (i' - r) + 1 := by omega
          rw [hsub]; rfl
        change (if (i' + 1) % 2 = 0 then
            R.add (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) i')
              ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1) 0 (l' + 1))
          else
            R.sub (altSum R (fun r => (Poly4.mulT R f).val (i' + 1 - r) r 0 (l' + 1)) i')
              ((Poly4.mulT R f).val (i' + 1 - (i' + 1)) (i' + 1) 0 (l' + 1))) =
          altSum R (fun r => f.val (i' - r) r 0 (l' + 1)) i'
        rw [hcongr, hlast]
        split
        · exact R.add_zero _
        · unfold CommRingData.sub; rw [ring_neg_zero, R.add_zero]

private lemma skewNormalForm_section {K : Type} (R : CommRingData K) (b : FreeFiber K R) :
    skewNormalForm R (skewSection R b) = b := by
  apply freeFiber_ext
  · apply poly1_ext; intro i
    change altSum R (fun r => (skewSection R b).val (i - r) (r + 1) 0 0) i = b.eu.val i
    exact altSum_zero_tail R _ i (fun r hr _ => by
      cases r with
      | zero => omega
      | succ r' => rfl)
  · intro k; apply poly1_ext; intro i; rfl
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero => rfl
    | succ l' =>
      change altSum R (fun r => (skewSection R b).val (i - r) r 0 (l' + 1)) i = (b.ez (l' + 1)).val i
      exact altSum_zero_tail R _ i (fun r hr _ => by
        cases r with
        | zero => omega
        | succ r' => cases r' <;> rfl)

private lemma skewNormalForm_add {K : Type} (R : CommRingData K) (f g : Poly4 K R)
    (hf : skewNormalForm R f = FreeFiber.zero R) (hg : skewNormalForm R g = FreeFiber.zero R) :
    skewNormalForm R (Poly4.add R f g) = FreeFiber.zero R := by
  have hfu : ∀ i, (skewNormalForm R f).eu.val i = R.zero := fun i => congrArg (fun b => b.eu.val i) hf
  have hgu : ∀ i, (skewNormalForm R g).eu.val i = R.zero := fun i => congrArg (fun b => b.eu.val i) hg
  have hfy : ∀ k i, ((skewNormalForm R f).ey k).val i = R.zero := fun k i => congrArg (fun b => (b.ey k).val i) hf
  have hgy : ∀ k i, ((skewNormalForm R g).ey k).val i = R.zero := fun k i => congrArg (fun b => (b.ey k).val i) hg
  have hfz : ∀ l i, ((skewNormalForm R f).ez l).val i = R.zero := fun l i => congrArg (fun b => (b.ez l).val i) hf
  have hgz : ∀ l i, ((skewNormalForm R g).ez l).val i = R.zero := fun l i => congrArg (fun b => (b.ez l).val i) hg
  apply freeFiber_ext
  · apply poly1_ext; intro i
    change altSum R (fun r => R.add (f.val (i - r) (r + 1) 0 0) (g.val (i - r) (r + 1) 0 0)) i = R.zero
    rw [altSum_add]
    exact ((congrArg (fun t => R.add t _) (hfu i)).trans (congrArg (R.add R.zero) (hgu i))).trans (R.zero_add R.zero)
  · intro k; apply poly1_ext; intro i
    change R.add (f.val i 0 (k + 1) 0) (g.val i 0 (k + 1) 0) = R.zero
    exact ((congrArg (fun t => R.add t _) (hfy k i)).trans (congrArg (R.add R.zero) (hgy k i))).trans (R.zero_add R.zero)
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero =>
      change R.add (f.val i 0 0 0) (g.val i 0 0 0) = R.zero
      exact ((congrArg (fun t => R.add t _) (hfz 0 i)).trans (congrArg (R.add R.zero) (hgz 0 i))).trans (R.zero_add R.zero)
    | succ l' =>
      change altSum R (fun r => R.add (f.val (i - r) r 0 (l' + 1)) (g.val (i - r) r 0 (l' + 1))) i = R.zero
      rw [altSum_add]
      exact ((congrArg (fun t => R.add t _) (hfz (l' + 1) i)).trans (congrArg (R.add R.zero) (hgz (l' + 1) i))).trans (R.zero_add R.zero)

private lemma skewNormalForm_mulX_mulU {K : Type} (R : CommRingData K) (a : Poly4 K R) :
    skewNormalForm R (Poly4.mulX R (Poly4.mulU R a)) = FreeFiber.zero R := by
  apply freeFiber_ext
  · apply poly1_ext; intro i
    change altSum R (fun r => R.add ((Poly4.mulU R (Poly4.mulU R a)).val (i - r) (r + 1) 0 0)
        ((Poly4.mulT R (Poly4.mulU R a)).val (i - r) (r + 1) 0 0)) i = R.zero
    let g : Nat → K := fun r =>
      if r = 0 then R.zero
      else if r ≤ i then a.val (i - r) (r - 1) 0 0
      else R.zero
    have hcongr : altSum R (fun r => R.add ((Poly4.mulU R (Poly4.mulU R a)).val (i - r) (r + 1) 0 0)
        ((Poly4.mulT R (Poly4.mulU R a)).val (i - r) (r + 1) 0 0)) i =
        altSum R (fun r => R.add (g r) (g (r + 1))) i := by
      apply altSum_congr; intro r hr
      congr 1
      · cases r with
        | zero => rfl
        | succ r' =>
          dsimp only [g]
          rw [if_neg (Nat.succ_ne_zero r'), if_pos hr]; rfl
      · dsimp only [g]
        rw [if_neg (Nat.succ_ne_zero r)]
        by_cases hri : r + 1 ≤ i
        · rw [if_pos hri]
          have hsub : i - r = (i - (r + 1)) + 1 := by omega
          rw [hsub]; rfl
        · rw [if_neg hri]
          have hsub : i - r = 0 := by omega
          rw [hsub]; rfl
    rw [hcongr, altSum_telescope]
    have hg0 : g 0 = R.zero := rfl
    have hgn : g (i + 1) = R.zero := by
      dsimp only [g]; rw [if_neg (Nat.succ_ne_zero i), if_neg (by omega)]
    rw [hg0, hgn]
    split
    · exact R.zero_add R.zero
    · unfold CommRingData.sub; rw [ring_neg_zero, R.zero_add]
  · intro k; apply poly1_ext; intro i
    change R.add R.zero ((Poly4.mulT R (Poly4.mulU R a)).val i 0 (k + 1) 0) = R.zero
    cases i <;> exact R.zero_add R.zero
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero =>
      change R.add R.zero ((Poly4.mulT R (Poly4.mulU R a)).val i 0 0 0) = R.zero
      cases i <;> exact R.zero_add R.zero
    | succ l' =>
      change altSum R (fun r => R.add ((Poly4.mulU R (Poly4.mulU R a)).val (i - r) r 0 (l' + 1))
          ((Poly4.mulT R (Poly4.mulU R a)).val (i - r) r 0 (l' + 1))) i = R.zero
      let g : Nat → K := fun r =>
        if r ≤ 1 then R.zero
        else if r ≤ i then a.val (i - r) (r - 2) 0 (l' + 1)
        else R.zero
      have hcongr : altSum R (fun r => R.add ((Poly4.mulU R (Poly4.mulU R a)).val (i - r) r 0 (l' + 1))
          ((Poly4.mulT R (Poly4.mulU R a)).val (i - r) r 0 (l' + 1))) i =
          altSum R (fun r => R.add (g r) (g (r + 1))) i := by
        apply altSum_congr; intro r hr
        congr 1
        · match r with
          | 0 => rfl
          | 1 => rfl
          | r' + 2 =>
            dsimp only [g]
            rw [if_neg (by omega), if_pos hr]; rfl
        · match r with
          | 0 =>
            dsimp only [g]; rw [if_pos (by omega)]
            cases i <;> rfl
          | r' + 1 =>
            dsimp only [g]; rw [if_neg (by omega)]
            by_cases hri : r' + 2 ≤ i
            · rw [if_pos hri]
              have hsub : i - (r' + 1) = (i - (r' + 2)) + 1 := by omega
              rw [hsub]; rfl
            · rw [if_neg hri]
              have hsub : i - (r' + 1) = 0 := by omega
              rw [hsub]; rfl
      rw [hcongr, altSum_telescope]
      have hg0 : g 0 = R.zero := rfl
      have hgn : g (i + 1) = R.zero := by
        dsimp only [g]
        by_cases h1 : i + 1 ≤ 1
        · rw [if_pos h1]
        · rw [if_neg h1, if_neg (by omega)]
      rw [hg0, hgn]
      split
      · exact R.zero_add R.zero
      · unfold CommRingData.sub; rw [ring_neg_zero, R.zero_add]

private lemma skewNormalForm_mulX_mulZ {K : Type} (R : CommRingData K) (b : Poly4 K R) :
    skewNormalForm R (Poly4.mulX R (Poly4.mulZ R b)) = FreeFiber.zero R := by
  apply freeFiber_ext
  · apply poly1_ext; intro i
    apply altSum_zero; intro r _
    change R.add ((Poly4.mulU R (Poly4.mulZ R b)).val (i - r) (r + 1) 0 0)
        ((Poly4.mulT R (Poly4.mulZ R b)).val (i - r) (r + 1) 0 0) = R.zero
    cases i - r <;> exact R.zero_add R.zero
  · intro k; apply poly1_ext; intro i
    change R.add R.zero ((Poly4.mulT R (Poly4.mulZ R b)).val i 0 (k + 1) 0) = R.zero
    cases i <;> exact R.zero_add R.zero
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero =>
      change R.add R.zero ((Poly4.mulT R (Poly4.mulZ R b)).val i 0 0 0) = R.zero
      cases i <;> exact R.zero_add R.zero
    | succ l' =>
      change altSum R (fun r => R.add ((Poly4.mulU R (Poly4.mulZ R b)).val (i - r) r 0 (l' + 1))
          ((Poly4.mulT R (Poly4.mulZ R b)).val (i - r) r 0 (l' + 1))) i = R.zero
      let g : Nat → K := fun r =>
        if r = 0 then R.zero
        else if r ≤ i then b.val (i - r) (r - 1) 0 l'
        else R.zero
      have hcongr : altSum R (fun r => R.add ((Poly4.mulU R (Poly4.mulZ R b)).val (i - r) r 0 (l' + 1))
          ((Poly4.mulT R (Poly4.mulZ R b)).val (i - r) r 0 (l' + 1))) i =
          altSum R (fun r => R.add (g r) (g (r + 1))) i := by
        apply altSum_congr; intro r hr
        congr 1
        · cases r with
          | zero => rfl
          | succ r' =>
            dsimp only [g]
            rw [if_neg (Nat.succ_ne_zero r'), if_pos hr]; rfl
        · dsimp only [g]
          rw [if_neg (Nat.succ_ne_zero r)]
          by_cases hri : r + 1 ≤ i
          · rw [if_pos hri]
            have hsub : i - r = (i - (r + 1)) + 1 := by omega
            rw [hsub]; rfl
          · rw [if_neg hri]
            have hsub : i - r = 0 := by omega
            rw [hsub]; rfl
      rw [hcongr, altSum_telescope]
      have hg0 : g 0 = R.zero := rfl
      have hgn : g (i + 1) = R.zero := by
        dsimp only [g]; rw [if_neg (Nat.succ_ne_zero i), if_neg (by omega)]
      rw [hg0, hgn]
      split
      · exact R.zero_add R.zero
      · unfold CommRingData.sub; rw [ring_neg_zero, R.zero_add]

private lemma skewNormalForm_mulY_mulU {K : Type} (R : CommRingData K) (c : Poly4 K R) :
    skewNormalForm R (Poly4.mulY R (Poly4.mulU R c)) = FreeFiber.zero R := by
  apply freeFiber_ext
  · apply poly1_ext; intro i
    exact altSum_zero R _ i (fun _ _ => rfl)
  · intro k; apply poly1_ext; intro i; rfl
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero => rfl
    | succ l' => exact altSum_zero R _ i (fun _ _ => rfl)

private lemma skewNormalForm_mulY_mulZ {K : Type} (R : CommRingData K) (d : Poly4 K R) :
    skewNormalForm R (Poly4.mulY R (Poly4.mulZ R d)) = FreeFiber.zero R := by
  apply freeFiber_ext
  · apply poly1_ext; intro i
    exact altSum_zero R _ i (fun _ _ => rfl)
  · intro k; apply poly1_ext; intro i; rfl
  · intro l; apply poly1_ext; intro i
    cases l with
    | zero => rfl
    | succ l' => exact altSum_zero R _ i (fun _ _ => rfl)

private lemma inSkewIdeal_iff {K : Type} (R : CommRingData K) (f : Poly4 K R) :
    InSkewIdeal R f ↔ skewNormalForm R f = FreeFiber.zero R := by
  constructor
  · rintro ⟨v, rfl⟩
    unfold skewD1
    exact skewNormalForm_add R _ _
      (skewNormalForm_add R _ _ (skewNormalForm_mulX_mulU R v.1) (skewNormalForm_mulX_mulZ R v.2.1))
      (skewNormalForm_add R _ _ (skewNormalForm_mulY_mulU R v.2.2.1) (skewNormalForm_mulY_mulZ R v.2.2.2))
  · intro hf
    rcases f.property with ⟨N, hN⟩
    have hfu : ∀ i, altSum R (fun r => f.val (i - r) (r + 1) 0 0) i = R.zero :=
      fun i => congrArg (fun b => b.eu.val i) hf
    have hfy : ∀ k i, f.val i 0 (k + 1) 0 = R.zero :=
      fun k i => congrArg (fun b => (b.ey k).val i) hf
    have hfz0 : ∀ i, f.val i 0 0 0 = R.zero :=
      fun i => congrArg (fun b => (b.ez 0).val i) hf
    have hfz : ∀ l' i, altSum R (fun r => f.val (i - r) r 0 (l' + 1)) i = R.zero :=
      fun l' i => congrArg (fun b => (b.ez (l' + 1)).val i) hf
    -- Explicit witnesses `v1, v2, v3, v4` such that `skewD1 R (v1, v2, v3, v4) = f`:
    let v1 : Poly4 K R :=
      ⟨fun i j k l =>
        match k, l with
        | 0, 0 => altSum R (fun r => f.val (i - r) (j + 2 + r) 0 0) i
        | _, _ => R.zero, by
        refine ⟨N + N, fun i j k l h => ?_⟩
        cases k with
        | succ _ => rfl
        | zero =>
          cases l with
          | succ _ => rfl
          | zero =>
            apply altSum_zero; intro r hr
            apply hN
            rcases h with h | h | h | h
            · by_cases h1 : N ≤ j + 2 + r
              · exact Or.inr (Or.inl h1)
              · exact Or.inl (by omega)
            · exact Or.inr (Or.inl (by omega))
            · omega
            · omega⟩
    let v2 : Poly4 K R :=
      ⟨fun i j k l =>
        match k with
        | 0 => altSum R (fun r => f.val (i - r) (j + 1 + r) 0 (l + 1)) i
        | _ + 1 => R.zero, by
        refine ⟨N + N, fun i j k l h => ?_⟩
        cases k with
        | succ _ => rfl
        | zero =>
          apply altSum_zero; intro r hr
          apply hN
          rcases h with h | h | h | h
          · by_cases h1 : N ≤ j + 1 + r
            · exact Or.inr (Or.inl h1)
            · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · omega
          · exact Or.inr (Or.inr (Or.inr (by omega)))⟩
    let v3 : Poly4 K R :=
      ⟨fun i j k l =>
        match l with
        | 0 => f.val i (j + 1) (k + 1) 0
        | _ + 1 => R.zero, by
        refine ⟨N, fun i j k l h => ?_⟩
        cases l with
        | succ _ => rfl
        | zero =>
          apply hN
          rcases h with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr h))⟩
    let v4 : Poly4 K R :=
      ⟨fun i j k l => f.val i j (k + 1) (l + 1), by
        refine ⟨N, fun i j k l h => ?_⟩
        apply hN
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))⟩
    refine ⟨(v1, v2, v3, v4), poly4_ext fun i j k l => ?_⟩
    cases k with
    | succ k' =>
      -- `k ≥ 1`: `v1` and `v2` vanish; `v3` handles `l = 0, j ≥ 1`, `v4` handles `l ≥ 1`.
      have h10 : (Poly4.mulX R (Poly4.mulU R v1)).val i j (k' + 1) l = R.zero := by
        change R.add ((Poly4.mulU R (Poly4.mulU R v1)).val i j (k' + 1) l)
          ((Poly4.mulT R (Poly4.mulU R v1)).val i j (k' + 1) l) = R.zero
        cases j with
        | zero => cases i <;> exact R.zero_add R.zero
        | succ j' => cases j' <;> cases i <;> exact R.zero_add R.zero
      have h20 : (Poly4.mulX R (Poly4.mulZ R v2)).val i j (k' + 1) l = R.zero := by
        change R.add ((Poly4.mulU R (Poly4.mulZ R v2)).val i j (k' + 1) l)
          ((Poly4.mulT R (Poly4.mulZ R v2)).val i j (k' + 1) l) = R.zero
        cases l <;> cases j <;> cases i <;> exact R.zero_add R.zero
      change R.add (R.add ((Poly4.mulX R (Poly4.mulU R v1)).val i j (k' + 1) l)
          ((Poly4.mulX R (Poly4.mulZ R v2)).val i j (k' + 1) l))
        (R.add ((Poly4.mulY R (Poly4.mulU R v3)).val i j (k' + 1) l)
          ((Poly4.mulY R (Poly4.mulZ R v4)).val i j (k' + 1) l)) = f.val i j (k' + 1) l
      rw [h10, h20, R.zero_add, R.zero_add]
      cases l with
      | succ l' =>
        have h30 : (Poly4.mulY R (Poly4.mulU R v3)).val i j (k' + 1) (l' + 1) = R.zero := by
          cases j <;> rfl
        rw [h30, R.zero_add]; rfl
      | zero =>
        have h40 : (Poly4.mulY R (Poly4.mulZ R v4)).val i j (k' + 1) 0 = R.zero := rfl
        rw [h40, R.add_zero]
        cases j with
        | zero => exact (hfy k' i).symm
        | succ j' => rfl
    | zero =>
      -- `k = 0`: `v3` and `v4` vanish; `v1` handles `l = 0`, `v2` handles `l ≥ 1`.
      change R.add (R.add ((Poly4.mulX R (Poly4.mulU R v1)).val i j 0 l)
          ((Poly4.mulX R (Poly4.mulZ R v2)).val i j 0 l))
        (R.add R.zero R.zero) = f.val i j 0 l
      rw [R.zero_add, R.add_zero]
      cases l with
      | zero =>
        have h20 : (Poly4.mulX R (Poly4.mulZ R v2)).val i j 0 0 = R.zero := by
          change R.add ((Poly4.mulU R (Poly4.mulZ R v2)).val i j 0 0)
            ((Poly4.mulT R (Poly4.mulZ R v2)).val i j 0 0) = R.zero
          cases j <;> cases i <;> exact R.zero_add R.zero
        rw [h20, R.add_zero]
        match j with
        | 0 =>
          change R.add R.zero ((Poly4.mulT R (Poly4.mulU R v1)).val i 0 0 0) = f.val i 0 0 0
          rw [hfz0 i]; cases i <;> exact R.zero_add R.zero
        | 1 =>
          change R.add R.zero ((Poly4.mulT R (Poly4.mulU R v1)).val i 1 0 0) = f.val i 1 0 0
          rw [R.zero_add]
          cases i with
          | zero => exact (hfu 0).symm
          | succ i' =>
            change altSum R (fun r => f.val (i' - r) (0 + 2 + r) 0 0) i' = f.val (i' + 1) 1 0 0
            have hsh := altSum_shift R (fun r => f.val (i' + 1 - r) (r + 1) 0 0) i'
            rw [hfu (i' + 1)] at hsh
            have hcongr : altSum R (fun r => f.val (i' + 1 - (r + 1)) (r + 1 + 1) 0 0) i' =
                altSum R (fun r => f.val (i' - r) (0 + 2 + r) 0 0) i' := by
              apply altSum_congr; intro r _
              have h1 : i' + 1 - (r + 1) = i' - r := by omega
              have h2 : r + 1 + 1 = 0 + 2 + r := by omega
              rw [h1, h2]
            rw [hcongr] at hsh
            have hinv := congrArg (R.add (altSum R (fun r => f.val (i' - r) (0 + 2 + r) 0 0) i')) hsh
            rw [R.add_comm (f.val (i' + 1 - 0) (0 + 1) 0 0), ← R.add_assoc, R.add_neg,
                R.zero_add, R.add_zero] at hinv
            exact hinv.symm
        | j' + 2 =>
          change R.add (altSum R (fun r => f.val (i - r) (j' + 2 + r) 0 0) i)
            ((Poly4.mulT R (Poly4.mulU R v1)).val i (j' + 2) 0 0) = f.val i (j' + 2) 0 0
          cases i with
          | zero => exact R.add_zero _
          | succ i' =>
            change R.add (altSum R (fun r => f.val (i' + 1 - r) (j' + 2 + r) 0 0) (i' + 1))
              (altSum R (fun r => f.val (i' - r) (j' + 1 + 2 + r) 0 0) i') = f.val (i' + 1) (j' + 2) 0 0
            have hsh := altSum_shift R (fun r => f.val (i' + 1 - r) (j' + 2 + r) 0 0) i'
            have hcongr : altSum R (fun r => f.val (i' + 1 - (r + 1)) (j' + 2 + (r + 1)) 0 0) i' =
                altSum R (fun r => f.val (i' - r) (j' + 1 + 2 + r) 0 0) i' := by
              apply altSum_congr; intro r _
              have h1 : i' + 1 - (r + 1) = i' - r := by omega
              have h2 : j' + 2 + (r + 1) = j' + 1 + 2 + r := by omega
              rw [h1, h2]
            rw [hcongr] at hsh
            rw [← hsh, R.add_assoc, ring_add_left_neg, R.add_zero]; rfl
      | succ l' =>
        have h10 : (Poly4.mulX R (Poly4.mulU R v1)).val i j 0 (l' + 1) = R.zero := by
          change R.add ((Poly4.mulU R (Poly4.mulU R v1)).val i j 0 (l' + 1))
            ((Poly4.mulT R (Poly4.mulU R v1)).val i j 0 (l' + 1)) = R.zero
          cases j with
          | zero => cases i <;> exact R.zero_add R.zero
          | succ j' => cases j' <;> cases i <;> exact R.zero_add R.zero
        rw [h10, R.zero_add]
        cases j with
        | zero =>
          change R.add R.zero ((Poly4.mulT R (Poly4.mulZ R v2)).val i 0 0 (l' + 1)) = f.val i 0 0 (l' + 1)
          rw [R.zero_add]
          cases i with
          | zero => exact (hfz l' 0).symm
          | succ i' =>
            change altSum R (fun r => f.val (i' - r) (0 + 1 + r) 0 (l' + 1)) i' = f.val (i' + 1) 0 0 (l' + 1)
            have hsh := altSum_shift R (fun r => f.val (i' + 1 - r) r 0 (l' + 1)) i'
            rw [hfz l' (i' + 1)] at hsh
            have hcongr : altSum R (fun r => f.val (i' + 1 - (r + 1)) (r + 1) 0 (l' + 1)) i' =
                altSum R (fun r => f.val (i' - r) (0 + 1 + r) 0 (l' + 1)) i' := by
              apply altSum_congr; intro r _
              have h1 : i' + 1 - (r + 1) = i' - r := by omega
              have h2 : r + 1 = 0 + 1 + r := by omega
              rw [h1, h2]
            rw [hcongr] at hsh
            have hinv := congrArg (R.add (altSum R (fun r => f.val (i' - r) (0 + 1 + r) 0 (l' + 1)) i')) hsh
            rw [R.add_comm (f.val (i' + 1 - 0) 0 0 (l' + 1)), ← R.add_assoc, R.add_neg,
                R.zero_add, R.add_zero] at hinv
            exact hinv.symm
        | succ j' =>
          change R.add (altSum R (fun r => f.val (i - r) (j' + 1 + r) 0 (l' + 1)) i)
            ((Poly4.mulT R (Poly4.mulZ R v2)).val i (j' + 1) 0 (l' + 1)) = f.val i (j' + 1) 0 (l' + 1)
          cases i with
          | zero => exact R.add_zero _
          | succ i' =>
            change R.add (altSum R (fun r => f.val (i' + 1 - r) (j' + 1 + r) 0 (l' + 1)) (i' + 1))
              (altSum R (fun r => f.val (i' - r) (j' + 1 + 1 + r) 0 (l' + 1)) i') = f.val (i' + 1) (j' + 1) 0 (l' + 1)
            have hsh := altSum_shift R (fun r => f.val (i' + 1 - r) (j' + 1 + r) 0 (l' + 1)) i'
            have hcongr : altSum R (fun r => f.val (i' + 1 - (r + 1)) (j' + 1 + (r + 1)) 0 (l' + 1)) i' =
                altSum R (fun r => f.val (i' - r) (j' + 1 + 1 + r) 0 (l' + 1)) i' := by
              apply altSum_congr; intro r _
              have h1 : i' + 1 - (r + 1) = i' - r := by omega
              have h2 : j' + 1 + (r + 1) = j' + 1 + 1 + r := by omega
              rw [h1, h2]
            rw [hcongr] at hsh
            rw [← hsh, R.add_assoc, ring_add_left_neg, R.add_zero]; rfl

private lemma inSkewIdeal_mulT_cancel {K : Type} (R : CommRingData K) (f : Poly4 K R)
    (h : InSkewIdeal R (Poly4.mulT R f)) : InSkewIdeal R f := by
  rw [inSkewIdeal_iff] at h ⊢
  rw [skewNormalForm_mulT] at h
  apply freeFiber_ext
  · apply poly1_ext; intro i
    exact congrArg (fun b => b.eu.val (i + 1)) h
  · intro k; apply poly1_ext; intro i
    exact congrArg (fun b => (b.ey k).val (i + 1)) h
  · intro l; apply poly1_ext; intro i
    exact congrArg (fun b => (b.ez l).val (i + 1)) h

/-! ### Part 2b: Exactness of the length-3 free resolution -/

private lemma poly4_mulY_inj {K : Type} (R : CommRingData K) {a b : Poly4 K R}
    (h : Poly4.mulY R a = Poly4.mulY R b) : a = b :=
  poly4_ext fun i j k l => congrArg (fun p : Poly4 K R => p.val i j (k + 1) l) h

private lemma poly4_reg_YZ {K : Type} (R : CommRingData K) {a b : Poly4 K R}
    (h : Poly4.add R (Poly4.mulZ R a) (Poly4.mulY R b) = Poly4.zero R) :
    ∃ q : Poly4 K R, a = Poly4.mulY R q ∧ b = Poly4.neg R (Poly4.mulZ R q) := by
  let q : Poly4 K R := ⟨fun i j k l => a.val i j (k + 1) l, by
    rcases a.property with ⟨N, ha⟩
    refine ⟨N, fun i j k l hh => ha i j (k + 1) l (by
      rcases hh with hh | hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr hh)))⟩⟩
  have ha : a = Poly4.mulY R q := poly4_ext fun i j k l => by
    cases k with
    | succ k' => rfl
    | zero =>
      have h0 := congrArg (fun p : Poly4 K R => p.val i j 0 (l + 1)) h
      change R.add (a.val i j 0 l) R.zero = R.zero at h0
      rw [R.add_zero] at h0; exact h0
  have hb : b = Poly4.neg R (Poly4.mulZ R q) := poly4_ext fun i j k l => by
    have h1 := congrArg (fun p : Poly4 K R => p.val i j (k + 1) l) h
    rw [ha] at h1
    cases l with
    | zero =>
      change R.add R.zero (b.val i j k 0) = R.zero at h1
      rw [R.zero_add] at h1
      exact h1.trans (ring_neg_zero R).symm
    | succ l' =>
      change R.add (q.val i j k l') (b.val i j k (l' + 1)) = R.zero at h1
      have h2 := congrArg (R.add (R.neg (q.val i j k l'))) h1
      rw [← R.add_assoc, ring_add_left_neg, R.zero_add, R.add_zero] at h2
      exact h2
  exact ⟨q, ha, hb⟩

private lemma poly4_reg_UZ {K : Type} (R : CommRingData K) {a b : Poly4 K R}
    (h : Poly4.add R (Poly4.mulU R a) (Poly4.mulZ R b) = Poly4.zero R) :
    ∃ q : Poly4 K R, a = Poly4.mulZ R q ∧ b = Poly4.neg R (Poly4.mulU R q) := by
  let q : Poly4 K R := ⟨fun i j k l => a.val i j k (l + 1), by
    rcases a.property with ⟨N, ha⟩
    refine ⟨N, fun i j k l hh => ha i j k (l + 1) (by
      rcases hh with hh | hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr (Or.inl hh))
      · exact Or.inr (Or.inr (Or.inr (by omega))))⟩⟩
  have ha : a = Poly4.mulZ R q := poly4_ext fun i j k l => by
    cases l with
    | succ l' => rfl
    | zero =>
      have h0 := congrArg (fun p : Poly4 K R => p.val i (j + 1) k 0) h
      change R.add (a.val i j k 0) R.zero = R.zero at h0
      rw [R.add_zero] at h0; exact h0
  have hb : b = Poly4.neg R (Poly4.mulU R q) := poly4_ext fun i j k l => by
    have h1 := congrArg (fun p : Poly4 K R => p.val i j k (l + 1)) h
    rw [ha] at h1
    cases j with
    | zero =>
      change R.add R.zero (b.val i 0 k l) = R.zero at h1
      rw [R.zero_add] at h1
      exact h1.trans (ring_neg_zero R).symm
    | succ j' =>
      change R.add (q.val i j' k l) (b.val i (j' + 1) k l) = R.zero at h1
      have h2 := congrArg (R.add (R.neg (q.val i j' k l))) h1
      rw [← R.add_assoc, ring_add_left_neg, R.zero_add, R.add_zero] at h2
      exact h2
  exact ⟨q, ha, hb⟩

private lemma poly4_reg_XY {K : Type} (R : CommRingData K) {a b : Poly4 K R}
    (h : Poly4.add R (Poly4.mulX R a) (Poly4.mulY R b) = Poly4.zero R) :
    ∃ q : Poly4 K R, a = Poly4.mulY R q ∧ b = Poly4.neg R (Poly4.mulX R q) := by
  have ha0 : ∀ i j l, a.val i j 0 l = R.zero := by
    intro i j l
    induction i generalizing j with
    | zero =>
      have h0 := congrArg (fun p : Poly4 K R => p.val 0 (j + 1) 0 l) h
      change R.add (R.add (a.val 0 j 0 l) R.zero) R.zero = R.zero at h0
      rw [R.add_zero, R.add_zero] at h0; exact h0
    | succ i' ih =>
      have h1 := congrArg (fun p : Poly4 K R => p.val (i' + 1) (j + 1) 0 l) h
      change R.add (R.add (a.val (i' + 1) j 0 l) (a.val i' (j + 1) 0 l)) R.zero = R.zero at h1
      rw [ih (j + 1), R.add_zero, R.add_zero] at h1; exact h1
  let q : Poly4 K R := ⟨fun i j k l => a.val i j (k + 1) l, by
    rcases a.property with ⟨N, ha⟩
    refine ⟨N, fun i j k l hh => ha i j (k + 1) l (by
      rcases hh with hh | hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr hh)))⟩⟩
  have ha : a = Poly4.mulY R q := poly4_ext fun i j k l => by
    cases k with
    | zero => exact ha0 i j l
    | succ k' => rfl
  have hb : b = Poly4.neg R (Poly4.mulX R q) := poly4_ext fun i j k l => by
    have h1 := congrArg (fun p : Poly4 K R => p.val i j (k + 1) l) h
    rw [ha] at h1
    have hxy : (Poly4.mulX R (Poly4.mulY R q)).val i j (k + 1) l = (Poly4.mulX R q).val i j k l := by
      change R.add ((Poly4.mulU R (Poly4.mulY R q)).val i j (k + 1) l)
        ((Poly4.mulT R (Poly4.mulY R q)).val i j (k + 1) l) =
        R.add ((Poly4.mulU R q).val i j k l) ((Poly4.mulT R q).val i j k l)
      cases j <;> cases i <;> rfl
    change R.add ((Poly4.mulX R (Poly4.mulY R q)).val i j (k + 1) l) (b.val i j k l) = R.zero at h1
    rw [hxy] at h1
    have h2 := congrArg (R.add (R.neg ((Poly4.mulX R q).val i j k l))) h1
    rw [← R.add_assoc, ring_add_left_neg, R.zero_add, R.add_zero] at h2
    exact h2
  exact ⟨q, ha, hb⟩

private lemma skewD3_inj {K : Type} (R : CommRingData K) (q1 q2 : Poly4 K R)
    (h : skewD3 R q1 = skewD3 R q2) : q1 = q2 :=
  poly4_mulY_inj R (congrArg Prod.fst h)

private lemma skewD2_exact {K : Type} (R : CommRingData K) (p : Poly4Vec4 K R) :
    skewD2 R p = (poly4Vec4AbGroup R).zero ↔ ∃ q, skewD3 R q = p := by
  constructor
  · intro h
    have h1 : Poly4.add R (Poly4.mulZ R p.1) (Poly4.mulY R p.2.2.1) = Poly4.zero R := congrArg Prod.fst h
    have h2 : Poly4.add R (Poly4.neg R (Poly4.mulU R p.1)) (Poly4.mulY R p.2.2.2) = Poly4.zero R :=
      congrArg (fun v => v.2.1) h
    have h3 : Poly4.add R (Poly4.mulZ R p.2.1) (Poly4.neg R (Poly4.mulX R p.2.2.1)) = Poly4.zero R :=
      congrArg (fun v => v.2.2.1) h
    obtain ⟨q, hp1, hp3⟩ := poly4_reg_YZ R h1
    have hp4 : p.2.2.2 = Poly4.mulU R q := poly4_ext fun i j k l => by
      have h2' := congrArg (fun f : Poly4 K R => f.val i j (k + 1) l) h2
      rw [hp1] at h2'
      cases j with
      | zero =>
        change R.add (R.neg R.zero) (p.2.2.2.val i 0 k l) = R.zero at h2'
        rw [ring_neg_zero, R.zero_add] at h2'; exact h2'
      | succ j' =>
        change R.add (R.neg (q.val i j' k l)) (p.2.2.2.val i (j' + 1) k l) = R.zero at h2'
        have h4 := congrArg (R.add (q.val i j' k l)) h2'
        rw [← R.add_assoc, R.add_neg, R.zero_add, R.add_zero] at h4
        exact h4
    have hp2 : p.2.1 = Poly4.neg R (Poly4.mulX R q) := poly4_ext fun i j k l => by
      have h3' := congrArg (fun f : Poly4 K R => f.val i j k (l + 1)) h3
      rw [hp3] at h3'
      have hxz : (Poly4.neg R (Poly4.mulX R (Poly4.neg R (Poly4.mulZ R q)))).val i j k (l + 1) =
          (Poly4.mulX R q).val i j k l := by
        change R.neg (R.add ((Poly4.mulU R (Poly4.neg R (Poly4.mulZ R q))).val i j k (l + 1))
          ((Poly4.mulT R (Poly4.neg R (Poly4.mulZ R q))).val i j k (l + 1))) =
          R.add ((Poly4.mulU R q).val i j k l) ((Poly4.mulT R q).val i j k l)
        cases j with
        | zero =>
          cases i with
          | zero =>
            change R.neg (R.add R.zero R.zero) = R.add R.zero R.zero
            rw [R.zero_add, ring_neg_zero]
          | succ i' =>
            change R.neg (R.add R.zero (R.neg (q.val i' 0 k l))) = R.add R.zero (q.val i' 0 k l)
            rw [R.zero_add, R.zero_add, ring_neg_neg]
        | succ j' =>
          cases i with
          | zero =>
            change R.neg (R.add (R.neg (q.val 0 j' k l)) R.zero) = R.add (q.val 0 j' k l) R.zero
            rw [R.add_zero, R.add_zero, ring_neg_neg]
          | succ i' =>
            change R.neg (R.add (R.neg (q.val (i' + 1) j' k l)) (R.neg (q.val i' (j' + 1) k l))) =
              R.add (q.val (i' + 1) j' k l) (q.val i' (j' + 1) k l)
            rw [ring_neg_add, ring_neg_neg, ring_neg_neg]
      change R.add (p.2.1.val i j k l) ((Poly4.neg R (Poly4.mulX R (Poly4.neg R (Poly4.mulZ R q)))).val i j k (l + 1)) = R.zero at h3'
      rw [hxz] at h3'
      have h4 := congrArg (R.add (R.neg ((Poly4.mulX R q).val i j k l))) h3'
      rw [R.add_comm (p.2.1.val i j k l), ← R.add_assoc, ring_add_left_neg, R.zero_add, R.add_zero] at h4
      exact h4
    exact ⟨q, Prod.ext hp1.symm (Prod.ext hp2.symm (Prod.ext hp3.symm hp4.symm))⟩
  · rintro ⟨q, rfl⟩
    refine Prod.ext (poly4_ext fun i j k l => ?_)
      (Prod.ext (poly4_ext fun i j k l => ?_)
        (Prod.ext (poly4_ext fun i j k l => ?_)
          (poly4_ext fun i j k l => ?_)))
    · change R.add ((Poly4.mulZ R (Poly4.mulY R q)).val i j k l) ((Poly4.mulY R (Poly4.neg R (Poly4.mulZ R q))).val i j k l) = R.zero
      cases l with
      | zero =>
        cases k with
        | zero => exact (by change R.add R.zero R.zero = R.zero; exact R.zero_add R.zero)
        | succ _ => exact (by change R.add R.zero (R.neg R.zero) = R.zero; rw [ring_neg_zero, R.zero_add])
      | succ l' =>
        cases k with
        | zero => exact (by change R.add R.zero R.zero = R.zero; exact R.zero_add R.zero)
        | succ k' => exact R.add_neg (q.val i j k' l')
    · change R.add (R.neg ((Poly4.mulU R (Poly4.mulY R q)).val i j k l)) ((Poly4.mulY R (Poly4.mulU R q)).val i j k l) = R.zero
      cases j with
      | zero => cases k <;> exact (by change R.add (R.neg R.zero) R.zero = R.zero; rw [ring_neg_zero, R.zero_add])
      | succ j' =>
        cases k with
        | zero => exact (by change R.add (R.neg R.zero) R.zero = R.zero; rw [ring_neg_zero, R.zero_add])
        | succ k' => exact ring_add_left_neg R (q.val i j' k' l)
    · change R.add ((Poly4.mulZ R (Poly4.neg R (Poly4.mulX R q))).val i j k l)
        (R.neg ((Poly4.mulX R (Poly4.neg R (Poly4.mulZ R q))).val i j k l)) = R.zero
      cases l with
      | zero =>
        cases j with
        | zero =>
          cases i with
          | zero => exact (by change R.add R.zero (R.neg (R.add R.zero R.zero)) = R.zero; rw [R.zero_add, R.zero_add, ring_neg_zero])
          | succ _ => exact (by change R.add R.zero (R.neg (R.add R.zero (R.neg R.zero))) = R.zero; rw [ring_neg_zero, R.zero_add, R.zero_add, ring_neg_zero])
        | succ _ =>
          cases i with
          | zero => exact (by change R.add R.zero (R.neg (R.add (R.neg R.zero) R.zero)) = R.zero; rw [ring_neg_zero, R.zero_add, R.zero_add, ring_neg_zero])
          | succ _ => exact (by change R.add R.zero (R.neg (R.add (R.neg R.zero) (R.neg R.zero))) = R.zero; rw [ring_neg_zero, R.zero_add, R.zero_add, ring_neg_zero])
      | succ l' =>
        cases j with
        | zero =>
          cases i with
          | zero => exact (by change R.add (R.neg (R.add R.zero R.zero)) (R.neg (R.add R.zero R.zero)) = R.zero; rw [R.zero_add, ring_neg_zero, R.zero_add])
          | succ i' =>
            change R.add (R.neg (R.add R.zero (q.val i' 0 k l'))) (R.neg (R.add R.zero (R.neg (q.val i' 0 k l')))) = R.zero
            rw [R.zero_add, R.zero_add, ring_neg_neg, ring_add_left_neg]
        | succ j' =>
          cases i with
          | zero =>
            change R.add (R.neg (R.add (q.val 0 j' k l') R.zero)) (R.neg (R.add (R.neg (q.val 0 j' k l')) R.zero)) = R.zero
            rw [R.add_zero, R.add_zero, ring_neg_neg, ring_add_left_neg]
          | succ i' =>
            change R.add (R.neg (R.add (q.val (i' + 1) j' k l') (q.val i' (j' + 1) k l')))
              (R.neg (R.add (R.neg (q.val (i' + 1) j' k l')) (R.neg (q.val i' (j' + 1) k l')))) = R.zero
            rw [ring_neg_add R (R.neg _), ring_neg_neg, ring_neg_neg, ring_add_left_neg]
    · change R.add (R.neg ((Poly4.mulU R (Poly4.neg R (Poly4.mulX R q))).val i j k l))
        (R.neg ((Poly4.mulX R (Poly4.mulU R q)).val i j k l)) = R.zero
      cases j with
      | zero =>
        change R.add (R.neg R.zero) (R.neg (R.add R.zero ((Poly4.mulT R (Poly4.mulU R q)).val i 0 k l))) = R.zero
        cases i <;> exact (by change R.add (R.neg R.zero) (R.neg (R.add R.zero R.zero)) = R.zero; rw [R.zero_add, ring_neg_zero, R.zero_add])
      | succ j' =>
        change R.add (R.neg (R.neg (R.add ((Poly4.mulU R q).val i j' k l) ((Poly4.mulT R q).val i j' k l))))
          (R.neg (R.add ((Poly4.mulU R (Poly4.mulU R q)).val i (j' + 1) k l)
            ((Poly4.mulT R (Poly4.mulU R q)).val i (j' + 1) k l))) = R.zero
        rw [ring_neg_neg]
        cases i <;> exact R.add_neg _

private lemma skewD1_exact {K : Type} (R : CommRingData K) (v : Poly4Vec4 K R) :
    skewD1 R v = Poly4.zero R ↔ ∃ p, skewD2 R p = v := by
  have hmulX_add : ∀ a b : Poly4 K R,
      Poly4.mulX R (Poly4.add R a b) = Poly4.add R (Poly4.mulX R a) (Poly4.mulX R b) := by
    intro a b; apply poly4_ext; intro i j k l
    change R.add ((Poly4.mulU R (Poly4.add R a b)).val i j k l) ((Poly4.mulT R (Poly4.add R a b)).val i j k l) =
      R.add (R.add ((Poly4.mulU R a).val i j k l) ((Poly4.mulT R a).val i j k l))
            (R.add ((Poly4.mulU R b).val i j k l) ((Poly4.mulT R b).val i j k l))
    cases j <;> cases i
    · simp only [Poly4.mulU, Poly4.mulT, R.zero_add]
    · simp only [Poly4.mulU, Poly4.mulT, Poly4.add, R.zero_add]
    · simp only [Poly4.mulU, Poly4.mulT, Poly4.add, R.add_zero]
    · simp only [Poly4.mulU, Poly4.mulT, Poly4.add]
      rw [R.add_assoc, ← R.add_assoc (b.val _ _ k l), R.add_comm (b.val _ _ k l),
          R.add_assoc (a.val _ _ k l), ← R.add_assoc]
  have hmulY_add : ∀ a b : Poly4 K R,
      Poly4.mulY R (Poly4.add R a b) = Poly4.add R (Poly4.mulY R a) (Poly4.mulY R b) := by
    intro a b; apply poly4_ext; intro i j k l
    cases k with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
  constructor
  · intro hv
    have hv' : Poly4.add R
        (Poly4.mulX R (Poly4.add R (Poly4.mulU R v.1) (Poly4.mulZ R v.2.1)))
        (Poly4.mulY R (Poly4.add R (Poly4.mulU R v.2.2.1) (Poly4.mulZ R v.2.2.2))) = Poly4.zero R := by
      rw [hmulX_add, hmulY_add]; exact hv
    obtain ⟨c, hc1, hc2⟩ := poly4_reg_XY R hv'
    -- `c = u p3 + z p4` because `c(i, 0, k, 0) = 0` (from `hc1` at `j = 0, l = 0`)!
    have hc0 : ∀ i k, c.val i 0 k 0 = R.zero := fun i k => by
      have h0 := congrArg (fun p : Poly4 K R => p.val i 0 (k + 1) 0) hc1
      change R.add R.zero R.zero = c.val i 0 k 0 at h0
      rw [R.zero_add] at h0; exact h0.symm
    let p3 : Poly4 K R := ⟨fun i j k l => c.val i (j + 1) k l, by
      rcases c.property with ⟨N, hc⟩
      refine ⟨N, fun i j k l hh => hc i (j + 1) k l (by
        rcases hh with hh | hh | hh | hh
        · exact Or.inl hh
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl hh))
        · exact Or.inr (Or.inr (Or.inr hh)))⟩⟩
    let p4 : Poly4 K R := ⟨fun i j k l => match j with | 0 => c.val i 0 k (l + 1) | _ + 1 => R.zero, by
      rcases c.property with ⟨N, hc⟩
      refine ⟨N, fun i j k l hh => ?_⟩
      cases j with
      | succ _ => rfl
      | zero =>
        exact hc i 0 k (l + 1) (by
          rcases hh with hh | hh | hh | hh
          · exact Or.inl hh
          · exact Or.inr (Or.inl hh)
          · exact Or.inr (Or.inr (Or.inl hh))
          · exact Or.inr (Or.inr (Or.inr (by omega))))⟩
    have hc_split : c = Poly4.add R (Poly4.mulU R p3) (Poly4.mulZ R p4) := poly4_ext fun i j k l => by
      cases j with
      | succ j' =>
        change c.val i (j' + 1) k l = R.add (c.val i (j' + 1) k l) ((Poly4.mulZ R p4).val i (j' + 1) k l)
        cases l <;> exact (R.add_zero _).symm
      | zero =>
        cases l with
        | zero => exact (hc0 i k).trans (R.zero_add R.zero).symm
        | succ l' => exact (R.zero_add _).symm
    have heq1 : Poly4.add R (Poly4.mulU R (Poly4.sub R v.1 (Poly4.mulY R p3)))
        (Poly4.mulZ R (Poly4.sub R v.2.1 (Poly4.mulY R p4))) = Poly4.zero R := by
      apply poly4_ext; intro i j k l
      have h0 := congrArg (fun p : Poly4 K R => p.val i j k l) (hc1.trans (congrArg (Poly4.mulY R) hc_split))
      change R.add ((Poly4.mulU R (Poly4.sub R v.1 (Poly4.mulY R p3))).val i j k l)
        ((Poly4.mulZ R (Poly4.sub R v.2.1 (Poly4.mulY R p4))).val i j k l) = R.zero
      have hu : (Poly4.mulU R (Poly4.sub R v.1 (Poly4.mulY R p3))).val i j k l =
          R.add ((Poly4.mulU R v.1).val i j k l) (R.neg ((Poly4.mulY R (Poly4.mulU R p3)).val i j k l)) := by
        cases j with
        | zero => cases k <;> exact (by change R.zero = R.add R.zero (R.neg R.zero); rw [ring_neg_zero, R.zero_add])
        | succ _ => cases k <;> rfl
      have hz : (Poly4.mulZ R (Poly4.sub R v.2.1 (Poly4.mulY R p4))).val i j k l =
          R.add ((Poly4.mulZ R v.2.1).val i j k l) (R.neg ((Poly4.mulY R (Poly4.mulZ R p4)).val i j k l)) := by
        cases l with
        | zero => cases k <;> exact (by change R.zero = R.add R.zero (R.neg R.zero); rw [ring_neg_zero, R.zero_add])
        | succ _ => cases k <;> rfl
      rw [hu, hz]
      have h0' : R.add ((Poly4.mulU R v.1).val i j k l) ((Poly4.mulZ R v.2.1).val i j k l) =
          R.add ((Poly4.mulY R (Poly4.mulU R p3)).val i j k l) ((Poly4.mulY R (Poly4.mulZ R p4)).val i j k l) := by
        rw [hmulY_add] at h0; exact h0
      rw [R.add_assoc, ← R.add_assoc (R.neg _), R.add_comm (R.neg _), R.add_assoc ((Poly4.mulZ R v.2.1).val i j k l),
          ← R.add_assoc, h0', ← ring_neg_add, R.add_neg]
    have heq2 : Poly4.add R (Poly4.mulU R (Poly4.add R v.2.2.1 (Poly4.mulX R p3)))
        (Poly4.mulZ R (Poly4.add R v.2.2.2 (Poly4.mulX R p4))) = Poly4.zero R := by
      apply poly4_ext; intro i j k l
      have h0 := congrArg (fun p : Poly4 K R => p.val i j k l) (hc2.trans (congrArg (fun t => Poly4.neg R (Poly4.mulX R t)) hc_split))
      have hu : (Poly4.mulU R (Poly4.add R v.2.2.1 (Poly4.mulX R p3))).val i j k l =
          R.add ((Poly4.mulU R v.2.2.1).val i j k l) ((Poly4.mulX R (Poly4.mulU R p3)).val i j k l) := by
        cases j with
        | zero => cases i <;> exact (by change R.zero = R.add R.zero (R.add R.zero R.zero); rw [R.zero_add, R.zero_add])
        | succ j' => cases j' <;> cases i <;> rfl
      have hz : (Poly4.mulZ R (Poly4.add R v.2.2.2 (Poly4.mulX R p4))).val i j k l =
          R.add ((Poly4.mulZ R v.2.2.2).val i j k l) ((Poly4.mulX R (Poly4.mulZ R p4)).val i j k l) := by
        cases l with
        | zero => cases j <;> cases i <;> exact (by change R.zero = R.add R.zero (R.add R.zero R.zero); rw [R.zero_add, R.zero_add])
        | succ l' => cases j <;> cases i <;> rfl
      change R.add ((Poly4.mulU R (Poly4.add R v.2.2.1 (Poly4.mulX R p3))).val i j k l)
        ((Poly4.mulZ R (Poly4.add R v.2.2.2 (Poly4.mulX R p4))).val i j k l) = R.zero
      rw [hu, hz]
      have h0' : R.add ((Poly4.mulU R v.2.2.1).val i j k l) ((Poly4.mulZ R v.2.2.2).val i j k l) =
          R.neg (R.add ((Poly4.mulX R (Poly4.mulU R p3)).val i j k l) ((Poly4.mulX R (Poly4.mulZ R p4)).val i j k l)) := by
        rw [hmulX_add] at h0; exact h0
      rw [R.add_assoc, ← R.add_assoc ((Poly4.mulX R (Poly4.mulU R p3)).val i j k l),
          R.add_comm ((Poly4.mulX R (Poly4.mulU R p3)).val i j k l),
          R.add_assoc ((Poly4.mulZ R v.2.2.2).val i j k l), ← R.add_assoc, h0', ring_add_left_neg]
    obtain ⟨p1, hp1a, hp1b⟩ := poly4_reg_UZ R heq1
    obtain ⟨p2, hp2a, hp2b⟩ := poly4_reg_UZ R heq2
    refine ⟨(p1, p2, p3, p4), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact ((ab_sub_eq_add_iff (poly4AbGroup R) v.1 (Poly4.mulY R p3) (Poly4.mulZ R p1)).mp hp1a).symm
    · exact ((ab_sub_eq_add_iff (poly4AbGroup R) v.2.1 (Poly4.mulY R p4) (Poly4.neg R (Poly4.mulU R p1))).mp hp1b).symm
    · exact poly4_ext fun i j k l => by
        have h0 := congrArg (fun f : Poly4 K R => f.val i j k l) hp2a
        have h1 := congrArg (fun t => R.add t (R.neg ((Poly4.mulX R p3).val i j k l))) h0
        change R.add (R.add (v.2.2.1.val i j k l) ((Poly4.mulX R p3).val i j k l)) (R.neg ((Poly4.mulX R p3).val i j k l)) = _ at h1
        rw [R.add_assoc, R.add_neg, R.add_zero] at h1
        exact h1.symm
    · exact poly4_ext fun i j k l => by
        have h0 := congrArg (fun f : Poly4 K R => f.val i j k l) hp2b
        have h1 := congrArg (fun t => R.add t (R.neg ((Poly4.mulX R p4).val i j k l))) h0
        change R.add (R.add (v.2.2.2.val i j k l) ((Poly4.mulX R p4).val i j k l)) (R.neg ((Poly4.mulX R p4).val i j k l)) = _ at h1
        rw [R.add_assoc, R.add_neg, R.add_zero] at h1
        exact h1.symm
  · rintro ⟨p, rfl⟩
    apply poly4_ext; intro i j k l
    -- Direct cancellation of all 8 terms in `skewD1 (skewD2 p)`!
    let G := poly4AbGroup R
    have h1 : skewD1 R (skewD2 R p) =
        Poly4.add R
          (Poly4.add R (Poly4.mulX R (Poly4.add R (Poly4.mulU R (Poly4.mulZ R p.1)) (Poly4.mulZ R (Poly4.neg R (Poly4.mulU R p.1)))))
                       (Poly4.mulY R (Poly4.add R (Poly4.mulU R (Poly4.mulZ R p.2.1)) (Poly4.mulZ R (Poly4.neg R (Poly4.mulU R p.2.1))))))
          (Poly4.add R (Poly4.add R (Poly4.mulX R (Poly4.mulU R (Poly4.mulY R p.2.2.1))) (Poly4.mulY R (Poly4.mulU R (Poly4.neg R (Poly4.mulX R p.2.2.1)))))
                       (Poly4.add R (Poly4.mulX R (Poly4.mulZ R (Poly4.mulY R p.2.2.2))) (Poly4.mulY R (Poly4.mulZ R (Poly4.neg R (Poly4.mulX R p.2.2.2)))))) := by
      unfold skewD1 skewD2
      have hmu : ∀ a b : Poly4 K R, Poly4.mulU R (Poly4.add R a b) = Poly4.add R (Poly4.mulU R a) (Poly4.mulU R b) := by
        intro a b; apply poly4_ext; intro i j k l; cases j with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
      have hmz : ∀ a b : Poly4 K R, Poly4.mulZ R (Poly4.add R a b) = Poly4.add R (Poly4.mulZ R a) (Poly4.mulZ R b) := by
        intro a b; apply poly4_ext; intro i j k l; cases l with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
      rw [hmu, hmz, hmu, hmz, hmulX_add, hmulX_add, hmulY_add, hmulY_add, hmulX_add, hmulY_add]
      -- Rearrange 8 terms in `G = poly4AbGroup R`
      apply poly4_ext; intro a b c d
      change R.add (R.add (R.add _ _) (R.add _ _)) (R.add (R.add _ _) (R.add _ _)) =
        R.add (R.add (R.add _ _) (R.add _ _)) (R.add (R.add _ _) (R.add _ _))
      have h4 : ∀ w1 w2 w3 w4 : K, R.add (R.add w1 w2) (R.add w3 w4) = R.add (R.add w1 w3) (R.add w2 w4) := fun w1 w2 w3 w4 => by
        rw [R.add_assoc w1 w2, ← R.add_assoc w2 w3, R.add_comm w2 w3, R.add_assoc w3 w2, ← R.add_assoc w1 w3]
      have h8 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : K,
          R.add (R.add (R.add a1 a2) (R.add a3 a4)) (R.add (R.add b1 b2) (R.add b3 b4)) =
          R.add (R.add (R.add a1 a3) (R.add b1 b3)) (R.add (R.add a2 b2) (R.add a4 b4)) := fun a1 a2 a3 a4 b1 b2 b3 b4 => by
        rw [h4 a1 a2 a3 a4, h4 b1 b2 b3 b4, h4 (R.add a1 a3) (R.add a2 a4) (R.add b1 b3) (R.add b2 b4), h4 a2 a4 b2 b4]
      exact h8 _ _ _ _ _ _ _ _
    rw [h1]
    have hUZ0 : ∀ q : Poly4 K R, Poly4.add R (Poly4.mulU R (Poly4.mulZ R q)) (Poly4.mulZ R (Poly4.neg R (Poly4.mulU R q))) = Poly4.zero R := by
      intro q; apply poly4_ext; intro i j k l
      cases j with
      | zero =>
        cases l with
        | zero => exact (by change R.add R.zero R.zero = R.zero; exact R.zero_add R.zero)
        | succ _ => exact (by change R.add R.zero (R.neg R.zero) = R.zero; rw [ring_neg_zero, R.zero_add])
      | succ j' =>
        cases l with
        | zero => exact (by change R.add R.zero R.zero = R.zero; exact R.zero_add R.zero)
        | succ l' => exact R.add_neg _
    have hXUY0 : ∀ q : Poly4 K R, Poly4.add R (Poly4.mulX R (Poly4.mulU R (Poly4.mulY R q))) (Poly4.mulY R (Poly4.mulU R (Poly4.neg R (Poly4.mulX R q)))) = Poly4.zero R := by
      intro q; apply poly4_ext; intro i j k l
      cases k with
      | zero =>
        change R.add (R.add ((Poly4.mulU R (Poly4.mulU R (Poly4.mulY R q))).val i j 0 l)
          ((Poly4.mulT R (Poly4.mulU R (Poly4.mulY R q))).val i j 0 l)) R.zero = R.zero
        cases j with
        | zero => cases i <;> exact (by change R.add (R.add R.zero R.zero) R.zero = R.zero; rw [R.zero_add, R.zero_add])
        | succ j' => cases j' <;> cases i <;> exact (by change R.add (R.add R.zero R.zero) R.zero = R.zero; rw [R.zero_add, R.zero_add])
      | succ k' =>
        cases j with
        | zero =>
          change R.add (R.add R.zero ((Poly4.mulT R (Poly4.mulU R (Poly4.mulY R q))).val i 0 (k' + 1) l)) R.zero = R.zero
          cases i <;> exact (by change R.add (R.add R.zero R.zero) R.zero = R.zero; rw [R.zero_add, R.zero_add])
        | succ j' =>
          change R.add (R.add ((Poly4.mulU R (Poly4.mulU R (Poly4.mulY R q))).val i (j' + 1) (k' + 1) l)
            ((Poly4.mulT R (Poly4.mulU R (Poly4.mulY R q))).val i (j' + 1) (k' + 1) l))
            (R.neg (R.add ((Poly4.mulU R q).val i j' k' l) ((Poly4.mulT R q).val i j' k' l))) = R.zero
          cases i <;> exact R.add_neg _
    have hXZY0 : ∀ q : Poly4 K R, Poly4.add R (Poly4.mulX R (Poly4.mulZ R (Poly4.mulY R q))) (Poly4.mulY R (Poly4.mulZ R (Poly4.neg R (Poly4.mulX R q)))) = Poly4.zero R := by
      intro q; apply poly4_ext; intro i j k l
      cases k with
      | zero =>
        change R.add (R.add ((Poly4.mulU R (Poly4.mulZ R (Poly4.mulY R q))).val i j 0 l)
          ((Poly4.mulT R (Poly4.mulZ R (Poly4.mulY R q))).val i j 0 l)) R.zero = R.zero
        cases l <;> cases j <;> cases i <;> exact (by change R.add (R.add R.zero R.zero) R.zero = R.zero; rw [R.zero_add, R.zero_add])
      | succ k' =>
        cases l with
        | zero =>
          change R.add (R.add ((Poly4.mulU R (Poly4.mulZ R (Poly4.mulY R q))).val i j (k' + 1) 0)
            ((Poly4.mulT R (Poly4.mulZ R (Poly4.mulY R q))).val i j (k' + 1) 0)) R.zero = R.zero
          cases j <;> cases i <;> exact (by change R.add (R.add R.zero R.zero) R.zero = R.zero; rw [R.zero_add, R.zero_add])
        | succ l' =>
          change R.add (R.add ((Poly4.mulU R (Poly4.mulZ R (Poly4.mulY R q))).val i j (k' + 1) (l' + 1))
            ((Poly4.mulT R (Poly4.mulZ R (Poly4.mulY R q))).val i j (k' + 1) (l' + 1)))
            (R.neg (R.add ((Poly4.mulU R q).val i j k' l') ((Poly4.mulT R q).val i j k' l'))) = R.zero
          cases j <;> cases i <;> exact R.add_neg _
    have hX0 : Poly4.mulX R (Poly4.zero R) = Poly4.zero R := poly4_ext fun i j k l => by
      cases j <;> cases i <;> exact R.zero_add R.zero
    have hY0 : Poly4.mulY R (Poly4.zero R) = Poly4.zero R := poly4_ext fun i j k l => by
      cases k <;> rfl
    rw [hUZ0, hUZ0, hX0, hY0, hXUY0, hXZY0]
    exact congrArg (fun p : Poly4 K R => p.val i j k l) (by
      apply poly4_ext; intro _ _ _ _
      change R.add (R.add R.zero R.zero) (R.add R.zero R.zero) = R.zero
      rw [R.zero_add, R.zero_add])

/-! ### Part 2c & 2d: Special fiber `t = 0` vs smooth fiber `t = 1` -/

private lemma skewDualD3_eval0 {K : Type} (R : CommRingData K) (v : Poly4Vec4 K R) :
    (skewDualD3 R v).val 0 0 0 0 = R.zero := by
  change R.add (R.add R.zero (R.neg (R.add R.zero R.zero))) (R.add R.zero (R.neg R.zero)) = R.zero
  rw [R.zero_add, R.zero_add, ring_neg_zero, R.zero_add, R.zero_add]

private lemma skewDualD3_of_eval0 {K : Type} (R : CommRingData K) (y : Poly4 K R)
    (hy0 : y.val 0 0 0 0 = R.zero) : ∃ v : Poly4Vec4 K R, y = skewDualD3 R v := by
  -- Every polynomial with `y(0,0,0,0) = 0` is in `(y, u+t, z, u) = (y, t, z, u)`.
  let v1 : Poly4 K R := ⟨fun i j k l => y.val i j (k + 1) l, by
    rcases y.property with ⟨N, hy⟩
    refine ⟨N, fun i j k l h => hy i j (k + 1) l (by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr h)))⟩⟩
  let v3 : Poly4 K R := ⟨fun i j k l => match k with | 0 => R.neg (y.val i j 0 (l + 1)) | _ + 1 => R.zero, by
    rcases y.property with ⟨N, hy⟩
    refine ⟨N, fun i j k l h => ?_⟩
    cases k with
    | succ _ => rfl
    | zero =>
      dsimp only
      rw [hy i j 0 (l + 1) (by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (by omega))))]
      exact ring_neg_zero R⟩
  let v2 : Poly4 K R := ⟨fun i j k l => match j, k, l with | 0, 0, 0 => R.neg (y.val (i + 1) 0 0 0) | _, _, _ => R.zero, by
    rcases y.property with ⟨N, hy⟩
    refine ⟨N, fun i j k l h => ?_⟩
    cases j with | succ _ => rfl | zero =>
    cases k with | succ _ => rfl | zero =>
    cases l with | succ _ => rfl | zero =>
    dsimp only
    rw [hy (i + 1) 0 0 0 (by
      rcases h with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))]
    exact ring_neg_zero R⟩
  let v4 : Poly4 K R := ⟨fun i j k l =>
    match k, l with
    | 0, 0 => R.add (y.val i (j + 1) 0 0) (v2.val i j 0 0)
    | _, _ => R.zero, by
    rcases y.property with ⟨N, hy⟩
    rcases v2.property with ⟨N2, hv2⟩
    refine ⟨N + N2, fun i j k l h => ?_⟩
    cases k with | succ _ => rfl | zero =>
    cases l with | succ _ => rfl | zero =>
    dsimp only
    have h1 : y.val i (j + 1) 0 0 = R.zero := hy i (j + 1) 0 0 (by
      rcases h with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · omega
      · omega)
    have h2 : v2.val i j 0 0 = R.zero := hv2 i j 0 0 (by
      rcases h with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · omega
      · omega)
    rw [h1, h2, R.zero_add]; rfl⟩
  refine ⟨(v1, v2, v3, v4), poly4_ext fun i j k l => ?_⟩
  change y.val i j k l = R.add
    (R.add ((Poly4.mulY R v1).val i j k l) (R.neg (R.add ((Poly4.mulU R v2).val i j k l) ((Poly4.mulT R v2).val i j k l))))
    (R.add ((Poly4.mulU R v4).val i j k l) (R.neg ((Poly4.mulZ R v3).val i j k l)))
  cases k with
  | succ k' =>
    have h2 : (Poly4.mulU R v2).val i j (k' + 1) l = R.zero := by
      cases j with | zero => rfl | succ j' => cases j' <;> rfl
    have h2t : (Poly4.mulT R v2).val i j (k' + 1) l = R.zero := by
      cases i with | zero => rfl | succ _ => cases j <;> rfl
    have h4 : (Poly4.mulU R v4).val i j (k' + 1) l = R.zero := by cases j <;> rfl
    have h3 : (Poly4.mulZ R v3).val i j (k' + 1) l = R.zero := by cases l <;> rfl
    rw [h2, h2t, h4, h3, R.zero_add, ring_neg_zero, R.add_zero, R.zero_add, R.add_zero]; rfl
  | zero =>
    cases l with
    | succ l' =>
      have h1 : (Poly4.mulY R v1).val i j 0 (l' + 1) = R.zero := rfl
      have h2 : (Poly4.mulU R v2).val i j 0 (l' + 1) = R.zero := by
        cases j with | zero => rfl | succ j' => cases j' <;> rfl
      have h2t : (Poly4.mulT R v2).val i j 0 (l' + 1) = R.zero := by
        cases i with | zero => rfl | succ _ => cases j <;> rfl
      have h4 : (Poly4.mulU R v4).val i j 0 (l' + 1) = R.zero := by cases j <;> rfl
      rw [h1, h2, h2t, h4, R.zero_add, R.zero_add, ring_neg_zero, R.zero_add, R.zero_add]
      change y.val i j 0 (l' + 1) = R.neg (R.neg (y.val i j 0 (l' + 1)))
      exact (ring_neg_neg R _).symm
    | zero =>
      cases j with
      | succ j' =>
        have h1 : (Poly4.mulY R v1).val i (j' + 1) 0 0 = R.zero := rfl
        have h3 : (Poly4.mulZ R v3).val i (j' + 1) 0 0 = R.zero := rfl
        have h2t : (Poly4.mulT R v2).val i (j' + 1) 0 0 = R.zero := by cases i <;> rfl
        rw [h1, h3, h2t, R.add_zero, R.zero_add, ring_neg_zero, R.add_zero]
        change y.val i (j' + 1) 0 0 = R.add (R.neg (v2.val i j' 0 0)) (R.add (y.val i (j' + 1) 0 0) (v2.val i j' 0 0))
        rw [R.add_comm (y.val i (j' + 1) 0 0), ← R.add_assoc, ring_add_left_neg, R.zero_add]
      | zero =>
        cases i with
        | zero =>
          change y.val 0 0 0 0 = R.add (R.add R.zero (R.neg (R.add R.zero R.zero))) (R.add R.zero (R.neg R.zero))
          rw [hy0, R.zero_add, R.zero_add, ring_neg_zero, R.zero_add, R.zero_add]
        | succ i' =>
          change y.val (i' + 1) 0 0 0 = R.add (R.add R.zero (R.neg (R.add R.zero (R.neg (y.val (i' + 1) 0 0 0)))))
            (R.add R.zero (R.neg R.zero))
          rw [R.zero_add, R.zero_add, ring_neg_neg, ring_neg_zero, R.zero_add, R.add_zero]

private lemma part2 (K : Type) (R : CommRingData K) :
    (∀ f : Poly4 K R, InSkewIdeal R f ↔ skewNormalForm R f = FreeFiber.zero R) ∧
    (∀ b : FreeFiber K R, skewNormalForm R (skewSection R b) = b) ∧
    (∀ f : Poly4 K R, skewNormalForm R (Poly4.mulT R f) = FreeFiber.mulT R (skewNormalForm R f)) ∧
    (∀ f : Poly4 K R, InSkewIdeal R (Poly4.mulT R f) -> InSkewIdeal R f) ∧
    (∀ q1 q2 : Poly4 K R, skewD3 R q1 = skewD3 R q2 -> q1 = q2) ∧
    (∀ p : Poly4Vec4 K R, skewD2 R p = (poly4Vec4AbGroup R).zero ↔ ∃ q, skewD3 R q = p) ∧
    (∀ v : Poly4Vec4 K R, skewD1 R v = Poly4.zero R ↔ ∃ p, skewD2 R p = v) ∧
    ¬ H2STorsionFree (skewDualWindowT R) ∧
    (∀ a : H1ModS (skewDualWindowT R),
      baseChangeMap (skewDualWindowT R) a ≠
        Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R)) ∧
    H2STorsionFree (skewDualWindowTm1 R) ∧
    (∀ c : H1Red (skewDualWindowTm1 R),
      ∃ a : H1ModS (skewDualWindowTm1 R),
        baseChangeMap (skewDualWindowTm1 R) a = c) := by
  have hw_eq : (skewDualWindowT R).d1 (specialFiberWitness R).val =
      (skewDualWindowT R).s2 (Poly4.neg R (Poly4.one R)) := by
    apply poly4_ext; intro i j k l
    have hY0 : (Poly4.mulY R (Poly4.zero R)).val i j k l = R.zero := by cases k <;> rfl
    have hZ0 : (Poly4.mulZ R (Poly4.zero R)).val i j k l = R.zero := by cases l <;> rfl
    change R.add (R.add ((Poly4.mulY R (Poly4.zero R)).val i j k l)
        (R.neg (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l) ((Poly4.mulT R (Poly4.one R)).val i j k l))))
      (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l) (R.neg ((Poly4.mulZ R (Poly4.zero R)).val i j k l))) =
      (Poly4.mulT R (Poly4.neg R (Poly4.one R))).val i j k l
    rw [hY0, hZ0, R.zero_add, ring_neg_zero, R.add_zero, ring_neg_add,
        R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)), R.add_assoc,
        ring_add_left_neg, R.add_zero]
    cases i with
    | zero => exact ring_neg_zero R
    | succ _ => rfl
  have hnot_tf : ¬ H2STorsionFree (skewDualWindowT R) := by
    intro htf
    let y : Z2 (skewDualWindowT R) := ⟨Poly4.neg R (Poly4.one R), rfl⟩
    have htor : IsSTorsionZ2 (skewDualWindowT R) y := ⟨(specialFiberWitness R).val, hw_eq.symm⟩
    obtain ⟨u, hu⟩ := htf y htor
    have h0 : R.neg R.one = R.zero := (congrArg (fun p : Poly4 K R => p.val 0 0 0 0) hu).trans (skewDualD3_eval0 R u)
    have h1 := congrArg R.neg h0
    rw [ring_neg_neg, ring_neg_zero] at h1
    exact R.one_ne_zero h1
  have hnot_surj : ∀ a : H1ModS (skewDualWindowT R),
      baseChangeMap (skewDualWindowT R) a ≠
        Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R) := by
    intro a ha
    have h1 := part1 (skewDualWindowT R)
    have hconn0 : ConnectingRel (skewDualWindowT R) (Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R))
        (H2Zero (skewDualWindowT R)) := (h1.2.2.2.1 _).mp ⟨a, ha⟩
    let y : Z2 (skewDualWindowT R) := ⟨Poly4.neg R (Poly4.one R), rfl⟩
    have hconny : ConnectingRel (skewDualWindowT R) (Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R))
        (Quot.mk (H2Rel (skewDualWindowT R)) y) :=
      ⟨specialFiberWitness R, y, rfl, rfl, hw_eq⟩
    have heq : Quot.mk (H2Rel (skewDualWindowT R)) y = H2Zero (skewDualWindowT R) :=
      h1.2.2.1 _ _ _ hconny hconn0
    rcases quot_exact (h2Rel_equiv (skewDualWindowT R)) heq with ⟨u, hu⟩
    have h0 : R.add (R.neg R.one) (R.neg R.zero) = R.zero :=
      (congrArg (fun p : Poly4 K R => p.val 0 0 0 0) hu).trans (skewDualD3_eval0 R u)
    rw [ring_neg_zero, R.add_zero] at h0
    have h2 := congrArg R.neg h0
    rw [ring_neg_neg, ring_neg_zero] at h2
    exact R.one_ne_zero h2
  have htf_tm1 : H2STorsionFree (skewDualWindowTm1 R) := by
    rintro y ⟨u, hu⟩
    have h0 : R.add R.zero (R.neg (y.val.val 0 0 0 0)) = R.zero :=
      (congrArg (fun p : Poly4 K R => p.val 0 0 0 0) hu).trans (skewDualD3_eval0 R u)
    rw [R.zero_add] at h0
    have hy0 : y.val.val 0 0 0 0 = R.zero := by
      have h1 := congrArg R.neg h0
      rw [ring_neg_neg, ring_neg_zero] at h1
      exact h1
    exact skewDualD3_of_eval0 R y.val hy0
  have hsurj_tm1 : ∀ c : H1Red (skewDualWindowTm1 R),
      ∃ a : H1ModS (skewDualWindowTm1 R), baseChangeMap (skewDualWindowTm1 R) a = c :=
    ((part1 (skewDualWindowTm1 R)).2.2.2.2.2).mpr htf_tm1
  exact ⟨inSkewIdeal_iff R, skewNormalForm_section R, skewNormalForm_mulT R,
    inSkewIdeal_mulT_cancel R, skewD3_inj R, skewD2_exact R, skewD1_exact R,
    hnot_tf, hnot_surj, htf_tm1, hsurj_tm1⟩

/-! ## Part 3: Concrete Witness `CommRingData Int` -/

private def intCommRingData : CommRingData Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  zero_mul := Int.zero_mul
  one_ne_zero := by decide

end OMA.S_mo_243620

theorem OMA.solution : type_of% @OMA.S_mo_243620.main :=
  ⟨OMA.S_mo_243620.part1, OMA.S_mo_243620.part2, ⟨OMA.S_mo_243620.intCommRingData⟩⟩
