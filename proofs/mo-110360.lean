import OMAStatements.S_mo_110360

namespace OMA.S_mo_110360

/-! ### Helper Lemmas for `AbGroup`, `AbHom`, and `castDeg` -/

private lemma ab_add_right_neg (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private lemma ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (A.add (A.neg (A.neg a))) (A.add_left_neg a)
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h
  exact h.symm

private lemma ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hc : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc b (A.neg a), A.add_comm b (A.neg a),
        A.add_assoc (A.neg a) b, ab_add_right_neg, A.add_zero, ab_add_right_neg]
  have h := congrArg (A.add (A.neg (A.add a b))) hc
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h
  exact h.symm

private lemma ab_add4 (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma hom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have hz : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h := congrArg (B.add (B.neg (f.toFun A.zero))) hz
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h
  exact h

private lemma hom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h0 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, hom_map_zero]
  have h1 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h0
  rw [B.add_assoc, ab_add_right_neg, B.add_zero, B.zero_add] at h1
  exact h1

private lemma castDeg_rfl (X : ChainComplex) {k : Int} (h : k = k) (x : (X.obj k).Carrier) :
    castDeg X h x = x := rfl

private lemma castDeg_trans (X : ChainComplex) {k₁ k₂ k₃ : Int} (h1 : k₁ = k₂) (h2 : k₂ = k₃)
    (x : (X.obj k₁).Carrier) :
    castDeg X h2 (castDeg X h1 x) = castDeg X (h1.trans h2) x := by
  cases h1; cases h2; rfl

private lemma castDeg_zero (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂) :
    castDeg X h (X.obj k₁).zero = (X.obj k₂).zero := by
  cases h; rfl

private lemma castDeg_add (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂)
    (u v : (X.obj k₁).Carrier) :
    castDeg X h ((X.obj k₁).add u v) = (X.obj k₂).add (castDeg X h u) (castDeg X h v) := by
  cases h; rfl

private lemma castDeg_neg (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂) (u : (X.obj k₁).Carrier) :
    castDeg X h ((X.obj k₁).neg u) = (X.obj k₂).neg (castDeg X h u) := by
  cases h; rfl

private lemma castDeg_map {X Y : ChainComplex} (f : ChainMap X Y) {k₁ k₂ : Int} (h : k₁ = k₂)
    (u : (X.obj k₁).Carrier) :
    (f.f k₂).toFun (castDeg X h u) = castDeg Y h ((f.f k₁).toFun u) := by
  cases h; rfl

private lemma castDeg_d (X : ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂) (h' : k₁ + 1 = k₂ + 1)
    (u : (X.obj k₁).Carrier) :
    (X.d k₂).toFun (castDeg X h u) = castDeg X h' ((X.d k₁).toFun u) := by
  cases h; rfl

private lemma castDeg_prod (F : Nat → ChainComplex) {k₁ k₂ : Int} (h : k₁ = k₂)
    (x : ((prodComplex F).obj k₁).Carrier) (n : Nat) :
    (castDeg (prodComplex F) h x) n = castDeg (F n) h (x n) := by
  cases h; rfl

private lemma prodComplex_add_apply (F : Nat → ChainComplex) (k : Int)
    (x y : ∀ n : Nat, ((F n).obj k).Carrier) (n : Nat) :
    ((prodComplex F).obj k).add x y n = ((F n).obj k).add (x n) (y n) := rfl

private lemma prodComplex_neg_apply (F : Nat → ChainComplex) (k : Int)
    (x : ∀ n : Nat, ((F n).obj k).Carrier) (n : Nat) :
    ((prodComplex F).obj k).neg x n = ((F n).obj k).neg (x n) := rfl

private lemma prodComplex_d_apply (F : Nat → ChainComplex) (k : Int)
    (x : ∀ n : Nat, ((F n).obj k).Carrier) (n : Nat) :
    ((prodComplex F).d k).toFun x n = ((F n).d k).toFun (x n) := rfl

private def chainIsoRefl (X : ChainComplex) : ChainIso X X where
  toMap := ChainMap.id X
  invMap := ChainMap.id X
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

/-! ### Part 1: Double Mapping Cone (Fubini) Isomorphisms -/

private def fubiniConeCone {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainIso (cone (coneMap f g α β hsq))
             (cone (coneMap α β f g (fun k a => (hsq k a).symm))) := by
  let toM : ChainMap (cone (coneMap f g α β hsq))
                     (cone (coneMap α β f g (fun k a => (hsq k a).symm))) :=
    { f := fun k =>
        ⟨fun p => (((A.obj (k + 1 + 1)).neg p.1.1, p.2.1), (p.1.2, p.2.2)),
         fun p q => Prod.ext (Prod.ext (ab_neg_add _ _ _) rfl) rfl⟩
      comm := fun k p => by
        rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        dsimp only [cone, coneMap, prodAb2]
        apply Prod.ext
        · apply Prod.ext
          · dsimp only; rw [hom_map_neg]
          · dsimp only; rw [hom_map_neg, ab_neg_add, ab_neg_neg]
        · apply Prod.ext
          · dsimp only; rw [hom_map_neg, ab_neg_add]
          · dsimp only; rw [← (D.obj (k + 1)).add_assoc, (D.obj (k + 1)).add_comm ((g.f (k + 1)).toFun c), (D.obj (k + 1)).add_assoc] }
  let invM : ChainMap (cone (coneMap α β f g (fun k a => (hsq k a).symm)))
                      (cone (coneMap f g α β hsq)) :=
    { f := fun k =>
        ⟨fun p => (((A.obj (k + 1 + 1)).neg p.1.1, p.2.1), (p.1.2, p.2.2)),
         fun p q => Prod.ext (Prod.ext (ab_neg_add _ _ _) rfl) rfl⟩
      comm := fun k p => by
        rcases p with ⟨⟨a, c⟩, ⟨b, d⟩⟩
        dsimp only [cone, coneMap, prodAb2]
        apply Prod.ext
        · apply Prod.ext
          · dsimp only; rw [hom_map_neg]
          · dsimp only; rw [hom_map_neg, ab_neg_add, ab_neg_neg]
        · apply Prod.ext
          · dsimp only; rw [hom_map_neg, ab_neg_add]
          · dsimp only; rw [← (D.obj (k + 1)).add_assoc, (D.obj (k + 1)).add_comm ((β.f (k + 1)).toFun b), (D.obj (k + 1)).add_assoc] }
  exact
    { toMap := toM
      invMap := invM
      left_inv := fun k ⟨⟨a, b⟩, ⟨c, d⟩⟩ => Prod.ext (Prod.ext (ab_neg_neg _ a) rfl) rfl
      right_inv := fun k ⟨⟨a, c⟩, ⟨b, d⟩⟩ => Prod.ext (Prod.ext (ab_neg_neg _ a) rfl) rfl }

private def fubiniConeFib {A B C D : ChainComplex} (f : ChainMap A B) (g : ChainMap C D)
    (α : ChainMap A C) (β : ChainMap B D)
    (hsq : ∀ (k : Int) (a : (A.obj k).Carrier),
      (g.f k).toFun ((α.f k).toFun a) = (β.f k).toFun ((f.f k).toFun a)) :
    ChainIso (cone (fibMap f g α β hsq))
             (fib (coneMap α β f g (fun k a => (hsq k a).symm))) := by
  let toM : ChainMap (cone (fibMap f g α β hsq))
                     (fib (coneMap α β f g (fun k a => (hsq k a).symm))) :=
    { f := fun k =>
        ⟨fun p => ((p.1.1, p.2.1),
                   (castDeg B (show k + 1 - 1 = k - 1 + 1 by omega) ((B.obj (k + 1 - 1)).neg p.1.2), p.2.2)),
         fun ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ =>
           Prod.ext rfl (Prod.ext (by
             change castDeg B _ ((B.obj (k + 1 - 1)).neg ((B.obj (k + 1 - 1)).add b1 b2)) = _
             rw [ab_neg_add, castDeg_add]; rfl) rfl)⟩
      comm := fun k ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
        dsimp only [fib, fibMap, coneMap, prodAb2]
        have hcast_pair : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
            (x : ((cone β).obj k₁).Carrier),
            castDeg (cone β) h x =
              (castDeg B (congrArg (· + 1) h) x.1, castDeg D h x.2) := by
          intro k₁ k₂ h x; cases h; rfl
        rw [hcast_pair (Int.add_sub_cancel k 1).symm, hcast_pair (Int.sub_add_cancel k 1)]
        dsimp only [cone, prodAb2]
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · rfl
        · apply Prod.ext
          · dsimp only [prodAb2]
            rw [castDeg_d B (show k + 1 - 1 = k - 1 + 1 by omega) (show k + 1 - 1 + 1 = k - 1 + 1 + 1 by omega), hom_map_neg]
            simp only [castDeg_add, castDeg_neg, castDeg_trans, ab_neg_neg]
          · dsimp only [prodAb2]
            rw [castDeg_map β (show k + 1 - 1 = k - 1 + 1 by omega), hom_map_neg]
            simp only [ab_neg_add, castDeg_add, castDeg_neg, castDeg_trans, castDeg_rfl, ab_neg_neg]
            rw [(D.obj (k + 1 - 1)).add_comm ((D.obj (k + 1 - 1)).neg (castDeg D _ ((g.f k).toFun c))),
                (D.obj (k + 1 - 1)).add_assoc,
                (D.obj (k + 1 - 1)).add_comm ((D.obj (k + 1 - 1)).neg (castDeg D _ ((D.d (k - 1)).toFun d)))] }
  let invM : ChainMap (fib (coneMap α β f g (fun k a => (hsq k a).symm)))
                      (cone (fibMap f g α β hsq)) :=
    { f := fun k =>
        ⟨fun p => ((p.1.1, castDeg B (show k - 1 + 1 = k + 1 - 1 by omega) ((B.obj (k - 1 + 1)).neg p.2.1)),
                   (p.1.2, p.2.2)),
         fun ⟨⟨a1, c1⟩, ⟨b1, d1⟩⟩ ⟨⟨a2, c2⟩, ⟨b2, d2⟩⟩ =>
           Prod.ext (Prod.ext rfl (by
             change castDeg B _ ((B.obj (k - 1 + 1)).neg ((B.obj (k - 1 + 1)).add b1 b2)) = _
             rw [ab_neg_add, castDeg_add]; rfl)) rfl⟩
      comm := fun k ⟨⟨a, c⟩, ⟨b, d⟩⟩ => by
        dsimp only [fib, fibMap, coneMap, prodAb2]
        have hcast_pair : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
            (x : ((cone β).obj k₁).Carrier),
            castDeg (cone β) h x =
              (castDeg B (congrArg (· + 1) h) x.1, castDeg D h x.2) := by
          intro k₁ k₂ h x; cases h; rfl
        rw [hcast_pair (Int.add_sub_cancel k 1).symm, hcast_pair (Int.sub_add_cancel k 1)]
        dsimp only [cone, prodAb2]
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · dsimp only [prodAb2]
            rw [castDeg_d B (show k - 1 + 1 = k + 1 - 1 by omega) (show k - 1 + 1 + 1 = k + 1 - 1 + 1 by omega), hom_map_neg]
            simp only [castDeg_add, castDeg_neg, castDeg_trans]
        · apply Prod.ext
          · rfl
          · dsimp only [prodAb2]
            rw [castDeg_map β (show k - 1 + 1 = k + 1 - 1 by omega), hom_map_neg, castDeg_neg]
            simp only [ab_neg_add, castDeg_add, castDeg_neg, castDeg_trans]
            rw [(D.obj (k + 1 - 1)).add_comm ((D.obj (k + 1 - 1)).neg (castDeg D _ ((β.f (k - 1 + 1)).toFun b))),
                (D.obj (k + 1 - 1)).add_assoc,
                (D.obj (k + 1 - 1)).add_comm ((D.obj (k + 1 - 1)).neg (castDeg D _ ((D.d (k - 1)).toFun d)))] }
  exact
    { toMap := toM
      invMap := invM
      left_inv := fun k ⟨⟨a, b⟩, ⟨c, d⟩⟩ => Prod.ext
        (Prod.ext rfl (by
          dsimp only [toM, invM]
          rw [← castDeg_neg, castDeg_trans, castDeg_rfl, ab_neg_neg])) rfl
      right_inv := fun k ⟨⟨a, c⟩, ⟨b, d⟩⟩ => Prod.ext rfl
        (Prod.ext (by
          dsimp only [toM, invM]
          rw [← castDeg_neg, castDeg_trans, castDeg_rfl, ab_neg_neg]) rfl) }

/-! ### Part 2: Homotopy Colimit of a Direct Tower of Triangles & Constant Tower -/

private def hocolimTowerIso {X Y : DirectTower} (U : DirectTowerMap X Y) :
    TriangleIso (hocolimTowerTriangle U) (standardTriangle (hocolimMap U)) := by
  let eZ_to : ChainMap (hocolim (coneDirectTower U)) (cone (hocolimMap U)) :=
    { f := fun k =>
        ⟨fun p =>
          ((⟨fun n => ((X.obj n).obj (k + 1 + 1)).neg (p.1.1 n).1,
             let ⟨N, hN⟩ := p.1.2
             ⟨N, fun n hn => by dsimp only; rw [hN n hn]; exact ab_neg_zero _⟩⟩,
            ⟨fun n => (p.2.1 n).1,
             let ⟨N, hN⟩ := p.2.2
             ⟨N, fun n hn => by dsimp only; rw [hN n hn]; rfl⟩⟩),
           (⟨fun n => (p.1.1 n).2,
             let ⟨N, hN⟩ := p.1.2
             ⟨N, fun n hn => by dsimp only; rw [hN n hn]; rfl⟩⟩,
            ⟨fun n => (p.2.1 n).2,
             let ⟨N, hN⟩ := p.2.2
             ⟨N, fun n hn => by dsimp only; rw [hN n hn]; rfl⟩⟩)),
         fun p q => Prod.ext
           (Prod.ext (Subtype.ext (funext fun n => ab_neg_add _ _ _)) (Subtype.ext (funext fun _ => rfl)))
           (Prod.ext (Subtype.ext (funext fun _ => rfl)) (Subtype.ext (funext fun _ => rfl)))⟩
      comm := fun k ⟨p, q⟩ => by
        dsimp only [hocolim, coneDirectTower, hocolimMap, cone, coneMap,
          hocolimShiftMap, coprodChainMap, coprodComplex, coprodAb, prodAb2]
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext; funext n
            dsimp only; rw [hom_map_neg, ab_neg_neg]
          · apply Subtype.ext; funext n
            cases n with
            | zero =>
              dsimp only
              rw [ab_neg_add, ab_neg_neg]
            | succ m =>
              dsimp only
              rw [hom_map_neg, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg]
        · apply Prod.ext
          · apply Subtype.ext; funext n
            dsimp only; rw [hom_map_neg, ab_neg_add]
          · apply Subtype.ext; funext n
            cases n with
            | zero =>
              dsimp only
              rw [← ((Y.obj 0).obj (k + 1)).add_assoc,
                  ((Y.obj 0).obj (k + 1)).add_comm (((U.u 0).f (k + 1)).toFun (q.1 0).1),
                  ((Y.obj 0).obj (k + 1)).add_assoc]
            | succ m =>
              dsimp only
              let A := (Y.obj (m + 1)).obj (k + 1)
              rw [A.add_assoc, A.add_assoc,
                  A.add_comm (((U.u (m + 1)).f (k + 1)).toFun (q.1 (m + 1)).1),
                  A.add_assoc, A.add_assoc,
                  A.add_comm (((Y.obj (m + 1)).d k).toFun (q.1 (m + 1)).2)] }
  let eZ_inv : ChainMap (cone (hocolimMap U)) (hocolim (coneDirectTower U)) :=
    { f := fun k =>
        ⟨fun p =>
          (⟨fun n => (((X.obj n).obj (k + 1 + 1)).neg (p.1.1.1 n), p.2.1.1 n),
            let ⟨N1, h1⟩ := p.1.1.2
            let ⟨N2, h2⟩ := p.2.1.2
            ⟨max N1 N2, fun n hn => Prod.ext
              (by dsimp only; rw [h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)]; exact ab_neg_zero _)
              (by dsimp only; rw [h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)]; rfl)⟩⟩,
           ⟨fun n => (p.1.2.1 n, p.2.2.1 n),
            let ⟨N1, h1⟩ := p.1.2.2
            let ⟨N2, h2⟩ := p.2.2.2
            ⟨max N1 N2, fun n hn => Prod.ext
              (by dsimp only; rw [h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)]; rfl)
              (by dsimp only; rw [h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)]; rfl)⟩⟩),
         fun p q => Prod.ext
           (Subtype.ext (funext fun n => Prod.ext (ab_neg_add _ _ _) rfl))
           (Subtype.ext (funext fun _ => rfl))⟩
      comm := fun k ⟨⟨a, c⟩, ⟨b, d⟩⟩ => by
        dsimp only [hocolim, coneDirectTower, hocolimMap, cone, coneMap,
          hocolimShiftMap, coprodChainMap, coprodComplex, coprodAb, prodAb2]
        apply Prod.ext
        · apply Subtype.ext; funext n
          apply Prod.ext
          · dsimp only; rw [hom_map_neg, ab_neg_neg]
          · dsimp only; rw [hom_map_neg, ab_neg_add, ab_neg_neg]
        · apply Subtype.ext; funext n
          cases n with
          | zero =>
            apply Prod.ext
            · dsimp only
              rw [ab_neg_add]
            · dsimp only
              rw [← ((Y.obj 0).obj (k + 1)).add_assoc,
                  ((Y.obj 0).obj (k + 1)).add_comm (b.1 0),
                  ((Y.obj 0).obj (k + 1)).add_assoc]
          | succ m =>
            apply Prod.ext
            · dsimp only
              rw [hom_map_neg, ab_neg_add, ab_neg_add, ab_neg_neg]
            · dsimp only
              let A := (Y.obj (m + 1)).obj (k + 1)
              rw [A.add_assoc, A.add_assoc,
                  A.add_comm (((U.u (m + 1)).f (k + 1)).toFun (c.1 (m + 1)))]
              rw [← A.add_assoc (b.1 (m + 1)),
                  A.add_comm (((Y.obj (m + 1)).d k).toFun (d.1 (m + 1))),
                  ← A.add_assoc, A.add_comm (A.add (b.1 (m + 1)) _), A.add_assoc, A.add_assoc] }
  let eZ : ChainIso (hocolim (coneDirectTower U)) (cone (hocolimMap U)) :=
    { toMap := eZ_to
      invMap := eZ_inv
      left_inv := fun k ⟨p, q⟩ => Prod.ext
        (Subtype.ext (funext fun n => Prod.ext (ab_neg_neg _ (p.1 n).1) rfl))
        (Subtype.ext (funext fun _ => rfl))
      right_inv := fun k ⟨⟨a, c⟩, ⟨b, d⟩⟩ => Prod.ext
        (Prod.ext (Subtype.ext (funext fun n => ab_neg_neg _ (a.1 n))) (Subtype.ext (funext fun _ => rfl)))
        (Prod.ext (Subtype.ext (funext fun _ => rfl)) (Subtype.ext (funext fun _ => rfl))) }
  exact
    { eX := chainIsoRefl (hocolim X)
      eY := chainIsoRefl (hocolim Y)
      eZ := eZ
      comm_u := fun _ _ => rfl
      comm_v := fun k ⟨p, q⟩ => by
        dsimp only [hocolimTowerTriangle, standardTriangle, coneIncl, hocolimMap,
          coneMap, coprodChainMap, cone, coprodComplex, coprodAb, eZ, eZ_to, chainIsoRefl, ChainMap.id]
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext; funext n; exact (ab_neg_zero _).symm
          · apply Subtype.ext; funext n; rfl
        · apply Prod.ext <;> (apply Subtype.ext; funext n; rfl)
      comm_w := fun k ⟨p, q⟩ => by
        dsimp only [hocolimTowerTriangle, standardTriangle, coneProj, hocolimShiftToShiftHocolim,
          hocolimMap, coneMap, coprodChainMap, ChainMap.comp, eZ, eZ_to, chainIsoRefl, ChainMap.id]
        apply Prod.ext <;> (apply Subtype.ext; funext n; rfl) }

/-- Finite prefix sum `∑_{i < N} f i` in an `AbGroup`. -/
private def abSum (A : AbGroup) (f : Nat → A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (abSum A f n) (f n)

private lemma abSum_add (A : AbGroup) (f g : Nat → A.Carrier) (N : Nat) :
    abSum A (fun n => A.add (f n) (g n)) N = A.add (abSum A f N) (abSum A g N) := by
  induction N with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    dsimp only [abSum]
    rw [ih, ab_add4]

private lemma abSum_map {A B : AbGroup} (φ : AbHom A B) (f : Nat → A.Carrier) (N : Nat) :
    φ.toFun (abSum A f N) = abSum B (fun n => φ.toFun (f n)) N := by
  induction N with
  | zero => exact hom_map_zero φ
  | succ n ih =>
    dsimp only [abSum]
    rw [φ.map_add, ih]

private lemma abSum_eq_of_zero_above (A : AbGroup) (f : Nat → A.Carrier) {M N : Nat}
    (hMN : M ≤ N) (h0 : ∀ n, M ≤ n → f n = A.zero) :
    abSum A f N = abSum A f M := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
    subst hM0; rfl
  | succ n ih =>
    by_cases h : M ≤ n
    · dsimp only [abSum]
      rw [h0 n h, A.add_zero, ih h]
    · have hEq : M = n + 1 := by omega
      subst hEq; rfl

private noncomputable def coprodSum (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) : A.Carrier :=
  abSum A x.1 (Classical.choose x.2)

private lemma coprodSum_eq (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) (N : Nat)
    (hN : ∀ n, N ≤ n → x.1 n = A.zero) :
    coprodSum A x = abSum A x.1 N := by
  dsimp only [coprodSum]
  let M := Classical.choose x.2
  have hM : ∀ n, M ≤ n → x.1 n = A.zero := Classical.choose_spec x.2
  have h1 := abSum_eq_of_zero_above A x.1 (Nat.le_max_left M N) hM
  have h2 := abSum_eq_of_zero_above A x.1 (Nat.le_max_right M N) hN
  exact h1.symm.trans h2

private lemma coprodSum_add (A : AbGroup) (x y : (coprodAb (fun _ => A)).Carrier) :
    coprodSum A ((coprodAb (fun _ => A)).add x y) = A.add (coprodSum A x) (coprodSum A y) := by
  rcases x.2 with ⟨N1, h1⟩
  rcases y.2 with ⟨N2, h2⟩
  let N := max N1 N2
  have h1' : ∀ n, N ≤ n → x.1 n = A.zero := fun n hn => h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' : ∀ n, N ≤ n → y.1 n = A.zero := fun n hn => h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h12 : ∀ n, N ≤ n → A.add (x.1 n) (y.1 n) = A.zero := fun n hn => by
    rw [h1' n hn, h2' n hn, A.zero_add]
  rw [coprodSum_eq A _ N h12, coprodSum_eq A x N h1', coprodSum_eq A y N h2']
  exact abSum_add A x.1 y.1 N

/-- Tail sum `∑_{i > m} f i` for finitely supported `f : ℕ → A`. -/
private noncomputable def coprodTail (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) (m : Nat) : A.Carrier :=
  coprodSum A ⟨fun n => if m < n then x.1 n else A.zero,
    let ⟨N, hN⟩ := x.2
    ⟨N, fun n hn => if hmn : m < n then (if_pos hmn).trans (hN n hn) else if_neg hmn⟩⟩

private lemma coprodTail_add (A : AbGroup) (x y : (coprodAb (fun _ => A)).Carrier) (m : Nat) :
    coprodTail A ((coprodAb (fun _ => A)).add x y) m = A.add (coprodTail A x m) (coprodTail A y m) := by
  dsimp only [coprodTail]
  erw [← coprodSum_add]
  apply congrArg (coprodSum A)
  apply Subtype.ext; funext n; dsimp only [coprodAb]
  by_cases hmn : m < n
  · simp [hmn]
  · simp [hmn]; exact (A.zero_add _).symm

private lemma coprodTail_eq_zero (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) {N m : Nat}
    (hN : ∀ n, N ≤ n → x.1 n = A.zero) (hm : N ≤ m) :
    coprodTail A x m = A.zero := by
  dsimp only [coprodTail]
  erw [coprodSum_eq A _ 0 (fun n _ => if h : m < n then (if_pos h).trans (hN n (by omega)) else if_neg h)]
  rfl

private lemma coprodTail_step (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) (m : Nat) :
    A.add (coprodTail A x (m + 1)) (A.neg (coprodTail A x m)) = A.neg (x.1 (m + 1)) := by
  rcases x.2 with ⟨N0, hN0⟩
  let N := max N0 (m + 2)
  have hN : ∀ n, N ≤ n → x.1 n = A.zero := fun n hn => hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hstep : ∀ K : Nat, m + 1 < K →
      A.add (abSum A (fun n => if m + 1 < n then x.1 n else A.zero) K) (x.1 (m + 1)) =
      abSum A (fun n => if m < n then x.1 n else A.zero) K := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      dsimp only [abSum]
      by_cases hk : m + 1 < k
      · have h1 : (if m + 1 < k then x.1 k else A.zero) = x.1 k := if_pos hk
        have h2 : (if m < k then x.1 k else A.zero) = x.1 k := if_pos (by omega)
        rw [h1, h2, A.add_assoc, A.add_comm (x.1 k) (x.1 (m + 1)), ← A.add_assoc, ih hk]
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        have hzero : ∀ j, j ≤ m + 1 →
            abSum A (fun n => if m + 1 < n then x.1 n else A.zero) j = A.zero := by
          intro j hj
          induction j with
          | zero => rfl
          | succ r ihr =>
            dsimp only [abSum]
            rw [ihr (by omega), if_neg (by omega), A.zero_add]
        have hzero2 : ∀ j, j ≤ m + 1 →
            abSum A (fun n => if m < n then x.1 n else A.zero) j = A.zero := by
          intro j hj
          induction j with
          | zero => rfl
          | succ r ihr =>
            dsimp only [abSum]
            rw [ihr (by omega), if_neg (by omega), A.zero_add]
        rw [hzero (m + 1) (Nat.le_refl _), hzero2 (m + 1) (Nat.le_refl _),
            if_neg (by omega), if_pos (by omega), A.zero_add, A.zero_add]
  have h1 : coprodTail A x (m + 1) = abSum A (fun n => if m + 1 < n then x.1 n else A.zero) N :=
    coprodSum_eq A _ N (fun n hn => if h0 : m + 1 < n then by dsimp only; simp only [if_pos h0]; exact hN n hn else by dsimp only; simp only [if_neg h0])
  have h2 : coprodTail A x m = abSum A (fun n => if m < n then x.1 n else A.zero) N :=
    coprodSum_eq A _ N (fun n hn => if h0 : m < n then by dsimp only; simp only [if_pos h0]; exact hN n hn else by dsimp only; simp only [if_neg h0])
  rw [h1, h2]
  have h := hstep N (by omega)
  rw [← h, ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]

private lemma coprodTail_zero (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) :
    coprodTail A x 0 = A.add (coprodSum A x) (A.neg (x.1 0)) := by
  rcases x.2 with ⟨N0, hN0⟩
  let N := max N0 1
  have hN : ∀ n, N ≤ n → x.1 n = A.zero := fun n hn => hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hstep : ∀ K : Nat, 0 < K →
      A.add (abSum A (fun n => if 0 < n then x.1 n else A.zero) K) (x.1 0) = abSum A x.1 K := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      dsimp only [abSum]
      cases k with
      | zero => dsimp only [abSum]; rw [if_neg (by omega), A.zero_add, A.zero_add]
      | succ r =>
        rw [if_pos (by omega), A.add_assoc, A.add_comm (x.1 (r + 1)) (x.1 0), ← A.add_assoc, ih (by omega)]
  have h1 : coprodTail A x 0 = abSum A (fun n => if 0 < n then x.1 n else A.zero) N :=
    coprodSum_eq A _ N (fun n hn => if h0 : 0 < n then by dsimp only; simp only [if_pos h0]; exact hN n hn else by dsimp only; simp only [if_neg h0])
  have h2 : coprodSum A x = abSum A x.1 N := coprodSum_eq A x N hN
  rw [h1, h2, ← hstep N (by omega), A.add_assoc, ab_add_right_neg, A.add_zero]

private lemma coprodTail_shift (A : AbGroup) (x : (coprodAb (fun _ => A)).Carrier) (m : Nat) :
    coprodTail A ⟨fun n => match n with
      | 0 => x.1 0
      | r + 1 => A.add (x.1 (r + 1)) (A.neg (x.1 r)),
      let ⟨N, hN⟩ := x.2
      ⟨N + 1, fun n hn => by
        cases n with
        | zero => omega
        | succ r =>
          dsimp only
          rw [hN (r + 1) (by omega), hN r (by omega), ab_neg_zero, A.zero_add]⟩⟩ m =
    A.neg (x.1 m) := by
  rcases x.2 with ⟨N0, hN0⟩
  let N := max (N0 + 1) (m + 2)
  have hN : ∀ n, N - 1 ≤ n → x.1 n = A.zero := fun n hn => hN0 n (by omega)
  let s : Nat → A.Carrier := fun n => match n with
    | 0 => x.1 0
    | r + 1 => A.add (x.1 (r + 1)) (A.neg (x.1 r))
  have htelesc : ∀ K : Nat, m < K →
      abSum A (fun n => if m < n then s n else A.zero) K = A.add (x.1 (K - 1)) (A.neg (x.1 m)) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      dsimp only [abSum]
      by_cases hk : m < k
      · rw [if_pos hk, ih hk]
        cases k with
        | zero => omega
        | succ r =>
          dsimp only [s, Nat.succ_sub_one]
          rw [A.add_assoc, A.add_comm (A.neg (x.1 m)), ← A.add_assoc,
              A.add_comm (x.1 (r + 1)) (A.neg (x.1 r)),
              ← A.add_assoc, ab_add_right_neg, A.zero_add]
      · have hkeq : k = m := by omega
        subst k
        have hzero : ∀ j, j ≤ m → abSum A (fun n => if m < n then s n else A.zero) j = A.zero := by
          intro j hj
          induction j with
          | zero => rfl
          | succ r ihr => dsimp only [abSum]; rw [ihr (by omega), if_neg (by omega), A.zero_add]
        rw [hzero m (Nat.le_refl _), if_neg (by omega), A.zero_add, Nat.succ_sub_one, ab_add_right_neg]
  dsimp only [coprodTail]
  erw [coprodSum_eq A _ N (fun n hn => by
    dsimp only; by_cases h : m < n
    · simp only [if_pos h]
      cases n with
      | zero => omega
      | succ r => dsimp only; rw [hN (r + 1) (by omega), hN r (by omega), ab_neg_zero, A.zero_add]
    · simp only [if_neg h])]
  change abSum A (fun n => if m < n then s n else A.zero) N = A.neg (x.1 m)
  rw [htelesc N (by omega), hN (N - 1) (Nat.le_refl _), A.zero_add]

private noncomputable def hocolimConstEquiv (X : ChainComplex) :
    ChainHomotopyEquiv (hocolim (constDirectTower X)) X := by
  let toM : ChainMap (hocolim (constDirectTower X)) X :=
    { f := fun k =>
        ⟨fun p => coprodSum (X.obj k) p.2,
         fun p q => coprodSum_add (X.obj k) p.2 q.2⟩
      comm := fun k ⟨p, q⟩ => by
        dsimp only [hocolim, constDirectTower, cone, hocolimShiftMap, coprodComplex, coprodAb, prodAb2, ChainMap.id]
        have hsum_add : ∀ hpq, coprodSum (X.obj (k + 1))
            ⟨fun n => (X.obj (k + 1)).add
              (match n with
               | 0 => p.1 0
               | m + 1 => (X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m)))
              ((X.d k).toFun (q.1 n)), hpq⟩ =
            (X.obj (k + 1)).add
              (coprodSum (X.obj (k + 1))
                ⟨fun n => match n with
                  | 0 => p.1 0
                  | m + 1 => (X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m)),
                 let ⟨N, hN⟩ := p.2
                 ⟨N + 1, fun n hn => by
                   cases n with
                   | zero => omega
                   | succ m => dsimp only; rw [hN (m + 1) (by omega), hN m (by omega)]; dsimp only [constDirectTower]; rw [ab_neg_zero, (X.obj (k + 1)).zero_add]⟩⟩)
              (coprodSum (X.obj (k + 1))
                ⟨fun n => (X.d k).toFun (q.1 n),
                 let ⟨N, hN⟩ := q.2
                 ⟨N, fun n hn => by dsimp only; exact (congrArg (X.d k).toFun (hN n hn)).trans (hom_map_zero _)⟩⟩) :=
          fun _ => coprodSum_add (X.obj (k + 1))
            ⟨fun n => match n with
              | 0 => p.1 0
              | m + 1 => (X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m)),
             let ⟨N, hN⟩ := p.2
             ⟨N + 1, fun n hn => by
               cases n with
               | zero => omega
               | succ m => dsimp only; rw [hN (m + 1) (by omega), hN m (by omega)]; dsimp only [constDirectTower]; rw [ab_neg_zero, (X.obj (k + 1)).zero_add]⟩⟩
            ⟨fun n => (X.d k).toFun (q.1 n),
             let ⟨N, hN⟩ := q.2
             ⟨N, fun n hn => by dsimp only; exact (congrArg (X.d k).toFun (hN n hn)).trans (hom_map_zero _)⟩⟩
        erw [hsum_add]
        have hshift0 : ∀ h1, coprodSum (X.obj (k + 1))
            ⟨fun n => match n with
              | 0 => p.1 0
              | m + 1 => (X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m)),
             h1⟩ = (X.obj (k + 1)).zero := by
          intro h1
          rcases p.2 with ⟨N, hN⟩
          rw [coprodSum_eq (X.obj (k + 1)) ⟨fun n => match n with | 0 => p.1 0 | m + 1 => (X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m)), h1⟩ (N + 1) (fun n hn => by
            cases n with
            | zero => omega
            | succ m => dsimp only; rw [hN (m + 1) (by omega), hN m (by omega)]; dsimp only [constDirectTower]; rw [ab_neg_zero, (X.obj (k + 1)).zero_add])]
          have htel : ∀ K : Nat, abSum (X.obj (k + 1))
              (fun n => match n with
                | 0 => p.1 0
                | m + 1 => (X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m))) (K + 1) = p.1 K := by
            intro K
            induction K with
            | zero => dsimp only [abSum]; exact (X.obj (k + 1)).zero_add _
            | succ m ih =>
              change (X.obj (k + 1)).add (abSum (X.obj (k + 1)) _ (m + 1))
                ((X.obj (k + 1)).add (p.1 (m + 1)) ((X.obj (k + 1)).neg (p.1 m))) = p.1 (m + 1)
              rw [ih, (X.obj (k + 1)).add_comm (p.1 (m + 1))]
              erw [← (X.obj (k + 1)).add_assoc, ab_add_right_neg, (X.obj (k + 1)).zero_add]
          rw [htel N, hN N (Nat.le_refl _)]; rfl
        have hdsum : ∀ h2, (X.d k).toFun (coprodSum (X.obj k) q) =
            coprodSum (X.obj (k + 1))
              ⟨fun n => (X.d k).toFun (q.1 n), h2⟩ := by
          intro h2
          rcases q.2 with ⟨N, hN⟩
          rw [coprodSum_eq (X.obj k) q N hN,
              coprodSum_eq (X.obj (k + 1)) ⟨fun n => (X.d k).toFun (q.1 n), h2⟩ N (fun n hn => by dsimp only; exact (congrArg (X.d k).toFun (hN n hn)).trans (hom_map_zero _)),
              abSum_map]
        rw [hshift0, (X.obj (k + 1)).zero_add, hdsum] }
  let invM : ChainMap X (hocolim (constDirectTower X)) :=
    { f := fun k =>
        ⟨fun x =>
          ((coprodComplex (constDirectTower X).obj).obj (k + 1) |>.zero,
           ⟨fun n => match n with | 0 => x | _ + 1 => (X.obj k).zero,
            ⟨1, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩⟩),
         fun x y => Prod.ext (Subtype.ext (funext fun _ => ((X.obj (k + 1)).zero_add _).symm))
           (Subtype.ext (funext fun n => by
             cases n with
             | zero => rfl
             | succ _ => exact ((X.obj k).zero_add _).symm))⟩
      comm := fun k x => by
        dsimp only [hocolim, constDirectTower, cone, hocolimShiftMap, coprodComplex, coprodAb, prodAb2, ChainMap.id]
        apply Prod.ext
        · apply Subtype.ext; funext n
          dsimp only; rw [hom_map_zero, ab_neg_zero]
        · apply Subtype.ext; funext n
          cases n with
          | zero =>
            dsimp only; rw [(X.obj (k + 1)).zero_add]
          | succ m =>
            dsimp only; rw [ab_neg_zero, (X.obj (k + 1)).zero_add, (X.obj (k + 1)).zero_add, hom_map_zero] }
  let hRight : ChainHomotopy (ChainMap.comp toM invM) (ChainMap.id X) :=
    { h := fun k => ⟨fun _ => (X.obj (k - 1)).zero, fun _ _ => ((X.obj (k - 1)).zero_add _).symm⟩
      homotopy_eq := fun k x => by
        dsimp only [ChainMap.comp, ChainMap.id, toM, invM]
        erw [coprodSum_eq (X.obj k) _ 1 (fun n hn => by cases n with | zero => omega | succ _ => rfl)]
        dsimp only [abSum]
        rw [(X.obj k).zero_add, ab_add_right_neg, hom_map_zero, castDeg_zero, castDeg_zero, (X.obj k).zero_add] }
  let hLeft : ChainHomotopy (ChainMap.comp invM toM) (ChainMap.id (hocolim (constDirectTower X))) :=
    { h := fun k =>
        ⟨fun p =>
          (⟨fun m => castDeg X (Int.sub_add_cancel k 1).symm (coprodTail (X.obj k) p.2 m),
            let ⟨N, hN⟩ := p.2.2
            ⟨N, fun m hm => by dsimp only; exact (congrArg (castDeg X (Int.sub_add_cancel k 1).symm) (coprodTail_eq_zero (X.obj k) p.2 hN hm)).trans (castDeg_zero X (Int.sub_add_cancel k 1).symm)⟩⟩,
           ((coprodComplex (constDirectTower X).obj).obj (k - 1)).zero),
         fun p q => by
           apply Prod.ext
           · apply Subtype.ext; funext m
             change castDeg X (Int.sub_add_cancel k 1).symm (coprodTail (X.obj k) ((coprodAb (fun _ => X.obj k)).add p.2 q.2) m) =
               (X.obj (k - 1 + 1)).add (castDeg X (Int.sub_add_cancel k 1).symm (coprodTail (X.obj k) p.2 m))
                 (castDeg X (Int.sub_add_cancel k 1).symm (coprodTail (X.obj k) q.2 m))
             rw [← castDeg_add]
             apply congrArg (castDeg X (Int.sub_add_cancel k 1).symm)
             exact coprodTail_add (X.obj k) p.2 q.2 m
           · apply Subtype.ext; funext _
             exact ((X.obj (k - 1)).zero_add _).symm⟩
      homotopy_eq := fun k ⟨p, q⟩ => by
        dsimp only [ChainMap.comp, ChainMap.id, toM, invM]
        have hcast_cone : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
            (x : ((hocolim (constDirectTower X)).obj k₁).Carrier),
            castDeg (hocolim (constDirectTower X)) h x =
              (⟨fun n => castDeg X (congrArg (· + 1) h) (x.1.1 n),
                let ⟨N, hN⟩ := x.1.2; ⟨N, fun n hn => by dsimp only; exact (congrArg (castDeg X _) (hN n hn)).trans (castDeg_zero X _)⟩⟩,
               ⟨fun n => castDeg X h (x.2.1 n),
                let ⟨N, hN⟩ := x.2.2; ⟨N, fun n hn => by dsimp only; exact (congrArg (castDeg X _) (hN n hn)).trans (castDeg_zero X _)⟩⟩) := by
          intro k₁ k₂ h x; cases h; rfl
        rw [hcast_cone (Int.sub_add_cancel k 1)]
        erw [hcast_cone (Int.add_sub_cancel k 1)]
        apply Prod.ext
        · apply Subtype.ext; funext m
          dsimp only [hocolim, constDirectTower, cone, hocolimShiftMap, coprodComplex, coprodAb, prodAb2, ChainMap.id]
          rw [(X.obj (k + 1)).zero_add]
          rw [castDeg_d X (Int.sub_add_cancel k 1).symm (congrArg (· + 1) (Int.sub_add_cancel k 1).symm)]
          rw [castDeg_neg, castDeg_trans, castDeg_rfl]
          rw [castDeg_trans, castDeg_rfl]
          have htail_add : ∀ hpf, coprodTail (X.obj (k + 1))
              ⟨fun n => (X.obj (k + 1)).add
                (match n with | 0 => p.1 0 | r + 1 => (X.obj (k + 1)).add (p.1 (r + 1)) ((X.obj (k + 1)).neg (p.1 r)))
                ((X.d k).toFun (q.1 n)), hpf⟩ m =
              (X.obj (k + 1)).add
                ((X.obj (k + 1)).neg (p.1 m))
                ((X.d k).toFun (coprodTail (X.obj k) q m)) := by
            intro hpf
            let pshift : (coprodAb (fun _ => X.obj (k + 1))).Carrier :=
              ⟨fun n => match n with | 0 => p.1 0 | r + 1 => (X.obj (k + 1)).add (p.1 (r + 1)) ((X.obj (k + 1)).neg (p.1 r)),
               let ⟨N, hN⟩ := p.2
               ⟨N + 1, fun n hn => by
                 cases n with
                 | zero => omega
                 | succ r => dsimp only; rw [hN (r + 1) (by omega), hN r (by omega)]; dsimp only [constDirectTower]; rw [ab_neg_zero, (X.obj (k + 1)).zero_add]⟩⟩
            let qd : (coprodAb (fun _ => X.obj (k + 1))).Carrier :=
              ⟨fun n => (X.d k).toFun (q.1 n),
               let ⟨N, hN⟩ := q.2
               ⟨N, fun n hn => by dsimp only; exact (congrArg (X.d k).toFun (hN n hn)).trans (hom_map_zero _)⟩⟩
            have h1 : coprodTail (X.obj (k + 1))
                ⟨fun n => (X.obj (k + 1)).add
                  (match n with | 0 => p.1 0 | r + 1 => (X.obj (k + 1)).add (p.1 (r + 1)) ((X.obj (k + 1)).neg (p.1 r)))
                  ((X.d k).toFun (q.1 n)), hpf⟩ m =
                (X.obj (k + 1)).add (coprodTail (X.obj (k + 1)) pshift m) (coprodTail (X.obj (k + 1)) qd m) :=
              coprodTail_add (X.obj (k + 1)) pshift qd m
            rw [h1]
            erw [coprodTail_shift (X.obj (k + 1)) p m]
            apply congrArg ((X.obj (k + 1)).add ((X.obj (k + 1)).neg (p.1 m)))
            rcases q.2 with ⟨N, hN⟩
            dsimp only [coprodTail]
            rw [coprodSum_eq (X.obj (k + 1)) ⟨fun n => if m < n then qd.1 n else (X.obj (k + 1)).zero, _⟩ N (fun n hn => if hmn : m < n then by dsimp only [qd]; rw [if_pos hmn]; exact (congrArg (X.d k).toFun (hN n hn)).trans (hom_map_zero _) else by dsimp only [qd]; rw [if_neg hmn]),
                coprodSum_eq (X.obj k) ⟨fun n => if m < n then q.1 n else (X.obj k).zero, _⟩ N (fun n hn => if hmn : m < n then (if_pos hmn).trans (hN n hn) else if_neg hmn),
                abSum_map]
            have hfun : (fun n => (X.d k).toFun (if m < n then q.1 n else (X.obj k).zero)) =
                (fun n => if m < n then (X.d k).toFun (q.1 n) else (X.obj (k + 1)).zero) := by
              funext n; by_cases hmn : m < n
              · simp [hmn]
              · simp [hmn]; exact hom_map_zero _
            rw [hfun]
          erw [htail_add]
          rw [← (X.obj (k + 1)).add_assoc,
              (X.obj (k + 1)).add_comm ((X.obj (k + 1)).neg ((X.d k).toFun (coprodTail (X.obj k) q m))),
              (X.obj (k + 1)).add_assoc, (X.obj (k + 1)).add_left_neg, (X.obj (k + 1)).add_zero]
        · apply Subtype.ext; funext m
          dsimp only [hocolim, constDirectTower, cone, hocolimShiftMap, coprodComplex, coprodAb, prodAb2, ChainMap.id]
          rw [castDeg_zero, (X.obj k).add_zero]
          cases m with
          | zero =>
            dsimp only
            rw [hom_map_zero, (X.obj (k - 1 + 1)).add_zero, castDeg_trans, castDeg_rfl]
            exact (coprodTail_zero (X.obj k) q).symm
          | succ r =>
            dsimp only
            rw [(X.obj k).zero_add, hom_map_zero, (X.obj (k - 1 + 1)).add_zero,
                castDeg_add, castDeg_neg, castDeg_trans, castDeg_rfl, castDeg_trans, castDeg_rfl]
            exact (coprodTail_step (X.obj k) q r).symm }
  exact
    { toMap := toM
      invMap := invM
      left_homotopy := hLeft
      right_homotopy := hRight }

/-! ### Part 3: Homotopy Limit of an Inverse Tower of Triangles, Constant Tower, & `lim¹ ≠ 0` -/

private def holimTowerIso {X Y : InverseTower} (U : InverseTowerMap X Y) :
    TriangleIso (holimTowerTriangle U) (standardTriangle (holimMap U)) := by
  let eZ_to : ChainMap (holim (coneInverseTower U)) (cone (holimMap U)) :=
    { f := fun k =>
        ⟨fun p =>
          ((fun n => (p.1 n).1,
            fun n => castDeg (X.obj n) (show k - 1 + 1 = k + 1 - 1 by omega)
              (((X.obj n).obj (k - 1 + 1)).neg (p.2 n).1)),
           (fun n => (p.1 n).2, fun n => (p.2 n).2)),
         fun ⟨p1, p2⟩ ⟨q1, q2⟩ =>
           Prod.ext
             (Prod.ext rfl (funext fun n => by
               change castDeg (X.obj n) _ (((X.obj n).obj (k - 1 + 1)).neg (((X.obj n).obj (k - 1 + 1)).add (p2 n).1 (q2 n).1)) = _
               rw [ab_neg_add, castDeg_add]; rfl))
             rfl⟩
      comm := fun k ⟨p, q⟩ => by
        dsimp only [holim, coneInverseTower, fib, fibMap, coneMap,
          holimShiftMap, prodChainMap, prodAb2]
        apply Prod.ext
        · apply Prod.ext
          · funext n; rfl
          · funext n
            have hcast_cone' : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
                (x : ((cone (U.u n)).obj k₁).Carrier),
                castDeg (cone (U.u n)) h x =
                  (castDeg (X.obj n) (congrArg (· + 1) h) x.1, castDeg (Y.obj n) h x.2) := by
              intro k₁ k₂ h x; cases h; rfl
            conv =>
              rhs
              dsimp only
              rw [castDeg_prod, hcast_cone' (Int.add_sub_cancel k 1).symm]
              dsimp only
              erw [show ∀ (x : ((prodComplex fun n => cone (U.u n)).obj k).Carrier),
                    ((prodComplex fun n => cone (U.u n)).obj k).neg x n = ((cone (U.u n)).obj k).neg (x n) from fun _ => rfl,
                  show ∀ (x y : ((prodComplex fun n => cone (U.u n)).obj k).Carrier),
                    ((prodComplex fun n => cone (U.u n)).obj k).add x y n = ((cone (U.u n)).obj k).add (x n) (y n) from fun _ _ => rfl]
              rw [castDeg_prod, hcast_cone' (Int.sub_add_cancel k 1)]
            dsimp only [cone, holimMap, fib, fibMap, prodChainMap, prodAb, prodAb2]
            erw [prodComplex_neg_apply, castDeg_prod, prodComplex_neg_apply, prodComplex_add_apply, castDeg_prod]
            dsimp only [prodComplex, prodAb, prodAb2]
            rw [castDeg_neg, castDeg_neg, castDeg_add, castDeg_neg, castDeg_trans, castDeg_trans]
            rw [hom_map_neg, castDeg_d (X.obj n) (show k - 1 + 1 = k + 1 - 1 by omega) (show k - 1 + 1 + 1 = k + 1 - 1 + 1 by omega)]
            simp only [castDeg_add, castDeg_neg, castDeg_trans]
        · apply Prod.ext
          · funext n; rfl
          · funext n
            have hcast_cone' : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
                (x : ((cone (U.u n)).obj k₁).Carrier),
                castDeg (cone (U.u n)) h x =
                  (castDeg (X.obj n) (congrArg (· + 1) h) x.1, castDeg (Y.obj n) h x.2) := by
              intro k₁ k₂ h x; cases h; rfl
            conv =>
              rhs
              dsimp only
              rw [castDeg_prod, hcast_cone' (Int.add_sub_cancel k 1).symm]
              dsimp only
              erw [show ∀ (x : ((prodComplex fun n => cone (U.u n)).obj k).Carrier),
                    ((prodComplex fun n => cone (U.u n)).obj k).neg x n = ((cone (U.u n)).obj k).neg (x n) from fun _ => rfl,
                  show ∀ (x y : ((prodComplex fun n => cone (U.u n)).obj k).Carrier),
                    ((prodComplex fun n => cone (U.u n)).obj k).add x y n = ((cone (U.u n)).obj k).add (x n) (y n) from fun _ _ => rfl]
              rw [castDeg_prod, hcast_cone' (Int.sub_add_cancel k 1)]
            dsimp only [cone, holimMap, fib, fibMap, prodChainMap, prodAb, prodAb2]
            erw [prodComplex_add_apply, castDeg_prod, prodComplex_neg_apply, prodComplex_add_apply, castDeg_prod]
            dsimp only [prodComplex, prodAb, prodAb2]
            rw [castDeg_map (U.u n) (show k - 1 + 1 = k + 1 - 1 by omega)]
            rw [hom_map_neg, castDeg_neg]
            simp only [ab_neg_add, castDeg_add, castDeg_neg, castDeg_trans]
            rw [((Y.obj n).obj (k + 1 - 1)).add_comm (((Y.obj n).obj (k + 1 - 1)).neg (castDeg (Y.obj n) _ (((U.u n).f (k - 1 + 1)).toFun (q n).1)))]
            rw [((Y.obj n).obj (k + 1 - 1)).add_assoc]
            rw [((Y.obj n).obj (k + 1 - 1)).add_comm (((Y.obj n).obj (k + 1 - 1)).neg (castDeg (Y.obj n) _ (((Y.obj n).d (k - 1)).toFun (q n).2)))] }
  let invF : ∀ k : Int, AbHom ((cone (holimMap U)).obj k) ((holim (coneInverseTower U)).obj k) :=
    fun k =>
      ⟨fun p =>
        (fun n => (p.1.1 n, p.2.1 n),
         fun n => (castDeg (X.obj n) (show k + 1 - 1 = k - 1 + 1 by omega)
            (((X.obj n).obj (k + 1 - 1)).neg (p.1.2 n)), p.2.2 n)),
       fun p q => Prod.ext rfl (funext fun n => Prod.ext (by
         dsimp only [cone, holim, fib, coneInverseTower, prodComplex, prodAb, prodAb2]
         rw [ab_neg_add, castDeg_add]) rfl)⟩
  have hleft : ∀ k p, (invF k).toFun ((eZ_to.f k).toFun p) = p := fun k ⟨p, q⟩ => Prod.ext rfl
    (funext fun n => Prod.ext (by
      dsimp only [eZ_to, invF]
      rw [← castDeg_neg, castDeg_trans, castDeg_rfl, ab_neg_neg]) rfl)
  have hright : ∀ k p, (eZ_to.f k).toFun ((invF k).toFun p) = p := fun k ⟨⟨a, c⟩, ⟨b, d⟩⟩ => Prod.ext
    (Prod.ext rfl (funext fun n => by
      dsimp only [eZ_to, invF]
      rw [← castDeg_neg, castDeg_trans, castDeg_rfl, ab_neg_neg])) rfl
  let eZ_inv : ChainMap (cone (holimMap U)) (holim (coneInverseTower U)) :=
    { f := invF
      comm := fun k y => by
        have h1 := eZ_to.comm k ((invF k).toFun y)
        rw [hright k y] at h1
        have h2 := congrArg (invF (k + 1)).toFun h1
        rw [hleft (k + 1)] at h2
        exact h2.symm }
  let eZ : ChainIso (holim (coneInverseTower U)) (cone (holimMap U)) :=
    { toMap := eZ_to
      invMap := eZ_inv
      left_inv := hleft
      right_inv := hright }
  exact
    { eX := chainIsoRefl (holim X)
      eY := chainIsoRefl (holim Y)
      eZ := eZ
      comm_u := fun _ _ => rfl
      comm_v := fun k ⟨p, q⟩ => by
        dsimp only [holimTowerTriangle, standardTriangle, coneIncl, holimMap,
          fibMap, prodChainMap, cone, holim, fib, prodComplex, prodAb, prodAb2,
          eZ, eZ_to, chainIsoRefl, ChainMap.id]
        apply Prod.ext
        · apply Prod.ext
          · funext n; rfl
          · funext n; dsimp only; rw [ab_neg_zero, castDeg_zero]
        · apply Prod.ext <;> (funext n; rfl)
      comm_w := fun _ _ => rfl }

private def holimConstEquiv (X : ChainComplex) :
    ChainHomotopyEquiv (holim (constInverseTower X)) X := by
  let toM : ChainMap (holim (constInverseTower X)) X :=
    { f := fun k => ⟨fun p => p.1 0, fun _ _ => rfl⟩
      comm := fun _ _ => rfl }
  let invM : ChainMap X (holim (constInverseTower X)) :=
    { f := fun k => ⟨fun x => (fun _ => x, fun _ => (X.obj (k - 1)).zero),
        fun _ _ => Prod.ext rfl (funext fun _ => ((X.obj (k - 1)).zero_add _).symm)⟩
      comm := fun k x => by
        dsimp only [holim, constInverseTower, fib, holimShiftMap, prodAb2, ChainMap.id]
        apply Prod.ext
        · funext _; rfl
        · funext n
          dsimp only
          rw [castDeg_prod]
          have h0 : (((prodComplex (fun _ => X)).obj k).neg
              (((prodComplex (fun _ => X)).obj k).add
                (fun _ => (X.obj k).add x ((X.obj k).neg x))
                (castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel k 1)
                  (((prodComplex (fun _ => X)).d (k - 1)).toFun (fun _ => (X.obj (k - 1)).zero))))) n =
              (X.obj k).zero := by
            change (X.obj k).neg ((X.obj k).add ((X.obj k).add x ((X.obj k).neg x))
              ((castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel k 1)
                (((prodComplex (fun _ => X)).d (k - 1)).toFun (fun _ => (X.obj (k - 1)).zero))) n)) = _
            rw [castDeg_prod]
            change (X.obj k).neg ((X.obj k).add ((X.obj k).add x ((X.obj k).neg x))
              (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (X.obj (k - 1)).zero))) = _
            rw [hom_map_zero, castDeg_zero, (X.obj k).add_zero, ab_add_right_neg, ab_neg_zero]
          rw [h0, castDeg_zero] }
  let hRight : ChainHomotopy (ChainMap.comp toM invM) (ChainMap.id X) :=
    { h := fun k => ⟨fun _ => (X.obj (k - 1)).zero, fun _ _ => ((X.obj (k - 1)).zero_add _).symm⟩
      homotopy_eq := fun k x => by
        dsimp only [ChainMap.comp, ChainMap.id, toM, invM]
        rw [ab_add_right_neg, hom_map_zero, castDeg_zero, castDeg_zero, (X.obj k).zero_add] }
  let hLeft : ChainHomotopy (ChainMap.comp invM toM) (ChainMap.id (holim (constInverseTower X))) :=
    { h := fun k =>
        ⟨fun p => (fun n => (X.obj (k - 1)).neg (abSum (X.obj (k - 1)) p.2 n), fun _ => (X.obj (k - 1 - 1)).zero),
         fun p q => Prod.ext (funext fun n => by
           dsimp only [holim, constInverseTower, fib, prodComplex, prodAb, prodAb2]
           rw [abSum_add, ab_neg_add])
           (funext fun _ => ((X.obj (k - 1 - 1)).zero_add _).symm)⟩
      homotopy_eq := fun k ⟨p, q⟩ => by
        dsimp only [ChainMap.comp, ChainMap.id, toM, invM]
        have hcast_fib : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
            (x : ((holim (constInverseTower X)).obj k₁).Carrier),
            castDeg (holim (constInverseTower X)) h x =
              (fun n => castDeg X h (x.1 n), fun n => castDeg X (congrArg (· - 1) h) (x.2 n)) := by
          intro k₁ k₂ h x; cases h; rfl
        have hcast_fib2 : ∀ {k₁ k₂ : Int} (h : k₁ = k₂)
            (u : Nat → (X.obj k₁).Carrier) (v : Nat → (X.obj (k₁ - 1)).Carrier),
            castDeg (holim (constInverseTower X)) h (u, v) =
              (fun n => castDeg X h (u n), fun n => castDeg X (congrArg (· - 1) h) (v n)) := by
          intro k₁ k₂ h u v; cases h; rfl
        rw [hcast_fib (Int.sub_add_cancel k 1), hcast_fib2 (Int.add_sub_cancel k 1)]
        apply Prod.ext
        · funext n
          dsimp only [holim, constInverseTower, fib, holimShiftMap, prodAb2, ChainMap.id]
          change (X.obj k).add (p 0) ((X.obj k).neg (p n)) =
            (X.obj k).add
              (castDeg X (Int.sub_add_cancel k 1)
                ((X.d (k - 1)).toFun ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q n))))
              (castDeg X (Int.add_sub_cancel k 1)
                ((X.obj (k + 1 - 1)).neg
                  (abSum (X.obj (k + 1 - 1))
                    (castDeg (prodComplex (fun _ => X)) (Int.add_sub_cancel k 1).symm
                      (((prodComplex (fun _ => X)).obj k).neg
                        (((prodComplex (fun _ => X)).obj k).add
                          (fun n => (X.obj k).add (p n) ((X.obj k).neg (p (n + 1))))
                          (castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel k 1)
                            (((prodComplex (fun _ => X)).d (k - 1)).toFun q))))) n)))
          have hsum_cast : abSum (X.obj (k + 1 - 1))
              (castDeg (prodComplex (fun _ => X)) (Int.add_sub_cancel k 1).symm
                (((prodComplex (fun _ => X)).obj k).neg
                  (((prodComplex (fun _ => X)).obj k).add
                    (fun n => (X.obj k).add (p n) ((X.obj k).neg (p (n + 1))))
                    (castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel k 1)
                      (((prodComplex (fun _ => X)).d (k - 1)).toFun q))))) n =
              castDeg X (Int.add_sub_cancel k 1).symm
                ((X.obj k).neg ((X.obj k).add ((X.obj k).add (p 0) ((X.obj k).neg (p n)))
                  (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (abSum (X.obj (k - 1)) q n))))) := by
            induction n with
            | zero =>
              dsimp only [abSum]
              rw [hom_map_zero, castDeg_zero, (X.obj k).add_zero]
              let p0 : (X.obj k).Carrier := p 0
              change (X.obj (k + 1 - 1)).zero = castDeg X (Int.add_sub_cancel k 1).symm
                ((X.obj k).neg ((X.obj k).add p0 ((X.obj k).neg p0)))
              rw [ab_add_right_neg, ab_neg_zero, castDeg_zero]
            | succ r ih =>
              dsimp only [abSum]
              rw [ih, castDeg_prod]
              have hstep_r : (((prodComplex (fun _ => X)).obj k).neg
                  (((prodComplex (fun _ => X)).obj k).add
                    (fun n => (X.obj k).add (p n) ((X.obj k).neg (p (n + 1))))
                    (castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel k 1)
                      (((prodComplex (fun _ => X)).d (k - 1)).toFun q)))) r =
                  (X.obj k).neg ((X.obj k).add ((X.obj k).add (p r) ((X.obj k).neg (p (r + 1))))
                    (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun (q r)))) := by
                change (X.obj k).neg ((X.obj k).add ((X.obj k).add (p r) ((X.obj k).neg (p (r + 1))))
                  ((castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel k 1)
                    (((prodComplex (fun _ => X)).d (k - 1)).toFun q)) r)) = _
                rw [castDeg_prod]; rfl
              rw [hstep_r, ← castDeg_add, ← ab_neg_add]
              apply congrArg (castDeg X (Int.add_sub_cancel k 1).symm)
              apply congrArg (X.obj k).neg
              rw [ab_add4]
              congr 1
              · let p0 : (X.obj k).Carrier := p 0
                let pr : (X.obj k).Carrier := p r
                let pr1 : (X.obj k).Carrier := p (r + 1)
                change (X.obj k).add ((X.obj k).add p0 ((X.obj k).neg pr)) ((X.obj k).add pr ((X.obj k).neg pr1)) =
                  (X.obj k).add p0 ((X.obj k).neg pr1)
                rw [(X.obj k).add_assoc, ← (X.obj k).add_assoc ((X.obj k).neg pr) pr,
                    (X.obj k).add_left_neg, (X.obj k).zero_add]
              · let sq : (X.obj (k - 1)).Carrier := abSum (X.obj (k - 1)) q r
                let qr : (X.obj (k - 1)).Carrier := q r
                change (X.obj k).add (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun sq))
                  (castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun qr)) =
                  castDeg X (Int.sub_add_cancel k 1) ((X.d (k - 1)).toFun ((X.obj (k - 1)).add sq qr))
                rw [← castDeg_add, ← (X.d (k - 1)).map_add]
          rw [hsum_cast, ← castDeg_neg, ab_neg_neg, castDeg_trans, castDeg_rfl]
          rw [hom_map_neg, castDeg_neg, ← (X.obj k).add_assoc,
              (X.obj k).add_comm ((X.obj k).neg (castDeg X _ _)),
              (X.obj k).add_assoc, (X.obj k).add_left_neg, (X.obj k).add_zero]
        · funext n
          dsimp only [holim, constInverseTower, fib, holimShiftMap, prodAb2, ChainMap.id]
          change (X.obj (k - 1)).add (X.obj (k - 1)).zero ((X.obj (k - 1)).neg (q n)) =
            (X.obj (k - 1)).add
              (castDeg X (congrArg (· - 1) (Int.sub_add_cancel k 1))
                (castDeg (prodComplex (fun _ => X)) (Int.add_sub_cancel (k - 1) 1).symm
                  (((prodComplex (fun _ => X)).obj (k - 1)).neg
                    (((prodComplex (fun _ => X)).obj (k - 1)).add
                      (fun n => (X.obj (k - 1)).add ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q n))
                        ((X.obj (k - 1)).neg ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q (n + 1)))))
                      (castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel (k - 1) 1)
                        (((prodComplex (fun _ => X)).d (k - 1 - 1)).toFun (fun _ => (X.obj (k - 1 - 1)).zero))))) n))
              (castDeg X (congrArg (· - 1) (Int.add_sub_cancel k 1)) (X.obj (k + 1 - 1 - 1)).zero)
          rw [castDeg_prod]
          have hstep_n : (((prodComplex (fun _ => X)).obj (k - 1)).neg
              (((prodComplex (fun _ => X)).obj (k - 1)).add
                (fun n => (X.obj (k - 1)).add ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q n))
                  ((X.obj (k - 1)).neg ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q (n + 1)))))
                (castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel (k - 1) 1)
                  (((prodComplex (fun _ => X)).d (k - 1 - 1)).toFun (fun _ => (X.obj (k - 1 - 1)).zero))))) n =
              (X.obj (k - 1)).neg ((X.obj (k - 1)).add
                ((X.obj (k - 1)).add ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q n))
                  ((X.obj (k - 1)).neg ((X.obj (k - 1)).neg (abSum (X.obj (k - 1)) q (n + 1)))))
                (castDeg X (Int.sub_add_cancel (k - 1) 1) ((X.d (k - 1 - 1)).toFun (X.obj (k - 1 - 1)).zero))) := by
            change (X.obj (k - 1)).neg ((X.obj (k - 1)).add _
              ((castDeg (prodComplex (fun _ => X)) (Int.sub_add_cancel (k - 1) 1)
                (((prodComplex (fun _ => X)).d (k - 1 - 1)).toFun (fun _ => (X.obj (k - 1 - 1)).zero))) n)) = _
            rw [castDeg_prod]; rfl
          rw [hstep_n]
          rw [(X.obj (k - 1)).zero_add, castDeg_zero, (X.obj (k - 1)).add_zero]
          rw [hom_map_zero, castDeg_zero, (X.obj (k - 1)).add_zero]
          dsimp only [abSum]
          rw [castDeg_trans, castDeg_rfl]
          let s := abSum (X.obj (k - 1)) q n
          let y : (X.obj (k - 1)).Carrier := q n
          change (X.obj (k - 1)).neg y =
            (X.obj (k - 1)).neg ((X.obj (k - 1)).add ((X.obj (k - 1)).neg s)
              ((X.obj (k - 1)).neg ((X.obj (k - 1)).neg ((X.obj (k - 1)).add s y))))
          rw [ab_neg_add, ab_neg_neg, ab_neg_neg, ab_neg_add, ← (X.obj (k - 1)).add_assoc,
              ab_add_right_neg, (X.obj (k - 1)).zero_add] }
  exact
    { toMap := toM
      invMap := invM
      left_homotopy := hLeft
      right_homotopy := hRight }

private lemma pow2_dvd_zero {a : Int} (h : ∀ k : Nat, ∃ b : Int, a = (2 ^ k : Nat) * b) : a = 0 := by
  apply Classical.byContradiction
  intro ha
  rcases h (a.natAbs + 1) with ⟨b, hb⟩
  have h1 : a.natAbs = (2 ^ (a.natAbs + 1)) * b.natAbs := by
    have := congrArg Int.natAbs hb
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have hlt : a.natAbs < 2 ^ (a.natAbs + 1) := by
    have hpow : ∀ m : Nat, m < 2 ^ m := by
      intro m; induction m with
      | zero => omega
      | succ r ih =>
        have : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
        omega
    have := hpow (a.natAbs + 1); omega
  cases hb0 : b.natAbs with
  | zero => rw [hb0, Nat.mul_zero] at h1; exact ha (Int.natAbs_eq_zero.mp h1)
  | succ r =>
    have : 2 ^ (a.natAbs + 1) ≤ (2 ^ (a.natAbs + 1)) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
    rw [hb0] at h1; omega

private lemma holim_timesTwo_H0 : HasZeroH0 (holim timesTwoTower) := by
  intro ⟨p, q⟩ hz
  let p' : Nat → Int := p
  have hstep : ∀ n : Nat, p' n = 2 * p' (n + 1) := by
    intro n
    have h := congrFun (congrArg Prod.snd hz) n
    change -(p' n + -(p' (n + 1) + p' (n + 1)) + 0) = 0 at h
    omega
  have hp0 : ∀ n : Nat, p' n = 0 := by
    intro n
    apply pow2_dvd_zero
    intro k
    induction k generalizing n with
    | zero => exact ⟨p' n, by omega⟩
    | succ r ih =>
      rcases ih (n + 1) with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      have h1 := hstep n
      rw [hb] at h1
      have hpow : ((2 ^ (r + 1) : Nat) : Int) = 2 * ((2 ^ r : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; rfl
      rw [hpow, Int.mul_assoc]; exact h1
  refine ⟨(fun _ => (), fun _ => ()), ?_⟩
  apply Prod.ext
  · funext n
    change (0 : Int) = p' n
    exact (hp0 n).symm
  · funext n; rfl

private lemma holim_timesTwo_H1 : HasNonzeroH1 (holim timesTwoTower) := by
  let b : Nat → Int := fun n => if n % 2 = 0 then 1 else 0
  refine ⟨(fun _ => (), fun n => b n), ?_, ?_⟩
  · apply Prod.ext
    · funext _; rfl
    · funext _; rfl
  · intro ⟨p, q⟩ hdz
    let p' : Nat → Int := p
    have hstep : ∀ n : Nat, 2 * p' (n + 1) - p' n = b n := by
      intro n
      have h := congrFun (congrArg Prod.snd hdz) n
      change -(p' n + -(p' (n + 1) + p' (n + 1)) + 0) = b n at h
      omega
    have heven : ∀ k : Nat, 3 * p' (2 * k) - 1 = 4 * (3 * p' (2 * (k + 1)) - 1) := by
      intro k
      have h1 := hstep (2 * k)
      have h2 := hstep (2 * k + 1)
      have hb1 : b (2 * k) = 1 := by dsimp only [b]; rw [if_pos (by omega)]
      have hb2 : b (2 * k + 1) = 0 := by dsimp only [b]; rw [if_neg (by omega)]
      rw [hb1] at h1; rw [hb2] at h2
      have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hidx]; omega
    have hzero : 3 * p' 0 - 1 = 0 := by
      apply pow2_dvd_zero
      intro k
      have h4 : ∀ m : Nat, ∃ c : Int, 3 * p' 0 - 1 = ((4 ^ m : Nat) : Int) * c := by
        intro m
        have hiter : ∀ j : Nat, 3 * p' 0 - 1 = ((4 ^ j : Nat) : Int) * (3 * p' (2 * j) - 1) := by
          intro j
          induction j with
          | zero => simp
          | succ t iht =>
            rw [iht, heven t, Nat.pow_succ, Int.natCast_mul, Int.mul_assoc]; rfl
        exact ⟨3 * p' (2 * m) - 1, hiter m⟩
      rcases h4 k with ⟨c, hc⟩
      refine ⟨((2 ^ k : Nat) : Int) * c, ?_⟩
      rw [hc, ← Int.mul_assoc, ← Int.natCast_mul]
      have hpow : ∀ m : Nat, 2 ^ m * 2 ^ m = 4 ^ m := by
        intro m
        induction m with
        | zero => rfl
        | succ r ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have : 2 ^ r * 2 * (2 ^ r * 2) = (2 ^ r * 2 ^ r) * 4 := by
            rw [Nat.mul_assoc, Nat.mul_left_comm 2 (2 ^ r) 2, ← Nat.mul_assoc (2 ^ r) (2 ^ r)]
          rw [this, ih]
      rw [hpow k]
    omega

end OMA.S_mo_110360

theorem OMA.solution : type_of% @OMA.S_mo_110360.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C D f g α β hsq
    exact ⟨⟨OMA.S_mo_110360.fubiniConeCone f g α β hsq⟩,
           ⟨OMA.S_mo_110360.fubiniConeFib f g α β hsq⟩⟩
  · refine ⟨?_, ?_⟩
    · intro X Y U
      exact ⟨⟨OMA.S_mo_110360.hocolimTowerIso U⟩,
             ⟨_, _, OMA.S_mo_110360.hocolimMap U, ⟨OMA.S_mo_110360.hocolimTowerIso U⟩⟩⟩
    · intro X
      exact ⟨OMA.S_mo_110360.hocolimConstEquiv X⟩
  · refine ⟨?_, ?_, OMA.S_mo_110360.holim_timesTwo_H0, OMA.S_mo_110360.holim_timesTwo_H1⟩
    · intro X Y U
      exact ⟨⟨OMA.S_mo_110360.holimTowerIso U⟩,
             ⟨_, _, OMA.S_mo_110360.holimMap U, ⟨OMA.S_mo_110360.holimTowerIso U⟩⟩⟩
    · intro X
      exact ⟨OMA.S_mo_110360.holimConstEquiv X⟩
