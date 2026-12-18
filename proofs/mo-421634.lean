import OMAStatements.S_mo_421634

namespace OMA.S_mo_421634

-- ============================================================================
-- Section 1: Basic AbGrp, nsmul, and IsFiniteType helpers
-- ============================================================================

section AbGrpHelpers

private lemma ab_add_zero (G : AbGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_add_right_neg (G : AbGrp) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private lemma ab_add_left_cancel (G : AbGrp) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private lemma ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_right_neg, G.zero_add]

private lemma ab_neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_right_neg, G.add_left_neg]

private lemma ab_neg_add (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_right_neg, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
      G.add_assoc (G.neg a), ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private lemma ab_eq_of_sub_eq_zero (G : AbGrp) {a b : G.carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, G.add_left_neg, ab_add_zero, G.zero_add] at h1
  exact h1

private lemma ab_nsmul_zero (G : AbGrp) : ∀ n : Nat, nsmul G n G.zero = G.zero
  | 0 => rfl
  | n + 1 => by dsimp [nsmul]; rw [ab_nsmul_zero G n, G.zero_add]

private lemma ab_nsmul_add (G : AbGrp) :
    ∀ (n : Nat) (x y : G.carrier), nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y)
  | 0, _, _ => (G.zero_add G.zero).symm
  | n + 1, x, y => by
    dsimp [nsmul]
    rw [ab_nsmul_add G n x y, G.add_assoc, G.add_assoc]
    apply congrArg (G.add (nsmul G n x))
    rw [← G.add_assoc, G.add_comm (nsmul G n y) x, G.add_assoc]

private lemma ab_nsmul_neg (G : AbGrp) :
    ∀ (n : Nat) (x : G.carrier), nsmul G n (G.neg x) = G.neg (nsmul G n x)
  | 0, _ => (ab_neg_zero G).symm
  | n + 1, x => by
    dsimp [nsmul]
    rw [ab_nsmul_neg G n x, ab_neg_add]

private lemma ab_nsmul_add_nat (G : AbGrp) (x : G.carrier) :
    ∀ m n : Nat, nsmul G (m + n) x = G.add (nsmul G m x) (nsmul G n x)
  | _, 0 => (ab_add_zero G _).symm
  | m, n + 1 => by
    rw [← Nat.add_assoc]
    dsimp [nsmul]
    rw [ab_nsmul_add_nat G x m n, G.add_assoc]

private lemma ab_nsmul_mul (G : AbGrp) (x : G.carrier) :
    ∀ m n : Nat, nsmul G (m * n) x = nsmul G n (nsmul G m x)
  | _, 0 => rfl
  | m, n + 1 => by
    rw [Nat.mul_succ, ab_nsmul_add_nat, ab_nsmul_mul G x m n]
    rfl

private def zsmul (G : AbGrp) : Int → G.carrier → G.carrier
  | Int.ofNat n, x => nsmul G n x
  | Int.negSucc n, x => G.neg (nsmul G (n + 1) x)

private lemma ab_zsmul_add_int (G : AbGrp) (x : G.carrier) (a b : Int) :
    zsmul G (a + b) x = G.add (zsmul G a x) (zsmul G b x) := by
  have hsub : ∀ m n : Nat, zsmul G (Int.ofNat m - Int.ofNat n) x =
      G.add (nsmul G m x) (G.neg (nsmul G n x)) := by
    intro m n
    by_cases h : n ≤ m
    · have heq : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := by
        change (m : Int) - (n : Int) = ((m - n : Nat) : Int); omega
      rw [heq]; dsimp [zsmul]
      apply ab_add_left_cancel G (a := nsmul G n x)
      rw [← ab_nsmul_add_nat, Nat.add_sub_of_le h, G.add_comm (nsmul G n x),
          G.add_assoc, G.add_left_neg, ab_add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      have heq : Int.ofNat m - Int.ofNat n = Int.negSucc (n - m - 1) := by
        change (m : Int) - (n : Int) = Int.negSucc (n - m - 1); omega
      rw [heq]; dsimp [zsmul]
      apply ab_add_left_cancel G (a := nsmul G (n - m - 1 + 1) x)
      rw [ab_add_right_neg]
      have h1 : n - m - 1 + 1 + m = n := by omega
      rw [← G.add_assoc, ← ab_nsmul_add_nat, h1, ab_add_right_neg]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ab_nsmul_add_nat G x m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [heq]; exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [heq, hsub n (m + 1), G.add_comm]; rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]; dsimp [zsmul]
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, ab_nsmul_add_nat, ab_neg_add]

private lemma ab_hom_zero {G H : AbGrp} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h := f.map_add G.zero G.zero
  rw [G.zero_add] at h
  apply ab_add_left_cancel H (a := f.toFun G.zero)
  rw [ab_add_zero]; exact h.symm

private lemma ab_hom_neg {G H : AbGrp} (f : AbHom G H) (x : G.carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  apply ab_add_left_cancel H (a := f.toFun x)
  rw [← f.map_add, ab_add_right_neg, ab_hom_zero, ab_add_right_neg]

private lemma ab_hom_nsmul {G H : AbGrp} (f : AbHom G H) :
    ∀ (n : Nat) (x : G.carrier), f.toFun (nsmul G n x) = nsmul H n (f.toFun x)
  | 0, _ => ab_hom_zero f
  | n + 1, x => by dsimp [nsmul]; rw [f.map_add, ab_hom_nsmul f n x]

private lemma grp_act_zero {G : FiniteGrp} {A : AbGrp} (α : GrpAction G A) (g : G.carrier) :
    α.act g A.zero = A.zero := by
  have h := α.act_add g A.zero A.zero
  rw [A.zero_add] at h
  apply ab_add_left_cancel A (a := α.act g A.zero)
  rw [ab_add_zero]; exact h.symm

private lemma grp_act_neg {G : FiniteGrp} {A : AbGrp} (α : GrpAction G A) (g : G.carrier) (a : A.carrier) :
    α.act g (A.neg a) = A.neg (α.act g a) := by
  apply ab_add_left_cancel A (a := α.act g a)
  rw [← α.act_add, ab_add_right_neg, grp_act_zero, ab_add_right_neg]

private lemma grp_act_nsmul {G : FiniteGrp} {A : AbGrp} (α : GrpAction G A) (g : G.carrier) :
    ∀ (n : Nat) (a : A.carrier), α.act g (nsmul A n a) = nsmul A n (α.act g a)
  | 0, _ => grp_act_zero α g
  | n + 1, a => by dsimp [nsmul]; rw [α.act_add, grp_act_nsmul α g n a]

end AbGrpHelpers

-- ============================================================================
-- Section 2: Finiteness combinators (`IsFiniteType`)
-- ============================================================================

section FiniteHelpers

private lemma isFinite_surj {α β : Type} (hα : IsFiniteType α) (g : α → β)
    (hg : ∀ b : β, ∃ a : α, g a = b) : IsFiniteType β := by
  rcases hα with ⟨n, f, hf⟩
  refine ⟨n, fun i => g (f i), fun b => ?_⟩
  rcases hg b with ⟨a, rfl⟩
  rcases hf a with ⟨i, rfl⟩
  exact ⟨i, rfl⟩

private lemma isFinite_inj {α β : Type} (hβ : IsFiniteType β) (g : α → β)
    (hg : ∀ x y : α, g x = g y → x = y) : IsFiniteType α := by
  classical
  by_cases hne : Nonempty α
  · rcases hne with ⟨a0⟩
    rcases hβ with ⟨n, f, hf⟩
    refine ⟨n, fun i => if h : ∃ a : α, g a = f i then Classical.choose h else a0, fun a => ?_⟩
    rcases hf (g a) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hex : ∃ a' : α, g a' = f i := ⟨a, hi.symm⟩
    dsimp only; rw [dif_pos hex]
    exact hg _ a (by rw [Classical.choose_spec hex, hi])
  · exact ⟨0, fun i => Fin.elim0 i, fun a => False.elim (hne ⟨a⟩)⟩

private lemma isFinite_prod {α β : Type} (hα : IsFiniteType α) (hβ : IsFiniteType β) :
    IsFiniteType (α × β) := by
  rcases hα with ⟨m, f, hf⟩
  rcases hβ with ⟨n, g, hg⟩
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, fun i => Fin.elim0 i, fun ⟨_, b⟩ => by rcases hg b with ⟨i, _⟩; exact Fin.elim0 i⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨m * n, fun k =>
      (f ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm _ _))⟩,
       g ⟨k.val % n, Nat.mod_lt _ hn_pos⟩), fun ⟨a, b⟩ => ?_⟩
    rcases hf a with ⟨i, rfl⟩
    rcases hg b with ⟨j, rfl⟩
    have hlt : i.val * n + j.val < m * n := by
      have h1 : i.val * n + j.val < (i.val + 1) * n := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right n i.isLt)
    refine ⟨⟨i.val * n + j.val, hlt⟩, ?_⟩
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    exact Prod.ext (congrArg f (Fin.ext hdiv)) (congrArg g (Fin.ext hmod))

private lemma isFinite_fin (n : Nat) : IsFiniteType (Fin n) :=
  ⟨n, id, fun i => ⟨i, rfl⟩⟩

private lemma isFinite_fin_fun {β : Type} (hβ : IsFiniteType β) :
    ∀ n : Nat, IsFiniteType (Fin n → β)
  | 0 => ⟨1, fun _ i => Fin.elim0 i, fun g => ⟨⟨0, Nat.zero_lt_one⟩, funext fun i => Fin.elim0 i⟩⟩
  | n + 1 => by
    have h1 := isFinite_prod hβ (isFinite_fin_fun hβ n)
    refine isFinite_surj h1 (fun p i =>
      match i with
      | ⟨0, _⟩ => p.1
      | ⟨k + 1, hk⟩ => p.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩) ?_
    intro g
    refine ⟨(g ⟨0, Nat.zero_lt_succ n⟩, fun k => g ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩), ?_⟩
    funext i; cases i with | mk v hv => cases v <;> rfl

private lemma isFinite_fun {α β : Type} (hα : IsFiniteType α) (hβ : IsFiniteType β) :
    IsFiniteType (α → β) := by
  rcases hα with ⟨n, f, hf⟩
  refine isFinite_inj (isFinite_fin_fun hβ n) (fun g i => g (f i)) ?_
  intro g1 g2 heq
  funext a
  rcases hf a with ⟨i, rfl⟩
  exact congrFun heq i

end FiniteHelpers

-- ============================================================================
-- Section 3: Prüfer p-group properties (p-torsion is finite, divisible)
-- ============================================================================

section PruferHelpers

private lemma quot_exact {α : Type} {R : α → α → Prop} (heqv : Equivalence R)
    {a b : α} (h : Quot.mk R a = Quot.mk R b) : R a b := by
  let P : Quot R → Prop :=
    Quot.lift (fun y => R a y) (fun _ _ hy => propext ⟨fun h1 => heqv.trans h1 hy, fun h2 => heqv.trans h2 (heqv.symm hy)⟩)
  have h1 : R a a = R a b := congrArg P h
  exact h1 ▸ heqv.refl a

private lemma prufer_nsmul_mk (p : Nat) :
    ∀ (n : Nat) (a : Int) (k : Nat),
      nsmul (pruferGrp p) n (Quot.mk (PruferRel p) (a, k)) =
      Quot.mk (PruferRel p) (Int.ofNat n * a, k)
  | 0, a, k => by
    apply Quot.sound
    refine ⟨0, ?_⟩
    change 0 * Int.ofNat (p ^ k) - (0 * a) * Int.ofNat (p ^ 0) = 0 * Int.ofNat (p ^ (0 + k))
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.sub_self]
  | n + 1, a, k => by
    dsimp [nsmul]
    rw [prufer_nsmul_mk p n a k]
    change Quot.mk (PruferRel p) (pruferAddRaw p (Int.ofNat n * a, k) (a, k)) = _
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    have hpow : Int.ofNat (p ^ (k + k)) = Int.ofNat (p ^ k) * Int.ofNat (p ^ k) := by
      rw [Nat.pow_add]; rfl
    rw [hpow, Int.zero_mul]
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    exact Int.sub_self _

private lemma prufer_ptorsion_finite (p : Nat) (hp : IsPrimeNat p) :
    IsFiniteType (PTorsion p (pruferGrp p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  -- Surjection from Fin p via i ↦ Quot.mk (i, 1)
  have hmk : ∀ i : Fin p, nsmul (pruferGrp p) p (Quot.mk (PruferRel p) (Int.ofNat i.val, 1)) = (pruferGrp p).zero := by
    intro i
    rw [prufer_nsmul_mk]
    apply Quot.sound
    refine ⟨Int.ofNat i.val, ?_⟩
    change (Int.ofNat p * Int.ofNat i.val) * Int.ofNat (p ^ 0) - 0 * Int.ofNat (p ^ 1) =
      Int.ofNat i.val * Int.ofNat (p ^ (1 + 0))
    have hp0 : Int.ofNat (p ^ 0) = 1 := rfl
    have hp1 : Int.ofNat (p ^ 1) = Int.ofNat p := by rw [Nat.pow_one]
    rw [hp0, hp1, Int.mul_one, Int.zero_mul, Int.sub_zero, Int.mul_comm]
  refine ⟨p, fun i => ⟨Quot.mk (PruferRel p) (Int.ofNat i.val, 1), hmk i⟩, ?_⟩
  rintro ⟨x, hx⟩
  induction x using Quot.ind with | _ ab =>
  rcases ab with ⟨a, k⟩
  -- p * a / p^k ∈ ℤ means ∃ q, p * a * 1 - 0 = q * p^k
  -- Wait: Quot.mk (PruferRel p) (p * a, k) = Quot.mk (PruferRel p) (0, 0)
  -- We need to extract PruferRel from Quot.exact!
  have hrel : PruferRel p (Int.ofNat p * a, k) (0, 0) := by
    have heqv : Equivalence (PruferRel p) := by
      refine ⟨fun x => ⟨0, by rw [Int.sub_self, Int.zero_mul]⟩, ?_, ?_⟩
      · rintro x y ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        rw [Nat.add_comm, Int.neg_mul, ← hq]; omega
      · rintro x y z ⟨q1, hq1⟩ ⟨q2, hq2⟩
        -- (x.1 * p^y.2 - y.1 * p^x.2) * p^z.2 + (y.1 * p^z.2 - z.1 * p^y.2) * p^x.2
        -- = (x.1 * p^z.2 - z.1 * p^x.2) * p^y.2
        -- Wait: we can cancel p^y.2 because p > 0!
        refine ⟨q1 + q2, ?_⟩
        have hpow : ∀ u v : Nat, Int.ofNat (p ^ (u + v)) = Int.ofNat (p ^ u) * Int.ofNat (p ^ v) :=
          fun u v => by rw [Nat.pow_add]; rfl
        have hpy_ne : Int.ofNat (p ^ y.2) ≠ 0 := by
          have : 0 < p ^ y.2 := Nat.pow_pos hp_pos
          change ((p ^ y.2 : Nat) : Int) ≠ 0; omega
        apply Int.eq_of_mul_eq_mul_right hpy_ne
        have hsum : (x.1 * Int.ofNat (p ^ z.2) - z.1 * Int.ofNat (p ^ x.2)) * Int.ofNat (p ^ y.2) =
            (x.1 * Int.ofNat (p ^ y.2) - y.1 * Int.ofNat (p ^ x.2)) * Int.ofNat (p ^ z.2) +
            (y.1 * Int.ofNat (p ^ z.2) - z.1 * Int.ofNat (p ^ y.2)) * Int.ofNat (p ^ x.2) := by
          rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
              Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
              Int.mul_comm (Int.ofNat (p ^ z.2)) (Int.ofNat (p ^ y.2)),
              Int.mul_comm (Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ y.2)),
              Int.mul_comm (Int.ofNat (p ^ z.2)) (Int.ofNat (p ^ x.2))]
          omega
        rw [hsum, hq1, hq2, Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
            Int.mul_assoc, hpow x.2 y.2, hpow y.2 z.2, hpow x.2 z.2]
        have hcomm1 : Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y.2) * Int.ofNat (p ^ z.2) =
            Int.ofNat (p ^ x.2) * Int.ofNat (p ^ z.2) * Int.ofNat (p ^ y.2) := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ y.2)) (Int.ofNat (p ^ z.2)), ← Int.mul_assoc]
        have hcomm2 : Int.ofNat (p ^ y.2) * Int.ofNat (p ^ z.2) * Int.ofNat (p ^ x.2) =
            Int.ofNat (p ^ x.2) * Int.ofNat (p ^ z.2) * Int.ofNat (p ^ y.2) := by
          rw [Int.mul_comm (Int.ofNat (p ^ y.2)) (Int.ofNat (p ^ z.2)),
              Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ y.2)) (Int.ofNat (p ^ x.2)),
              ← Int.mul_assoc, Int.mul_comm (Int.ofNat (p ^ z.2)) (Int.ofNat (p ^ x.2))]
        rw [hcomm1, hcomm2]
    have hx' : Quot.mk (PruferRel p) (Int.ofNat p * a, k) = Quot.mk (PruferRel p) (0, 0) := by
      rw [← prufer_nsmul_mk]; exact hx
    exact quot_exact heqv hx'
  rcases hrel with ⟨q, hq⟩
  change (Int.ofNat p * a) * Int.ofNat (p ^ 0) - 0 * Int.ofNat (p ^ k) =
    q * Int.ofNat (p ^ (k + 0)) at hq
  have hp0 : Int.ofNat (p ^ 0) = 1 := rfl
  rw [hp0, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.add_zero] at hq
  cases k with
  | zero =>
    refine ⟨⟨0, hp_pos⟩, Subtype.ext ?_⟩
    apply Quot.sound
    refine ⟨-a, ?_⟩
    change 0 * Int.ofNat (p ^ 0) - a * Int.ofNat (p ^ 1) = (-a) * Int.ofNat (p ^ (1 + 0))
    rw [Int.zero_mul, Int.zero_sub, Int.neg_mul]
  | succ k =>
    have hpow : Int.ofNat (p ^ (k + 1)) = Int.ofNat p * Int.ofNat (p ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [hpow, ← Int.mul_assoc, Int.mul_comm q (Int.ofNat p), Int.mul_assoc] at hq
    have ha : a = q * Int.ofNat (p ^ k) :=
      Int.eq_of_mul_eq_mul_left (by change (p : Int) ≠ 0; omega) hq
    let r : Nat := Int.toNat (q % (p : Int))
    have hr_lt : r < p := by
      have h1 : 0 ≤ q % (p : Int) := Int.emod_nonneg q (by omega)
      have h2 : q % (p : Int) < (p : Int) := Int.emod_lt_of_pos q (by omega)
      omega
    refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
    apply Quot.sound
    refine ⟨-(q / (p : Int)), ?_⟩
    change Int.ofNat r * Int.ofNat (p ^ (k + 1)) - a * Int.ofNat (p ^ 1) =
      (-(q / (p : Int))) * Int.ofNat (p ^ (1 + (k + 1)))
    have hr_eq : Int.ofNat r = q % (p : Int) := by
      have h1 : 0 ≤ q % (p : Int) := Int.emod_nonneg q (by omega)
      change (r : Int) = q % (p : Int); omega
    have hdiv : (p : Int) * (q / (p : Int)) + q % (p : Int) = q := Int.mul_ediv_add_emod q (p : Int)
    have hpow1 : Int.ofNat (p ^ 1) = (p : Int) := by rw [Nat.pow_one]; rfl
    have hpow2 : Int.ofNat (p ^ (1 + (k + 1))) = (p : Int) * ((p : Int) * Int.ofNat (p ^ k)) := by
      rw [Nat.pow_add, Nat.pow_one, Nat.pow_succ, Nat.mul_comm (p ^ k) p]; rfl
    rw [hr_eq, ha, hpow, hpow1, hpow2]
    change q % (p : Int) * ((p : Int) * Int.ofNat (p ^ k)) -
        q * Int.ofNat (p ^ k) * (p : Int) =
        (-(q / (p : Int))) * ((p : Int) * ((p : Int) * Int.ofNat (p ^ k)))
    have hlhs : q % (p : Int) * ((p : Int) * Int.ofNat (p ^ k)) -
        q * Int.ofNat (p ^ k) * (p : Int) =
        (q % (p : Int) - q) * ((p : Int) * Int.ofNat (p ^ k)) := by
      rw [Int.sub_mul, Int.mul_assoc q, Int.mul_comm (Int.ofNat (p ^ k)) (p : Int)]
    rw [hlhs, show q % (p : Int) - q = -((p : Int) * (q / (p : Int))) by omega,
        Int.neg_mul, Int.neg_mul, Int.mul_comm (p : Int) (q / (p : Int)), Int.mul_assoc]

-- Divisibility of pruferGrp p by p
private lemma prufer_div_p (p : Nat) (x : (pruferGrp p).carrier) :
    ∃ y : (pruferGrp p).carrier, nsmul (pruferGrp p) p y = x := by
  induction x using Quot.ind with | _ ab =>
  rcases ab with ⟨a, k⟩
  refine ⟨Quot.mk (PruferRel p) (a, k + 1), ?_⟩
  rw [prufer_nsmul_mk]
  apply Quot.sound
  refine ⟨0, ?_⟩
  change (Int.ofNat p * a) * Int.ofNat (p ^ k) - a * Int.ofNat (p ^ (k + 1)) =
    0 * Int.ofNat (p ^ (k + 1 + k))
  have hpow : Int.ofNat (p ^ (k + 1)) = Int.ofNat p * Int.ofNat (p ^ k) := by
    rw [Nat.pow_succ, Nat.mul_comm]; rfl
  rw [hpow, Int.zero_mul, Int.mul_comm (Int.ofNat p) a, Int.mul_assoc, Int.sub_self]

-- Divisibility of pruferGrp p by any m > 0 (when p is prime)
private lemma nat_pow_coprime {p u : Nat} (hp : IsPrimeNat p) (hndiv : ¬ p ∣ u) :
    ∀ k : Nat, Nat.gcd u (p ^ k) = 1
  | 0 => Nat.gcd_one_right u
  | k + 1 => by
    have hcop_p : Nat.gcd u p = 1 := by
      have hd := hp.2 (Nat.gcd u p) (Nat.gcd_dvd_right u p)
      rcases hd with h1 | hp_eq
      · exact h1
      · exfalso; exact hndiv (hp_eq ▸ Nat.gcd_dvd_left u p)
    have ih := nat_pow_coprime hp hndiv k
    rw [Nat.pow_succ]
    -- gcd(u, p^k * p) = 1 since gcd(u, p^k) = 1 and gcd(u, p) = 1
    exact Nat.Coprime.mul_right ih hcop_p

private lemma nat_bezout : ∀ (a b : Nat), ∃ s t : Int,
    Int.ofNat a * s + Int.ofNat b * t = Int.ofNat (Nat.gcd a b) := by
  have haux : ∀ N a b : Nat, b ≤ N → ∃ s t : Int,
      Int.ofNat a * s + Int.ofNat b * t = Int.ofNat (Nat.gcd a b) := by
    intro N
    induction N with
    | zero =>
      intro a b hb
      have : b = 0 := by omega
      subst this
      exact ⟨1, 0, by rw [Nat.gcd_zero_right, Int.mul_one, Int.mul_zero, Int.add_zero]⟩
    | succ N ih =>
      intro a b hb
      by_cases hb0 : b = 0
      · subst hb0
        exact ⟨1, 0, by rw [Nat.gcd_zero_right, Int.mul_one, Int.mul_zero, Int.add_zero]⟩
      · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        have hmod_lt : a % b ≤ N := by have := Nat.mod_lt a hb_pos; omega
        obtain ⟨s1, t1, h1⟩ := ih b (a % b) hmod_lt
        -- gcd a b = gcd (a % b) b = gcd b (a % b)
        -- a % b = a - (a / b) * b, so b * s1 + (a - (a / b) * b) * t1 = a * t1 + b * (s1 - (a / b) * t1)
        refine ⟨t1, s1 - Int.ofNat (a / b) * t1, ?_⟩
        have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [← hgcd, ← h1]
        have hdiv : Int.ofNat (a % b) = Int.ofNat a - Int.ofNat b * Int.ofNat (a / b) := by
          have h' : Int.ofNat b * Int.ofNat (a / b) + Int.ofNat (a % b) = Int.ofNat a :=
            congrArg Int.ofNat (Nat.div_add_mod a b)
          omega
        rw [hdiv, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        omega
  intro a b; exact haux b a b (Nat.le_refl b)

private lemma prufer_div_any (p : Nat) (hp : IsPrimeNat p) (m : Nat) (hm : 0 < m)
    (x : (pruferGrp p).carrier) :
    ∃ y : (pruferGrp p).carrier, nsmul (pruferGrp p) m y = x := by
  have hstrong : ∀ N m : Nat, m ≤ N → 0 < m → ∀ x : (pruferGrp p).carrier,
      ∃ y : (pruferGrp p).carrier, nsmul (pruferGrp p) m y = x := by
    intro N
    induction N with
    | zero => intro m hmN hm0; omega
    | succ N ih =>
      intro m hmN hm0 x
      by_cases hdvd : p ∣ m
      · rcases hdvd with ⟨m', hm'⟩
        have hm'_pos : 0 < m' := by
          cases m' with | zero => simp at hm'; omega | succ _ => exact Nat.zero_lt_succ _
        have hm'_lt : m' ≤ N := by
          have : 2 * m' ≤ p * m' := Nat.mul_le_mul_right m' hp.1; omega
        obtain ⟨z, hz⟩ := ih m' hm'_lt hm'_pos x
        obtain ⟨y, hy⟩ := prufer_div_p p z
        refine ⟨y, ?_⟩
        rw [hm', ab_nsmul_mul, hy, hz]
      · induction x using Quot.ind with | _ ab =>
        rcases ab with ⟨a, k⟩
        have hcop : Nat.gcd m (p ^ k) = 1 := nat_pow_coprime hp hdvd k
        obtain ⟨s, t, hbez⟩ := nat_bezout m (p ^ k)
        rw [hcop] at hbez
        change Int.ofNat m * s + Int.ofNat (p ^ k) * t = 1 at hbez
        refine ⟨Quot.mk (PruferRel p) (a * s, k), ?_⟩
        rw [prufer_nsmul_mk]
        apply Quot.sound
        refine ⟨-(a * t), ?_⟩
        change (Int.ofNat m * (a * s)) * Int.ofNat (p ^ k) - a * Int.ofNat (p ^ k) =
          (-(a * t)) * Int.ofNat (p ^ (k + k))
        have hpow : Int.ofNat (p ^ (k + k)) = Int.ofNat (p ^ k) * Int.ofNat (p ^ k) := by
          rw [Nat.pow_add]; rfl
        rw [hpow, ← Int.mul_assoc (-(a * t)), ← Int.sub_mul]
        apply congrArg (· * Int.ofNat (p ^ k))
        have hms : Int.ofNat m * s - 1 = -(Int.ofNat (p ^ k) * t) := by omega
        calc Int.ofNat m * (a * s) - a
            = a * (Int.ofNat m * s - 1) := by
                rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (Int.ofNat m) a, Int.mul_assoc]
          _ = a * (-(Int.ofNat (p ^ k) * t)) := by rw [hms]
          _ = -(a * t) * Int.ofNat (p ^ k) := by
                rw [Int.mul_neg, Int.neg_mul, Int.mul_comm (Int.ofNat (p ^ k)) t, Int.mul_assoc]
  exact hstrong m m (Nat.le_refl m) hm x

end PruferHelpers

-- ============================================================================
-- Section 4: Zorn's Lemma and Baer's Criterion for `pruferGrp p`
-- ============================================================================

section BaerCriterion

open Classical in
private lemma zorn_poset {P : Type} (le : P → P → Prop)
    (hle_refl : ∀ x, le x x)
    (hle_trans : ∀ {x y z}, le x y → le y z → le x z)
    (hle_antisymm : ∀ {x y}, le x y → le y x → x = y)
    (hchain : ∀ C : P → Prop, (∀ x y, C x → C y → le x y ∨ le y x) → ∃ u, ∀ x, C x → le x u) :
    ∃ m : P, ∀ x, le m x → x = m := by
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ x : P, ∃ y : P, le x y ∧ y ≠ x := by
    intro x
    apply Classical.byContradiction
    intro h
    apply hno
    refine ⟨x, fun y hxy => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact h ⟨y, hxy, hne⟩
  -- For any chain C, pick a strict upper bound f C
  let f : (P → Prop) → P := fun C =>
    if h : ∀ x y, C x → C y → le x y ∨ le y x then
      Classical.choose (hstrict (Classical.choose (hchain C h)))
    else Classical.choose (hchain (fun _ => False) (fun _ _ h => False.elim h))
  have hf_ub : ∀ (C : P → Prop) (hC : ∀ x y, C x → C y → le x y ∨ le y x),
      (∀ x, C x → le x (f C)) ∧ ¬ C (f C) := by
    intro C hC
    dsimp [f]; rw [dif_pos hC]
    let u := Classical.choose (hchain C hC)
    have hu : ∀ x, C x → le x u := Classical.choose_spec (hchain C hC)
    have hsu := Classical.choose_spec (hstrict u)
    refine ⟨fun x hx => hle_trans (hu x hx) hsu.1, fun hmem => ?_⟩
    exact hsu.2 (hle_antisymm (hu _ hmem) hsu.1)
  -- Inductive family of "good" (tower) chains
  let Tower (S : (P → Prop) → Prop) : Prop :=
    S (fun _ => False) ∧
    (∀ C, S C → (∀ x y, C x → C y → le x y ∨ le y x) → S (fun z => C z ∨ z = f C)) ∧
    (∀ (F : (P → Prop) → Prop), (∀ C, F C → S C) → S (fun z => ∃ C, F C ∧ C z))
  let Good (C : P → Prop) : Prop := ∀ S, Tower S → S C
  have hGood_empty : Good (fun _ => False) := fun _ hS => hS.1
  have hGood_succ : ∀ C, Good C → (∀ x y, C x → C y → le x y ∨ le y x) → Good (fun z => C z ∨ z = f C) :=
    fun C hC hch S hS => hS.2.1 C (hC S hS) hch
  have hGood_union : ∀ F : (P → Prop) → Prop, (∀ C, F C → Good C) → Good (fun z => ∃ C, F C ∧ C z) :=
    fun F hF S hS => hS.2.2 F (fun C hFC => hF C hFC S hS)
  -- Comparability: for any good C0, if C0 is comparable with all good C (i.e. ∀ C, Good C → C ⊆ C0 ∨ C0 ⊆ C)
  -- Standard Bourbaki-Witt: define Comparable(C0) := ∀ C, Good C → (∀ x, C x → C0 x) ∨ (∀ x, C0 x → C x)
  -- Better: define Ext(C0, C) := (∀ x, C x → C0 x) ∨ (∀ x, C0 x → C x) ∧ ...
  -- Actually, we only need: every good C is a chain AND any two good chains are comparable!
  have hGood_chain_and_comp : ∀ C, Good C →
      (∀ x y, C x → C y → le x y ∨ le y x) ∧
      (∀ D, Good D → (∀ x, D x → C x) ∨ (∀ x, C x → D x)) := by
    let T0 (C0 : P → Prop) : Prop :=
      Good C0 ∧
      (∀ x y, C0 x → C0 y → le x y ∨ le y x) ∧
      (∀ D, Good D → (∀ x, D x → C0 x) ∨ (∀ x, C0 x → D x))
    have hT0 : Tower T0 := by
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨hGood_empty, fun _ _ h => False.elim h, fun _ _ => Or.inr (fun _ h => False.elim h)⟩
      · intro C0 ⟨hC0_good, hC0_ch, hC0_comp⟩ _
        have hsucc_good : Good (fun z => C0 z ∨ z = f C0) := hGood_succ C0 hC0_good hC0_ch
        have hsucc_ch : ∀ x y, (C0 x ∨ x = f C0) → (C0 y ∨ y = f C0) → le x y ∨ le y x := by
          intro x y hx hy
          rcases hx with hx | rfl <;> rcases hy with hy | rfl
          · exact hC0_ch x y hx hy
          · exact Or.inl ((hf_ub C0 hC0_ch).1 x hx)
          · exact Or.inr ((hf_ub C0 hC0_ch).1 y hy)
          · exact Or.inl (hle_refl _)
        refine ⟨hsucc_good, hsucc_ch, fun D hD => ?_⟩
        let S (E : P → Prop) : Prop :=
          Good E ∧ ((∀ x, E x → C0 x) ∨ (∀ x, (C0 x ∨ x = f C0) → E x))
        have hS : Tower S := by
          refine ⟨⟨hGood_empty, Or.inl (fun _ h => False.elim h)⟩, ?_, ?_⟩
          · intro E ⟨hE_good, hE⟩ hE_ch
            refine ⟨hGood_succ E hE_good hE_ch, ?_⟩
            rcases hE with hsub | hsup
            · by_cases heq : ∀ x, C0 x → E x
              · have hEC0 : E = C0 := funext (fun x => propext ⟨hsub x, heq x⟩)
                right; intro x hx
                rcases hx with hx | rfl
                · exact Or.inl (heq x hx)
                · rw [hEC0]; exact Or.inr rfl
              · -- E ⊂ C0, so apply hC0_comp to E ∪ {f E}
                have hEsucc_good : Good (fun z => E z ∨ z = f E) := hGood_succ E hE_good hE_ch
                rcases hC0_comp _ hEsucc_good with h1 | h2
                · left; exact h1
                · -- C0 ⊆ E ∪ {f E}, and ¬(C0 ⊆ E), so f E ∈ C0, hence C0 = E ∪ {f E}!
                  -- Wait: if C0 ⊆ E ∪ {f E}, then for any x ∈ C0, x ∈ E ∨ x = f E.
                  -- Since E ⊆ C0 and f E ∉ E, if f E ∈ C0 then E ∪ {f E} ⊆ C0!
                  by_cases hfE : C0 (f E)
                  · left; intro x hx
                    rcases hx with hx | rfl
                    · exact hsub x hx
                    · exact hfE
                  · exfalso; apply heq; intro x hx
                    rcases h2 x hx with hEx | rfl
                    · exact hEx
                    · exact False.elim (hfE hx)
            · right; intro x hx; exact Or.inl (hsup x hx)
          · intro F hF
            refine ⟨hGood_union F (fun E hFE => (hF E hFE).1), ?_⟩
            by_cases hex : ∃ E, F E ∧ ∀ x, (C0 x ∨ x = f C0) → E x
            · rcases hex with ⟨E, hFE, hsup⟩
              right; intro x hx; exact ⟨E, hFE, hsup x hx⟩
            · left; intro x ⟨E, hFE, hEx⟩
              rcases (hF E hFE).2 with hsub | hsup
              · exact hsub x hEx
              · exact False.elim (hex ⟨E, hFE, hsup⟩)
        rcases (hD S hS).2 with hsub | hsup
        · left; intro x hx; exact Or.inl (hsub x hx)
        · right; exact hsup
      · intro F hF
        refine ⟨hGood_union F (fun C hFC => (hF C hFC).1), ?_, ?_⟩
        · rintro x y ⟨C1, hF1, hx1⟩ ⟨C2, hF2, hy2⟩
          rcases (hF C1 hF1).2.2 C2 (hF C2 hF2).1 with h21 | h12
          · exact (hF C1 hF1).2.1 x y hx1 (h21 y hy2)
          · exact (hF C2 hF2).2.1 x y (h12 x hx1) hy2
        · intro D hD
          by_cases hex : ∃ C, F C ∧ ∀ x, D x → C x
          · rcases hex with ⟨C, hFC, hsub⟩
            left; intro x hx; exact ⟨C, hFC, hsub x hx⟩
          · right; intro x ⟨C, hFC, hCx⟩
            rcases (hF C hFC).2.2 D hD with hDC | hCD
            · exact False.elim (hex ⟨C, hFC, hDC⟩)
            · exact hCD x hCx
    intro C hC
    exact ⟨(hC T0 hT0).2.1, (hC T0 hT0).2.2⟩
  -- Take the union U of all Good chains
  let U : P → Prop := fun x => ∃ C, Good C ∧ C x
  have hU_good : Good U := hGood_union Good (fun _ h => h)
  have hU_ch : ∀ x y, U x → U y → le x y ∨ le y x := (hGood_chain_and_comp U hU_good).1
  have hUsucc_good : Good (fun z => U z ∨ z = f U) := hGood_succ U hU_good hU_ch
  have hfU_in_U : U (f U) := ⟨fun z => U z ∨ z = f U, hUsucc_good, Or.inr rfl⟩
  exact (hf_ub U hU_ch).2 hfU_in_U

-- Partial homomorphism from a subgroup of D to pruferGrp p
private structure PartialHom (D E : AbGrp) where
  dom : D.carrier → Prop
  dom_zero : dom D.zero
  dom_add : ∀ {x y}, dom x → dom y → dom (D.add x y)
  dom_neg : ∀ {x}, dom x → dom (D.neg x)
  toFun : D.carrier → E.carrier
  map_add : ∀ {x y}, dom x → dom y → toFun (D.add x y) = E.add (toFun x) (toFun y)
  map_out : ∀ x, ¬ dom x → toFun x = E.zero

private lemma partialHom_ext {D E : AbGrp} {f g : PartialHom D E}
    (hdom : f.dom = g.dom) (hfun : f.toFun = g.toFun) : f = g := by
  cases f; cases g
  dsimp only at hdom hfun
  subst hdom; subst hfun; rfl

private lemma partialHom_zero {D E : AbGrp} (f : PartialHom D E) : f.toFun D.zero = E.zero := by
  have h := f.map_add f.dom_zero f.dom_zero
  rw [D.zero_add] at h
  apply ab_add_left_cancel E (a := f.toFun D.zero)
  rw [ab_add_zero]; exact h.symm

private lemma partialHom_neg {D E : AbGrp} (f : PartialHom D E) {x : D.carrier} (hx : f.dom x) :
    f.toFun (D.neg x) = E.neg (f.toFun x) := by
  apply ab_add_left_cancel E (a := f.toFun x)
  rw [← f.map_add hx (f.dom_neg hx), ab_add_right_neg, partialHom_zero, ab_add_right_neg]

private lemma partialHom_nsmul {D E : AbGrp} (f : PartialHom D E) :
    ∀ (n : Nat) {x : D.carrier}, f.dom x → f.dom (nsmul D n x) ∧ f.toFun (nsmul D n x) = nsmul E n (f.toFun x)
  | 0, _, _ => ⟨f.dom_zero, partialHom_zero f⟩
  | n + 1, x, hx => by
    obtain ⟨hd, hf⟩ := partialHom_nsmul f n hx
    exact ⟨f.dom_add hd hx, by dsimp [nsmul]; rw [f.map_add hd hx, hf]⟩

private lemma partialHom_zsmul {D E : AbGrp} (f : PartialHom D E) (k : Int) {x : D.carrier} (hx : f.dom x) :
    f.dom (zsmul D k x) ∧ f.toFun (zsmul D k x) = zsmul E k (f.toFun x) := by
  cases k with
  | ofNat n => exact partialHom_nsmul f n hx
  | negSucc n =>
    obtain ⟨hd, hf⟩ := partialHom_nsmul f (n + 1) hx
    exact ⟨f.dom_neg hd, by dsimp [zsmul]; rw [partialHom_neg f hd, hf]⟩

-- Well-ordering of Nat for finding minimal positive n with n • x ∈ dom
private lemma nat_exists_min {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  have haux : ∀ N, (∃ n, n ≤ N ∧ P n) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
    intro N
    induction N with
    | zero =>
      rintro ⟨n, hn, hP⟩
      have : n = 0 := by omega
      subst this
      exact ⟨0, hP, fun k hk => by omega⟩
    | succ N ih =>
      rintro ⟨n, hn, hP⟩
      by_cases hex' : ∃ k, k ≤ N ∧ P k
      · exact ih hex'
      · have hn_eq : n = N + 1 := by
          apply Classical.byContradiction
          intro hne; exact hex' ⟨n, by omega, hP⟩
        subst hn_eq
        exact ⟨N + 1, hP, fun k hk hPk => hex' ⟨k, by omega, hPk⟩⟩
  rcases hex with ⟨n, hP⟩
  exact haux n ⟨n, Nat.le_refl n, hP⟩

-- Single-step extension of a PartialHom to include one new element x ∉ f.dom
open Classical in
private lemma baer_step {D : AbGrp} {p : Nat} (hp : IsPrimeNat p)
    (f : PartialHom D (pruferGrp p)) (x : D.carrier) (_ : ¬ f.dom x) :
    ∃ g : PartialHom D (pruferGrp p),
      (∀ a, f.dom a → g.dom a ∧ g.toFun a = f.toFun a) ∧ g.dom x := by
  let E := pruferGrp p
  -- New domain: { h + k • x | h ∈ f.dom, k : Int }
  let dom' : D.carrier → Prop := fun y => ∃ h : D.carrier, ∃ k : Int, f.dom h ∧ y = D.add h (zsmul D k x)
  have hdom'_sub : ∀ a, f.dom a → dom' a := fun a ha =>
    ⟨a, 0, ha, by dsimp [zsmul, nsmul]; rw [ab_add_zero]⟩
  have hdom'_x : dom' x :=
    ⟨D.zero, 1, f.dom_zero, by dsimp [zsmul, nsmul]; rw [D.zero_add, D.zero_add]⟩
  have hdom'_add : ∀ {y1 y2}, dom' y1 → dom' y2 → dom' (D.add y1 y2) := by
    rintro y1 y2 ⟨h1, k1, hh1, rfl⟩ ⟨h2, k2, hh2, rfl⟩
    refine ⟨D.add h1 h2, k1 + k2, f.dom_add hh1 hh2, ?_⟩
    rw [ab_zsmul_add_int, D.add_assoc, D.add_assoc]
    apply congrArg (D.add h1)
    rw [← D.add_assoc, D.add_comm (zsmul D k1 x) h2, D.add_assoc]
  have hdom'_neg : ∀ {y}, dom' y → dom' (D.neg y) := by
    rintro y ⟨h, k, hh, rfl⟩
    refine ⟨D.neg h, -k, f.dom_neg hh, ?_⟩
    rw [ab_neg_add]
    apply congrArg (D.add (D.neg h))
    apply ab_add_left_cancel D (a := zsmul D k x)
    rw [ab_add_right_neg, ← ab_zsmul_add_int, Int.add_right_neg]; rfl
  -- Choose e : E.carrier such that ∀ k : Int, f.dom (zsmul D k x) → f.toFun (zsmul D k x) = zsmul E k e
  have he_ex : ∃ e : E.carrier, ∀ k : Int, f.dom (zsmul D k x) → f.toFun (zsmul D k x) = zsmul E k e := by
    by_cases hpos : ∃ n : Nat, 0 < n ∧ f.dom (nsmul D n x)
    · obtain ⟨m, ⟨hm_pos, hm_dom⟩, hm_min⟩ := nat_exists_min hpos
      obtain ⟨e, he⟩ := prufer_div_any p hp m hm_pos (f.toFun (nsmul D m x))
      refine ⟨e, fun k hk => ?_⟩
      -- Every k with zsmul D k x ∈ f.dom is a multiple of m
      have hdiv : ∀ n : Nat, f.dom (nsmul D n x) → f.toFun (nsmul D n x) = nsmul E n e := by
        intro n hn
        let q := n / m
        let r := n % m
        have hr_lt : r < m := Nat.mod_lt n hm_pos
        have hqr : m * q + r = n := Nat.div_add_mod n m
        have hr_dom : f.dom (nsmul D r x) := by
          have h1 : nsmul D r x = D.add (nsmul D n x) (D.neg (nsmul D (m * q) x)) := by
            apply ab_add_left_cancel D (a := nsmul D (m * q) x)
            rw [← ab_nsmul_add_nat, hqr, D.add_comm (nsmul D (m * q) x),
                D.add_assoc, D.add_left_neg, ab_add_zero]
          rw [h1]
          exact f.dom_add hn (f.dom_neg (by rw [ab_nsmul_mul]; exact (partialHom_nsmul f q hm_dom).1))
        have hr_zero : r = 0 := by
          apply Classical.byContradiction
          intro hne
          exact hm_min r hr_lt ⟨Nat.pos_of_ne_zero hne, hr_dom⟩
        have hn_eq : n = m * q := by omega
        rw [hn_eq, ab_nsmul_mul, ab_nsmul_mul, (partialHom_nsmul f q hm_dom).2, he]
      cases k with
      | ofNat n => exact hdiv n hk
      | negSucc n =>
        dsimp [zsmul] at hk ⊢
        have hpos_dom : f.dom (nsmul D (n + 1) x) := by
          have := f.dom_neg hk; rw [ab_neg_neg] at this; exact this
        rw [partialHom_neg f hpos_dom, hdiv (n + 1) hpos_dom]
    · refine ⟨E.zero, fun k hk => ?_⟩
      have hk0 : k = 0 := by
        cases k with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ n => exact False.elim (hpos ⟨n + 1, Nat.zero_lt_succ n, hk⟩)
        | negSucc n =>
          dsimp [zsmul] at hk
          have hpos_dom : f.dom (nsmul D (n + 1) x) := by
            have := f.dom_neg hk; rw [ab_neg_neg] at this; exact this
          exact False.elim (hpos ⟨n + 1, Nat.zero_lt_succ n, hpos_dom⟩)
      subst hk0
      exact partialHom_zero f
  rcases he_ex with ⟨e, he⟩
  -- Well-definedness of (h, k) ↦ f.toFun h + zsmul E k e
  have hwd : ∀ h1 h2 k1 k2, f.dom h1 → f.dom h2 →
      D.add h1 (zsmul D k1 x) = D.add h2 (zsmul D k2 x) →
      E.add (f.toFun h1) (zsmul E k1 e) = E.add (f.toFun h2) (zsmul E k2 e) := by
    intro h1 h2 k1 k2 hh1 hh2 heq
    have hdiff : zsmul D (k1 - k2) x = D.add h2 (D.neg h1) := by
      have hsub : k1 - k2 = k1 + (-k2) := rfl
      rw [hsub, ab_zsmul_add_int]
      apply ab_add_left_cancel D (a := h1)
      rw [← D.add_assoc, heq, D.add_assoc h2, ← ab_zsmul_add_int, Int.add_right_neg]
      have hz : zsmul D 0 x = D.zero := rfl
      rw [hz, ab_add_zero, D.add_comm h1, D.add_assoc, D.add_left_neg, ab_add_zero]
    have hk_dom : f.dom (zsmul D (k1 - k2) x) := by
      rw [hdiff]; exact f.dom_add hh2 (f.dom_neg hh1)
    have hfk := he (k1 - k2) hk_dom
    rw [hdiff, f.map_add hh2 (f.dom_neg hh1), partialHom_neg f hh1] at hfk
    -- f h2 - f h1 = (k1 - k2) • e  ⇒  f h1 + k1 • e = f h2 + k2 • e
    apply ab_add_left_cancel E (a := E.neg (f.toFun h1))
    rw [← E.add_assoc, E.add_left_neg, E.zero_add]
    apply ab_add_left_cancel E (a := zsmul E (-k2) e)
    rw [E.add_comm (zsmul E (-k2) e) (zsmul E k1 e), ← ab_zsmul_add_int]
    have hsub : k1 + (-k2) = k1 - k2 := rfl
    rw [hsub, ← hfk]
    rw [E.add_comm (E.neg (f.toFun h1)), E.add_assoc (f.toFun h2),
        E.add_comm (zsmul E k2 e) (E.neg (f.toFun h1)), ← E.add_assoc (f.toFun h2),
        E.add_comm (zsmul E (-k2) e), E.add_assoc, ← ab_zsmul_add_int, Int.add_right_neg]
    have hz : zsmul E 0 e = E.zero := rfl
    rw [hz, ab_add_zero]
  let gFun : D.carrier → E.carrier := fun y =>
    if hy : dom' y then
      let h := Classical.choose hy
      let k := Classical.choose (Classical.choose_spec hy)
      E.add (f.toFun h) (zsmul E k e)
    else E.zero
  have hgFun_eq : ∀ h k, f.dom h → gFun (D.add h (zsmul D k x)) = E.add (f.toFun h) (zsmul E k e) := by
    intro h k hh
    have hy : dom' (D.add h (zsmul D k x)) := ⟨h, k, hh, rfl⟩
    dsimp [gFun]; rw [dif_pos hy]
    have hspec := Classical.choose_spec (Classical.choose_spec hy)
    exact hwd _ h _ k hspec.1 hh hspec.2.symm
  refine ⟨{
    dom := dom'
    dom_zero := hdom'_sub D.zero f.dom_zero
    dom_add := hdom'_add
    dom_neg := hdom'_neg
    toFun := gFun
    map_add := by
      rintro y1 y2 ⟨h1, k1, hh1, rfl⟩ ⟨h2, k2, hh2, rfl⟩
      rw [hgFun_eq h1 k1 hh1, hgFun_eq h2 k2 hh2]
      have heq : D.add (D.add h1 (zsmul D k1 x)) (D.add h2 (zsmul D k2 x)) =
          D.add (D.add h1 h2) (zsmul D (k1 + k2) x) := by
        rw [ab_zsmul_add_int, D.add_assoc, D.add_assoc]
        apply congrArg (D.add h1)
        rw [← D.add_assoc, D.add_comm (zsmul D k1 x) h2, D.add_assoc]
      rw [heq, hgFun_eq (D.add h1 h2) (k1 + k2) (f.dom_add hh1 hh2),
          f.map_add hh1 hh2, ab_zsmul_add_int, E.add_assoc, E.add_assoc]
      apply congrArg (E.add (f.toFun h1))
      rw [← E.add_assoc, E.add_comm (f.toFun h2) (zsmul E k1 e), E.add_assoc]
    map_out := fun y hy => by dsimp [gFun]; rw [dif_neg hy]
  }, ?_, hdom'_x⟩
  intro a ha
  refine ⟨hdom'_sub a ha, ?_⟩
  change gFun a = f.toFun a
  have h1 : gFun a = gFun (D.add a (zsmul D 0 x)) := congrArg gFun (by dsimp [zsmul, nsmul]; rw [ab_add_zero])
  rw [h1, hgFun_eq a 0 ha]
  dsimp [zsmul, nsmul]; exact ab_add_zero E _

-- Full Baer's criterion: extend any PartialHom to a total AbHom D (pruferGrp p)
open Classical in
private lemma baer_extend {D : AbGrp} {p : Nat} (hp : IsPrimeNat p)
    (f0 : PartialHom D (pruferGrp p)) :
    ∃ χ : AbHom D (pruferGrp p), ∀ a, f0.dom a → χ.toFun a = f0.toFun a := by
  let E := pruferGrp p
  let Ext := { f : PartialHom D E // ∀ a, f0.dom a → f.dom a ∧ f.toFun a = f0.toFun a }
  let le : Ext → Ext → Prop := fun f g => ∀ a, f.1.dom a → g.1.dom a ∧ g.1.toFun a = f.1.toFun a
  have hle_refl : ∀ f : Ext, le f f := fun _ _ h => ⟨h, rfl⟩
  have hle_trans : ∀ {f g h : Ext}, le f g → le g h → le f h := fun hfg hgh a ha =>
    let ⟨hg, hgf⟩ := hfg a ha
    let ⟨hh, hhg⟩ := hgh a hg
    ⟨hh, hhg.trans hgf⟩
  have hle_antisymm : ∀ {f g : Ext}, le f g → le g f → f = g := by
    intro f g hfg hgf
    apply Subtype.ext
    apply partialHom_ext
    · funext a; exact propext ⟨fun h => (hfg a h).1, fun h => (hgf a h).1⟩
    · funext a
      by_cases ha : f.1.dom a
      · exact (hfg a ha).2.symm
      · have hga : ¬ g.1.dom a := fun hg => ha (hgf a hg).1
        rw [f.1.map_out a ha, g.1.map_out a hga]
  have hchain : ∀ C : Ext → Prop, (∀ f g, C f → C g → le f g ∨ le g f) → ∃ u : Ext, ∀ f, C f → le f u := by
    intro C hC
    by_cases hne : ∃ f, C f
    · let udom : D.carrier → Prop := fun a => ∃ f : Ext, C f ∧ f.1.dom a
      let ufun : D.carrier → E.carrier := fun a =>
        if h : udom a then (Classical.choose h).1.toFun a else E.zero
      have hufun_eq : ∀ (f : Ext), C f → ∀ a, f.1.dom a → ufun a = f.1.toFun a := by
        intro f hf a ha
        have hu : udom a := ⟨f, hf, ha⟩
        dsimp [ufun]; rw [dif_pos hu]
        let g := Classical.choose hu
        have hg := Classical.choose_spec hu
        rcases hC f g hf hg.1 with hfg | hgf
        · exact (hfg a ha).2
        · exact (hgf a hg.2).2.symm
      let u : PartialHom D E :=
        { dom := udom
          dom_zero := by rcases hne with ⟨f, hf⟩; exact ⟨f, hf, f.1.dom_zero⟩
          dom_add := by
            rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
            rcases hC f g hf hg with hfg | hgf
            · exact ⟨g, hg, g.1.dom_add (hfg x hx).1 hy⟩
            · exact ⟨f, hf, f.1.dom_add hx (hgf y hy).1⟩
          dom_neg := by
            rintro x ⟨f, hf, hx⟩
            exact ⟨f, hf, f.1.dom_neg hx⟩
          toFun := ufun
          map_add := by
            rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
            rcases hC f g hf hg with hfg | hgf
            · have hxg := (hfg x hx).1
              rw [hufun_eq g hg _ (g.1.dom_add hxg hy), hufun_eq g hg x hxg, hufun_eq g hg y hy]
              exact g.1.map_add hxg hy
            · have hyf := (hgf y hy).1
              rw [hufun_eq f hf _ (f.1.dom_add hx hyf), hufun_eq f hf x hx, hufun_eq f hf y hyf]
              exact f.1.map_add hx hyf
          map_out := fun a ha => by dsimp [ufun]; rw [dif_neg ha] }
      have hu_ext : ∀ a, f0.dom a → u.dom a ∧ u.toFun a = f0.toFun a := by
        intro a ha
        rcases hne with ⟨f, hf⟩
        have hfa := f.2 a ha
        exact ⟨⟨f, hf, hfa.1⟩, (hufun_eq f hf a hfa.1).trans hfa.2⟩
      exact ⟨⟨u, hu_ext⟩, fun f hf a ha => ⟨⟨f, hf, ha⟩, hufun_eq f hf a ha⟩⟩
    · refine ⟨⟨f0, fun _ h => ⟨h, rfl⟩⟩, fun f hf => False.elim (hne ⟨f, hf⟩)⟩
  obtain ⟨m, hm⟩ := zorn_poset le hle_refl hle_trans hle_antisymm hchain
  have hdom_all : ∀ x : D.carrier, m.1.dom x := by
    intro x
    apply Classical.byContradiction
    intro hx
    obtain ⟨g, hmg, hgx⟩ := baer_step hp m.1 x hx
    let gExt : Ext := ⟨g, fun a ha =>
      let ⟨hm1, hm2⟩ := m.2 a ha
      let ⟨hg1, hg2⟩ := hmg a hm1
      ⟨hg1, hg2.trans hm2⟩⟩
    have hgm : gExt = m := hm gExt hmg
    have : g.dom x = m.1.dom x := congrArg (fun e : Ext => e.1.dom x) hgm
    exact hx (this ▸ hgx)
  exact ⟨{ toFun := m.1.toFun, map_add := fun x y => m.1.map_add (hdom_all x) (hdom_all y) },
         fun a ha => (m.2 a ha).2⟩

end BaerCriterion

-- ============================================================================
-- Section 5: Parts 2, 3, 1, and 4
-- ============================================================================

section MainParts

-- Part 2: D[p] finite → HasMuZero p (pontryaginDual p D)
private lemma part2_proof (p : Nat) (hp : IsPrimeNat p) (D : LambdaMod)
    (hfin : IsFiniteType (PTorsion p D.toAbGrp)) :
    HasMuZero p (pontryaginDual p D) := by
  classical
  let E := pruferGrp p
  let Ddual := (pontryaginDual p D).toAbGrp
  -- Restriction map Ddual → (PTorsion p D.toAbGrp → PTorsion p E)
  let resMap : Ddual.carrier → (PTorsion p D.toAbGrp → PTorsion p E) :=
    fun φ x => ⟨φ.toFun x.1, by rw [← ab_hom_nsmul φ p x.1, x.2, ab_hom_zero φ]⟩
  -- Factors through ModPQuot p Ddual!
  have hres_wd : ∀ φ ψ : Ddual.carrier, ModPRel p Ddual φ ψ → resMap φ = resMap ψ := by
    rintro φ ψ ⟨χ, hχ⟩
    funext x
    apply Subtype.ext
    have h1 : E.add (φ.toFun x.1) (E.neg (ψ.toFun x.1)) = nsmul E p (χ.toFun x.1) := by
      have hx := congrArg (fun f : Ddual.carrier => f.toFun x.1) hχ
      -- Need (nsmul Ddual p χ).toFun x.1 = nsmul E p (χ.toFun x.1)
      have hnsmul : ∀ (n : Nat) (η : Ddual.carrier), (nsmul Ddual n η).toFun x.1 = nsmul E n (η.toFun x.1) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro η
          change E.add ((nsmul Ddual n η).toFun x.1) (η.toFun x.1) = E.add (nsmul E n (η.toFun x.1)) (η.toFun x.1)
          rw [ih η]
      rw [hnsmul] at hx
      exact hx
    rw [← ab_hom_nsmul χ p x.1, x.2, ab_hom_zero χ] at h1
    exact ab_eq_of_sub_eq_zero E h1
  let qMap : ModPQuot p Ddual → (PTorsion p D.toAbGrp → PTorsion p E) :=
    Quot.lift resMap hres_wd
  have hqMap_inj : ∀ a b : ModPQuot p Ddual, qMap a = qMap b → a = b := by
    intro a b hab
    induction a using Quot.ind with | _ φ =>
    induction b using Quot.ind with | _ ψ =>
    apply Quot.sound
    -- Show ModPRel p Ddual φ ψ: let η = φ - ψ; η vanishes on D[p], so define χ0 on pD and extend!
    let η : Ddual.carrier := Ddual.add φ (Ddual.neg ψ)
    have hη_tor : ∀ x : D.carrier, nsmul D.toAbGrp p x = D.zero → η.toFun x = E.zero := by
      intro x hx
      have hres := congrFun hab ⟨x, hx⟩
      have hval : φ.toFun x = ψ.toFun x := congrArg Subtype.val hres
      change E.add (φ.toFun x) (E.neg (ψ.toFun x)) = E.zero
      rw [hval, ab_add_right_neg]
    let pD : D.carrier → Prop := fun y => ∃ x : D.carrier, y = nsmul D.toAbGrp p x
    let χ0_fun : D.carrier → E.carrier := fun y =>
      if hy : pD y then η.toFun (Classical.choose hy) else E.zero
    have hχ0_eq : ∀ x : D.carrier, χ0_fun (nsmul D.toAbGrp p x) = η.toFun x := by
      intro x
      have hy : pD (nsmul D.toAbGrp p x) := ⟨x, rfl⟩
      dsimp [χ0_fun]; rw [dif_pos hy]
      have hspec : nsmul D.toAbGrp p x = nsmul D.toAbGrp p (Classical.choose hy) := Classical.choose_spec hy
      have hdiff : nsmul D.toAbGrp p (D.add (Classical.choose hy) (D.neg x)) = D.zero := by
        rw [ab_nsmul_add, ab_nsmul_neg, ← hspec, ab_add_right_neg]
      have h0 := hη_tor _ hdiff
      rw [η.map_add, ab_hom_neg (G := D.toAbGrp) (H := E) η] at h0
      exact ab_eq_of_sub_eq_zero E h0
    let f0 : PartialHom D.toAbGrp E :=
      { dom := pD
        dom_zero := ⟨D.zero, (ab_nsmul_zero D.toAbGrp p).symm⟩
        dom_add := by
          rintro _ _ ⟨x1, rfl⟩ ⟨x2, rfl⟩
          exact ⟨D.add x1 x2, (ab_nsmul_add D.toAbGrp p x1 x2).symm⟩
        dom_neg := by
          rintro _ ⟨x, rfl⟩
          exact ⟨D.neg x, (ab_nsmul_neg D.toAbGrp p x).symm⟩
        toFun := χ0_fun
        map_add := by
          rintro _ _ ⟨x1, rfl⟩ ⟨x2, rfl⟩
          rw [← ab_nsmul_add, hχ0_eq, hχ0_eq, hχ0_eq, η.map_add]
        map_out := fun y hy => by dsimp [χ0_fun]; rw [dif_neg hy] }
    obtain ⟨χ, hχ⟩ := baer_extend hp f0
    refine ⟨χ, ?_⟩
    cases hη_def : Ddual.add φ (Ddual.neg ψ)
    cases hns_def : nsmul Ddual p χ
    congr 1; funext x
    have h1 : (Ddual.add φ (Ddual.neg ψ)).toFun x = η.toFun x := rfl
    have h2 : (nsmul Ddual p χ).toFun x = nsmul E p (χ.toFun x) := by
      have hnsmul : ∀ (n : Nat) (ξ : Ddual.carrier), (nsmul Ddual n ξ).toFun x = nsmul E n (ξ.toFun x) := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro ξ
          change E.add ((nsmul Ddual n ξ).toFun x) (ξ.toFun x) = E.add (nsmul E n (ξ.toFun x)) (ξ.toFun x)
          rw [ih ξ]
      exact hnsmul p χ
    have h3 : nsmul E p (χ.toFun x) = η.toFun x := by
      rw [← ab_hom_nsmul χ p x, hχ (nsmul D.toAbGrp p x) ⟨x, rfl⟩]
      exact hχ0_eq x
    have h4 : (Ddual.add φ (Ddual.neg ψ)).toFun x = (nsmul Ddual p χ).toFun x := by
      rw [h1, h2, h3]
    rw [hη_def, hns_def] at h4
    exact h4
  exact isFinite_inj (isFinite_fun hfin (prufer_ptorsion_finite p hp)) qMap hqMap_inj

-- Part 3: H¹(G, pruferGrp p)[p] is finite
private lemma part3_proof (p : Nat) (hp : IsPrimeNat p) (G : FiniteGrp) (α : GrpAction G (pruferGrp p)) :
    IsFiniteType (PTorsion p (H1 G (pruferGrp p) α)) := by
  classical
  let E := pruferGrp p
  let H := H1 G E α
  -- Every class in H[p] is represented by a 1-cocycle taking values in E[p]!
  have hnsmul_cocycle : ∀ (n : Nat) (c : Cocycle1 G E α),
      nsmul H n (Quot.mk (CoboundaryRel G E α) c) =
      Quot.mk (CoboundaryRel G E α)
        { toFun := fun g => nsmul E n (c.toFun g)
          cocycle := fun g h => by
            rw [c.cocycle g h, ab_nsmul_add, grp_act_nsmul] } := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      dsimp [nsmul]
      rw [ih c]
      rfl
  -- CoboundaryRel is an equivalence relation
  have hcob_eqv : Equivalence (CoboundaryRel G E α) := by
    refine ⟨fun c => ⟨E.zero, fun g => by rw [ab_add_right_neg, grp_act_zero, ab_add_right_neg]⟩, ?_, ?_⟩
    · rintro c1 c2 ⟨a, ha⟩
      refine ⟨E.neg a, fun g => ?_⟩
      have h1 := congrArg E.neg (ha g)
      rw [ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg, E.add_comm, ← grp_act_neg] at h1
      rw [ab_neg_neg]; exact h1
    · rintro c1 c2 c3 ⟨a1, ha1⟩ ⟨a2, ha2⟩
      refine ⟨E.add a1 a2, fun g => ?_⟩
      have hsum : E.add (E.add (c1.toFun g) (E.neg (c2.toFun g))) (E.add (c2.toFun g) (E.neg (c3.toFun g))) =
          E.add (c1.toFun g) (E.neg (c3.toFun g)) := by
        rw [E.add_assoc, ← E.add_assoc (E.neg (c2.toFun g)), E.add_left_neg, E.zero_add]
      rw [← hsum, ha1 g, ha2 g, α.act_add, ab_neg_add, E.add_assoc, E.add_assoc]
      apply congrArg (E.add (α.act g a1))
      rw [← E.add_assoc, E.add_comm (E.neg a1) (α.act g a2), E.add_assoc]
  -- Surject from { f : G.carrier → PTorsion p E // ... } or just use isFinite_surj from (G.carrier → PTorsion p E)
  -- via a default element!
  let zeroH : PTorsion p H := ⟨H.zero, ab_nsmul_zero H p⟩
  let toH : (G.carrier → PTorsion p E) → PTorsion p H := fun f =>
    if h : ∀ g1 g2, (f (G.mul g1 g2)).1 = E.add (f g1).1 (α.act g1 (f g2).1) then
      ⟨Quot.mk (CoboundaryRel G E α) ⟨fun g => (f g).1, h⟩, by
        rw [hnsmul_cocycle]
        apply congrArg (Quot.mk (CoboundaryRel G E α))
        have hfun : (fun g => nsmul E p (f g).1) = (cocycle1Zero G E α).toFun :=
          funext fun g => (f g).2
        unfold cocycle1Zero
        congr 1⟩
    else zeroH
  refine isFinite_surj (isFinite_fun G.finite (prufer_ptorsion_finite p hp)) toH ?_
  rintro ⟨x, hx⟩
  induction x using Quot.ind with | _ c =>
  rw [hnsmul_cocycle] at hx
  have hcob : CoboundaryRel G E α
      { toFun := fun g => nsmul E p (c.toFun g)
        cocycle := fun g h => by rw [c.cocycle g h, ab_nsmul_add, grp_act_nsmul] }
      (cocycle1Zero G E α) :=
    quot_exact hcob_eqv hx
  rcases hcob with ⟨a, ha⟩
  obtain ⟨b, hb⟩ := prufer_div_p p a
  -- c'(g) = c(g) - (α.act g b - b)
  let c'fun : G.carrier → E.carrier := fun g => E.add (c.toFun g) (E.neg (E.add (α.act g b) (E.neg b)))
  have hc'_tor : ∀ g, nsmul E p (c'fun g) = E.zero := by
    intro g
    dsimp [c'fun]
    rw [ab_nsmul_add, ab_nsmul_neg, ab_nsmul_add, ab_nsmul_neg, ← grp_act_nsmul, hb]
    have hg := ha g
    dsimp [cocycle1Zero] at hg
    rw [ab_neg_zero, ab_add_zero] at hg
    rw [hg, ab_add_right_neg]
  have hc'_coc : ∀ g1 g2, c'fun (G.mul g1 g2) = E.add (c'fun g1) (α.act g1 (c'fun g2)) := by
    intro g1 g2
    dsimp [c'fun]
    rw [c.cocycle g1 g2, α.act_add, grp_act_neg, α.act_add, grp_act_neg, α.act_mul]
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg]
    -- (c g1 + g1•c g2) + (-(g1•(g2•b)) + b) = (c g1 + (-(g1•b) + b)) + (g1•c g2 + (-(g1•(g2•b)) + g1•b))
    rw [E.add_assoc, E.add_assoc]
    apply congrArg (E.add (c.toFun g1))
    rw [E.add_comm (E.add (E.neg (α.act g1 b)) b), E.add_assoc (α.act g1 (c.toFun g2))]
    apply congrArg (E.add (α.act g1 (c.toFun g2)))
    rw [E.add_assoc, ← E.add_assoc (α.act g1 b), ab_add_right_neg, E.zero_add]
  refine ⟨fun g => ⟨c'fun g, hc'_tor g⟩, ?_⟩
  apply Subtype.ext
  have htoH : (toH (fun g => ⟨c'fun g, hc'_tor g⟩)).1 = Quot.mk (CoboundaryRel G E α) ⟨c'fun, hc'_coc⟩ := by
    dsimp [toH]
    exact congrArg Subtype.val (dif_pos hc'_coc)
  rw [htoH]
  apply Quot.sound
  refine ⟨E.neg b, fun g => ?_⟩
  dsimp [c'fun]
  rw [E.add_assoc, E.add_comm (E.neg (E.add (α.act g b) (E.neg b))), ← E.add_assoc,
      ab_add_right_neg, E.zero_add, ab_neg_add, ab_neg_neg, grp_act_neg, E.add_comm]

-- Part 1: Greenberg-Vatsal implication
private lemma part1_proof (p : Nat) (hp : IsPrimeNat p) (S : GreenbergVatsalSetup p)
    (hmu : HasMuZero p S.X_F) :
    HasMuZero p (pontryaginDual p S.selmerQ) := by
  classical
  -- By Part 2, it suffices to show S.selmerQ[p] is finite!
  apply part2_proof p hp S.selmerQ
  -- Step 1: (X_F)^[p] is finite (factors through ModPQuot p X_F → E[p])
  let E := pruferGrp p
  let XFdual := (pontryaginDual p S.X_F).toAbGrp
  have hXFdual_tor_fin : IsFiniteType (PTorsion p XFdual) := by
    let toMap : PTorsion p XFdual → (ModPQuot p S.X_F.toAbGrp → PTorsion p E) :=
      fun ⟨φ, hφ⟩ =>
        Quot.lift
          (fun x => ⟨φ.toFun x, by
            have hnsmul : ∀ (n : Nat) (ξ : XFdual.carrier), (nsmul XFdual n ξ).toFun x = nsmul E n (ξ.toFun x) := by
              intro n; induction n with
              | zero => intro _; rfl
              | succ n ih =>
                intro ξ
                change E.add ((nsmul XFdual n ξ).toFun x) (ξ.toFun x) = E.add (nsmul E n (ξ.toFun x)) (ξ.toFun x)
                rw [ih ξ]
            have h1 := congrArg (fun f : XFdual.carrier => f.toFun x) hφ
            rw [hnsmul] at h1; exact h1⟩)
          (fun x y ⟨z, hz⟩ => by
            apply Subtype.ext
            have h1 := congrArg φ.toFun hz
            rw [φ.map_add, ab_hom_neg (G := S.X_F.toAbGrp) (H := E) φ,
                ab_hom_nsmul (G := S.X_F.toAbGrp) (H := E) φ] at h1
            have hnsmul : ∀ (n : Nat) (ξ : XFdual.carrier), (nsmul XFdual n ξ).toFun z = nsmul E n (ξ.toFun z) := by
              intro n; induction n with
              | zero => intro _; rfl
              | succ n ih =>
                intro ξ
                change E.add ((nsmul XFdual n ξ).toFun z) (ξ.toFun z) = E.add (nsmul E n (ξ.toFun z)) (ξ.toFun z)
                rw [ih ξ]
            have h2 := congrArg (fun f : XFdual.carrier => f.toFun z) hφ
            rw [hnsmul] at h2
            rw [h2] at h1
            exact ab_eq_of_sub_eq_zero E h1)
    refine isFinite_inj (isFinite_fun hmu (prufer_ptorsion_finite p hp)) toMap ?_
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ heq
    have hfun : φ.toFun = ψ.toFun := funext fun x =>
      congrArg Subtype.val (congrFun heq (Quot.mk (ModPRel p S.X_F.toAbGrp) x))
    have hφψ : φ = ψ := by
      cases φ; cases ψ; dsimp only at hfun; subst hfun; rfl
    exact Subtype.ext hφψ
  -- Step 2: S.selmerF[p] is finite (via exact sequence 0 → unitPart → selmerF → XFdual)
  have hselmerF_tor_fin : IsFiniteType (PTorsion p S.selmerF) := by
    let kC : PTorsion p S.selmerF → PTorsion p XFdual :=
      fun ⟨y, hy⟩ => ⟨S.kummerClass.toFun y, by rw [← ab_hom_nsmul, hy, ab_hom_zero]⟩
    let fiberRep : PTorsion p XFdual → PTorsion p S.selmerF := fun z =>
      if h : ∃ y : PTorsion p S.selmerF, kC y = z then Classical.choose h
      else ⟨S.selmerF.zero, ab_nsmul_zero S.selmerF p⟩
    let surjMap : PTorsion p XFdual × PTorsion p S.unitPart → PTorsion p S.selmerF :=
      fun ⟨z, u⟩ =>
        ⟨S.selmerF.add (fiberRep z).1 (S.kummerUnit.toFun u.1), by
          rw [ab_nsmul_add, (fiberRep z).2, ← ab_hom_nsmul, u.2, ab_hom_zero, S.selmerF.zero_add]⟩
    refine isFinite_surj (isFinite_prod hXFdual_tor_fin S.unitPart_ptorsion_finite) surjMap ?_
    intro y
    have hex : ∃ y' : PTorsion p S.selmerF, kC y' = kC y := ⟨y, rfl⟩
    let y0 := fiberRep (kC y)
    have hy0_eq : kC y0 = kC y := by
      have h1 : y0 = Classical.choose hex := dif_pos hex
      rw [h1]
      exact Classical.choose_spec hex
    have hdiff_ker : S.kummerClass.toFun (S.selmerF.add y.1 (S.selmerF.neg y0.1)) = XFdual.zero := by
      have hval : S.kummerClass.toFun y0.1 = S.kummerClass.toFun y.1 := congrArg Subtype.val hy0_eq
      rw [S.kummerClass.map_add, ab_hom_neg, hval, ab_add_right_neg]
    obtain ⟨u, hu⟩ := S.kummer_exact _ hdiff_ker
    have hu_tor : nsmul S.unitPart p u = S.unitPart.zero := by
      apply S.kummerUnit_inj
      rw [ab_hom_nsmul, hu, ab_nsmul_add, ab_nsmul_neg, y.2, y0.2, ab_neg_zero, S.selmerF.zero_add]
    refine ⟨(kC y, ⟨u, hu_tor⟩), Subtype.ext ?_⟩
    change S.selmerF.add y0.1 (S.kummerUnit.toFun u) = y.1
    rw [hu, S.selmerF.add_comm y0.1, S.selmerF.add_assoc, S.selmerF.add_left_neg, ab_add_zero]
  -- Step 3: S.selmerQ[p] injects into S.selmerF[p] × H¹(Delta, E)[p]
  let H := H1 S.Delta E S.C_act
  let injMap : PTorsion p S.selmerQ.toAbGrp → PTorsion p S.selmerF × PTorsion p H :=
    fun ⟨x, hx⟩ =>
      (⟨S.res.toFun x, by rw [← ab_hom_nsmul, hx, ab_hom_zero]⟩,
       ⟨S.infMap.toFun x, by rw [← ab_hom_nsmul, hx, ab_hom_zero]⟩)
  refine isFinite_inj (isFinite_prod hselmerF_tor_fin (part3_proof p hp S.Delta S.C_act)) injMap ?_
  rintro ⟨x1, hx1⟩ ⟨x2, hx2⟩ heq
  apply Subtype.ext
  have hres : S.res.toFun (S.selmerQ.add x1 (S.selmerQ.neg x2)) = S.selmerF.zero := by
    have h1 : S.res.toFun x1 = S.res.toFun x2 := congrArg (fun q => q.1.1) heq
    rw [S.res.map_add, ab_hom_neg, h1, ab_add_right_neg]
  have hinf : S.infMap.toFun (S.selmerQ.add x1 (S.selmerQ.neg x2)) = H.zero := by
    have h2 : S.infMap.toFun x1 = S.infMap.toFun x2 := congrArg (fun q => q.2.1) heq
    rw [S.infMap.map_add, ab_hom_neg, h2, ab_add_right_neg]
  exact ab_eq_of_sub_eq_zero S.selmerQ.toAbGrp (S.ker_res_inj _ hres hinf)

-- Part 4: ¬ HasMuZero p (lambdaModP p hp.1)
private lemma part4_proof (p : Nat) (hp : IsPrimeNat p) :
    ¬ HasMuZero p (lambdaModP p hp.1) := by
  let L := lambdaModP p hp.1
  have hp2 : p ≥ 2 := hp.1
  -- nsmul L k f n = (k * (f n).val) % p
  have hnsmul_val : ∀ (k : Nat) (f : L.carrier) (m : Nat),
      (nsmul L.toAbGrp k f m).val = (k * (f m).val) % p := by
    intro k
    induction k with
    | zero => intro f m; dsimp [nsmul, L, lambdaModP]; rw [Nat.zero_mul, Nat.zero_mod]
    | succ k ih =>
      intro f m
      change ((nsmul L.toAbGrp k f m).val + (f m).val) % p = ((k + 1) * (f m).val) % p
      rw [ih f m, Nat.mod_add_mod, Nat.succ_mul]
  have hp_zero : ∀ f : L.carrier, nsmul L.toAbGrp p f = L.zero := by
    intro f; funext m; apply Fin.ext
    rw [hnsmul_val p f m, Nat.mul_mod_right]; rfl
  -- Therefore ModPRel p L.toAbGrp f g → f = g
  have hrel_eq : ∀ f g : L.carrier, ModPRel p L.toAbGrp f g → f = g := by
    rintro f g ⟨z, hz⟩
    rw [hp_zero z] at hz
    exact ab_eq_of_sub_eq_zero L.toAbGrp hz
  -- Suppose HasMuZero p L: ∃ n, surjection F : Fin n → ModPQuot p L.toAbGrp
  rintro ⟨n, F, hF⟩
  -- For each i : Fin n, pick a representative rep i : Nat → Fin p of F i
  have hrep : ∀ i : Fin n, ∃ g : L.carrier, Quot.mk (ModPRel p L.toAbGrp) g = F i := by
    intro i
    generalize F i = q
    induction q using Quot.ind with | _ g => exact ⟨g, rfl⟩
  let rep : Fin n → Nat → Fin p := fun i => Classical.choose (hrep i)
  -- Diagonalize: diag m = (rep m m + 1) % p for m < n, else 0
  let diag : L.carrier := fun m =>
    if hm : m < n then ⟨((rep ⟨m, hm⟩ m).val + 1) % p, Nat.mod_lt _ (by omega)⟩
    else ⟨0, by omega⟩
  obtain ⟨i, hi⟩ := hF (Quot.mk (ModPRel p L.toAbGrp) diag)
  have hmk : Quot.mk (ModPRel p L.toAbGrp) (rep i) = Quot.mk (ModPRel p L.toAbGrp) diag :=
    (Classical.choose_spec (hrep i)).trans hi
  have heqv : Equivalence (ModPRel p L.toAbGrp) := by
    refine ⟨fun x => ⟨L.zero, by rw [ab_add_right_neg, ab_nsmul_zero]⟩,
            fun h => by rw [hrel_eq _ _ h]; exact ⟨L.zero, by rw [ab_add_right_neg, ab_nsmul_zero]⟩,
            fun h1 h2 => by rw [hrel_eq _ _ h1, hrel_eq _ _ h2]; exact ⟨L.zero, by rw [ab_add_right_neg, ab_nsmul_zero]⟩⟩
  have heq : rep i = diag := hrel_eq _ _ (quot_exact heqv hmk)
  have hval := congrArg Fin.val (congrFun heq i.val)
  dsimp [diag] at hval
  rw [dif_pos i.isLt] at hval
  dsimp only at hval
  have hlt : (rep i i.val).val < p := (rep i i.val).isLt
  by_cases hlast : (rep i i.val).val + 1 = p
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

end MainParts

end OMA.S_mo_421634

theorem OMA.solution : type_of% @OMA.S_mo_421634.main := by
  intro p hp
  exact ⟨OMA.S_mo_421634.part1_proof p hp,
         OMA.S_mo_421634.part2_proof p hp,
         OMA.S_mo_421634.part3_proof p hp,
         OMA.S_mo_421634.part4_proof p hp⟩

