import OMAStatements.S_mo_491404

open OMA.S_mo_491404

namespace Mo491404Proof

/-! ## Section 1: Polynomial Identities (Parts 1, 2, 3) -/

private theorem part1 (lam : Partition3) (t x0 x1 x2 : Int) :
    let (a, b, c) := part3Tuple lam
    hlAlternant a b c t x0 x1 x2 = vLam3 lam t * vdm3 x0 x1 x2 * hlP3 lam t x0 x1 x2 ∧
    hlP3 lam 0 x0 x1 x2 = schur3 lam x0 x1 x2 ∧
    hlP3 lam 1 x0 x1 x2 = monSym3 lam x0 x1 x2 ∧
    schur3 lam x0 x1 x2 =
      kfHomog lam .p3 1 t * hlP3 .p3 t x0 x1 x2 +
      kfHomog lam .p21 1 t * hlP3 .p21 t x0 x1 x2 +
      kfHomog lam .p111 1 t * hlP3 .p111 t x0 x1 x2 := by
  cases lam <;>
  · dsimp only [part3Tuple, hlAlternant, hlTerm, vLam3, vdm3, hlP3, schur3, monSym3, kfHomog]
    refine ⟨by grind, by grind, by grind, by grind⟩

private theorem part2 (lam μ : Partition3) (q : Nat) :
    kfHomog lam μ (q : Int) 1 = (kfTilde lam μ q : Int) ∧
    ∀ (s : Int), kfHomog lam μ (s * (q : Int)) s = s ^ nPart3 μ * (kfTilde lam μ q : Int) := by
  cases lam <;> cases μ <;>
  · dsimp only [kfHomog, kfTilde, nPart3]
    refine ⟨by grind, fun s => by grind⟩

private theorem part3 (t x0 x1 x2 : Int) :
    hlAlternant 2 0 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP2 t x0 x1 x2 ∧
    hlAlternant 1 1 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP11 x0 x1 x2 ∧
    hlAlternant 1 0 0 t x0 x1 x2 = (1 + t) * vdm3 x0 x1 x2 * hlP1 x0 x1 x2 ∧
    hlP2 t x0 x1 x2 * hlP1 x0 x1 x2 =
      hlP3 .p3 t x0 x1 x2 + hlP3 .p21 t x0 x1 x2 ∧
    hlP11 x0 x1 x2 * hlP1 x0 x1 x2 =
      hlP3 .p21 t x0 x1 x2 + (1 + t + t ^ 2) * hlP3 .p111 t x0 x1 x2 := by
  dsimp only [hlAlternant, hlTerm, vdm3, hlP2, hlP11, hlP1, hlP3, monSym3]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-! ## Section 2: FinField Algebra Helpers -/

private theorem add_zero (K : FinField) (a : Fin K.q) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : FinField) (a : Fin K.q) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem neg_zero (K : FinField) : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero; rw [K.zero_add] at h; exact h

private theorem neg_neg (K : FinField) (a : Fin K.q) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg (K.neg a)) (K.add (K.neg a) a) = K.neg (K.neg a) := by
    rw [neg_add, add_zero]
  rw [← K.add_assoc, neg_add, K.zero_add] at h; exact h.symm

private theorem add_eq_zero_iff (K : FinField) (a b : Fin K.q) :
    K.add a b = K.zero ↔ a = K.neg b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => K.add t (K.neg b)) h
    rw [K.add_assoc, K.add_neg, add_zero, K.zero_add] at h1; exact h1
  · intro h; rw [h, neg_add]

private theorem mul_zero (K : FinField) (a : Fin K.q) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul a K.zero))) h1
  rw [K.add_assoc, K.add_neg, add_zero] at h2; exact h2

private theorem zero_mul (K : FinField) (a : Fin K.q) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_one (K : FinField) (a : Fin K.q) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem inv_mul (K : FinField) (a : Fin K.q) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

private theorem mul_eq_zero_iff (K : FinField) (a b : Fin K.q) :
    K.mul a b = K.zero ↔ a = K.zero ∨ b = K.zero := by
  constructor
  · intro h
    by_cases ha : a = K.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (K.mul (K.inv a)) h
      rw [← K.mul_assoc, inv_mul K a ha, K.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul K b
    · exact mul_zero K a

private theorem neg_mul (K : FinField) (a b : Fin K.q) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h : K.add (K.mul (K.neg a) b) (K.mul a b) = K.zero := by
    rw [K.mul_comm (K.neg a), K.mul_comm a, ← K.left_distrib, neg_add, mul_zero]
  exact (add_eq_zero_iff K _ _).mp h

private theorem mul_neg (K : FinField) (a b : Fin K.q) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, neg_mul, K.mul_comm]

/-! ## Section 3: EquivFin Combinators -/

private theorem equivFin_congr {α : Type} {M N : Nat} (h : EquivFin α M) (heq : M = N) :
    EquivFin α N := heq ▸ h

private theorem equivFin_prod {α β : Type} {M N : Nat} (h1 : EquivFin α M) (h2 : EquivFin β N) :
    EquivFin (α × β) (M * N) := by
  rcases h1 with ⟨f1, g1, hfg1, hgf1⟩
  rcases h2 with ⟨f2, g2, hfg2, hgf2⟩
  by_cases hN : N = 0
  · subst hN
    refine ⟨fun p => Fin.elim0 (f2 p.2), fun i => Fin.elim0 (by rw [Nat.mul_zero] at i; exact i), ?_, ?_⟩
    · intro p; exact Fin.elim0 (f2 p.2)
    · intro i; exact Fin.elim0 (by rw [Nat.mul_zero] at i; exact i)
  · have hNpos : 0 < N := by omega
    refine ⟨fun p => ⟨(f1 p.1).1 * N + (f2 p.2).1, by
        have h1lt := (f1 p.1).2; have h2lt := (f2 p.2).2
        have : (f1 p.1).1 * N + N ≤ M * N := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N h1lt
        omega⟩,
      fun i => (g1 ⟨i.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ i.2)⟩,
                g2 ⟨i.1 % N, Nat.mod_lt i.1 hNpos⟩), ?_, ?_⟩
    · intro ⟨a, b⟩
      have hdiv : ((f1 a).1 * N + (f2 b).1) / N = (f1 a).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt (f2 b).2, Nat.add_zero]
      have hmod : ((f1 a).1 * N + (f2 b).1) % N = (f2 b).1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f2 b).2]
      apply Prod.ext
      · calc g1 ⟨((f1 a).1 * N + (f2 b).1) / N, _⟩ = g1 (f1 a) := by congr 1; exact Fin.ext hdiv
          _ = a := hfg1 a
      · calc g2 ⟨((f1 a).1 * N + (f2 b).1) % N, _⟩ = g2 (f2 b) := by congr 1; exact Fin.ext hmod
          _ = b := hfg2 b
    · intro i
      apply Fin.ext
      dsimp only
      rw [hgf1, hgf2]
      exact (Nat.mul_comm N (i.1 / N)).symm ▸ Nat.div_add_mod i.1 N

/-! ## Section 4: Springer Fibers, Spaltenstein Varieties & Hall Submodules (Parts 4 & 5) -/

/-- Canonical projective normalization of a nonzero vector in `K^3`. -/
private def normVec3 (K : FinField) (v : Vec3 K) : Vec3 K :=
  if v.1 ≠ K.zero then smul3 K (K.inv v.1) v
  else if v.2.1 ≠ K.zero then smul3 K (K.inv v.2.1) v
  else smul3 K (K.inv v.2.2) v

private theorem normVec3_isNorm (K : FinField) (v : Vec3 K)
    (hne : v.1 ≠ K.zero ∨ v.2.1 ≠ K.zero ∨ v.2.2 ≠ K.zero) :
    IsNormVec3 K (normVec3 K v) := by
  unfold normVec3 IsNormVec3
  by_cases h1 : v.1 ≠ K.zero
  · rw [if_pos h1]; left; exact inv_mul K v.1 h1
  · rw [if_neg h1]
    have h1' : v.1 = K.zero := Classical.byContradiction h1
    by_cases h2 : v.2.1 ≠ K.zero
    · rw [if_pos h2]; right; left
      exact ⟨by dsimp [smul3]; rw [h1', mul_zero], inv_mul K v.2.1 h2⟩
    · rw [if_neg h2]; right; right
      have h2' : v.2.1 = K.zero := Classical.byContradiction h2
      have h3 : v.2.2 ≠ K.zero := by
        rcases hne with ha | hb | hc
        · exact absurd h1' ha
        · exact absurd h2' hb
        · exact hc
      exact ⟨by dsimp [smul3]; rw [h1', mul_zero],
             by dsimp [smul3]; rw [h2', mul_zero],
             inv_mul K v.2.2 h3⟩

private theorem normVec3_dot_zero (K : FinField) (w v : Vec3 K) (h : dot3 K w v = K.zero) :
    dot3 K (normVec3 K w) v = K.zero := by
  have hsmul : ∀ c, dot3 K (smul3 K c w) v = K.mul c (dot3 K w v) := fun c => by
    dsimp only [dot3, smul3]
    rw [K.left_distrib, K.left_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc]
  unfold normVec3
  split
  · rw [hsmul, h, mul_zero]
  · split
    · rw [hsmul, h, mul_zero]
    · rw [hsmul, h, mul_zero]

private theorem equivFin_line3 (K : FinField) : EquivFin (Line3 K) (K.q * K.q + K.q + 1) := by
  let toF : Line3 K → Fin (K.q * K.q + K.q + 1) := fun ⟨v, hv⟩ =>
    if v.1 = K.one then
      ⟨v.2.1.1 * K.q + v.2.2.1, by
        have h1 := v.2.1.2; have h2 := v.2.2.2
        have : v.2.1.1 * K.q + K.q ≤ K.q * K.q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K.q h1
        omega⟩
    else if v.2.1 = K.one then
      ⟨K.q * K.q + v.2.2.1, by have h2 := v.2.2.2; omega⟩
    else
      ⟨K.q * K.q + K.q, by omega⟩
  let ofF : Fin (K.q * K.q + K.q + 1) → Line3 K := fun i =>
    if h1 : i.1 < K.q * K.q then
      ⟨(K.one, ⟨i.1 / K.q, Nat.div_lt_of_lt_mul h1⟩,
        ⟨i.1 % K.q, Nat.mod_lt i.1 (by have := K.hq; omega)⟩), Or.inl rfl⟩
    else if h2 : i.1 < K.q * K.q + K.q then
      ⟨(K.zero, K.one, ⟨i.1 - K.q * K.q, by omega⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    else
      ⟨(K.zero, K.zero, K.one), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  refine ⟨toF, ofF, ?_, ?_⟩
  · rintro ⟨⟨v1, v2, v3⟩, hv⟩
    apply Subtype.ext
    dsimp only [toF, ofF]
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1
      have hlt : v2.1 * K.q + v3.1 < K.q * K.q := by
        have : v2.1 * K.q + K.q ≤ K.q * K.q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K.q v2.2
        omega
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.mul_add_div (by have := K.hq; omega), Nat.div_eq_of_lt v3.2, Nat.add_zero]
      · apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v3.2]
    · dsimp only at hv1 hv2; subst hv1; subst hv2
      have h01 : K.zero ≠ K.one := K.one_ne_zero.symm
      have h1 : ¬ (K.q * K.q + v3.1 < K.q * K.q) := by omega
      have h2 : K.q * K.q + v3.1 < K.q * K.q + K.q := by have := v3.2; omega
      simp only [h01, ↓reduceIte, h1, h2, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      apply Fin.ext; dsimp only; omega
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      have h01 : K.zero ≠ K.one := K.one_ne_zero.symm
      have h1 : ¬ (K.q * K.q + K.q < K.q * K.q) := by omega
      have h2 : ¬ (K.q * K.q + K.q < K.q * K.q + K.q) := by omega
      simp only [h01, ↓reduceIte, h1, h2, ↓reduceDIte]
      rfl
  · intro i
    by_cases h1 : i.1 < K.q * K.q
    · simp [ofF, toF, h1]
      apply Fin.ext; dsimp only
      exact (Nat.mul_comm K.q (i.1 / K.q)).symm ▸ Nat.div_add_mod i.1 K.q
    · by_cases h2 : i.1 < K.q * K.q + K.q
      · simp [ofF, toF, h1, h2, K.one_ne_zero.symm]
        apply Fin.ext; dsimp only; omega
      · simp [ofF, toF, h1, h2, K.one_ne_zero.symm]
        apply Fin.ext; dsimp only; have := i.2; omega

private theorem lineInv_p3_iff (K : FinField) (l : Line3 K) :
    LineInv K .p3 l.1 ↔ l.1 = (K.one, K.zero, K.zero) := by
  constructor
  · rintro ⟨c, hc⟩
    have h3 : K.zero = K.mul c l.1.2.2 := congrArg (fun p : Vec3 K => p.2.2) hc
    have h2 : l.1.2.2 = K.mul c l.1.2.1 := congrArg (fun p : Vec3 K => p.2.1) hc
    have h1 : l.1.2.1 = K.mul c l.1.1 := congrArg Prod.fst hc
    have hc0 : c = K.zero := Classical.byContradiction fun hne => by
      have hv3 : l.1.2.2 = K.zero := by
        rcases (mul_eq_zero_iff K c l.1.2.2).mp h3.symm with h | h
        · exact absurd h hne
        · exact h
      have hv2 : l.1.2.1 = K.zero := by
        rw [hv3] at h2
        rcases (mul_eq_zero_iff K c l.1.2.1).mp h2.symm with h | h
        · exact absurd h hne
        · exact h
      have hv1 : l.1.1 = K.zero := by
        rw [hv2] at h1
        rcases (mul_eq_zero_iff K c l.1.1).mp h1.symm with h | h
        · exact absurd h hne
        · exact h
      rcases l.2 with ha | ⟨_, hb⟩ | ⟨_, _, hc'⟩
      · exact K.one_ne_zero (ha.symm.trans hv1)
      · exact K.one_ne_zero (hb.symm.trans hv2)
      · exact K.one_ne_zero (hc'.symm.trans hv3)
    subst hc0
    rw [zero_mul] at h1 h2
    rcases l.2 with ha | ⟨_, hb⟩ | ⟨_, _, hc'⟩
    · exact Prod.ext ha (Prod.ext h1 h2)
    · exact absurd (hb.symm.trans h1) K.one_ne_zero
    · exact absurd (hc'.symm.trans h2) K.one_ne_zero
  · intro h; refine ⟨K.zero, ?_⟩
    rw [h]; dsimp only [nilpOp, smul3]; rw [zero_mul, zero_mul]

private theorem planeInv_p3_iff (K : FinField) (w : Plane3 K) :
    PlaneInv K .p3 w.1 ↔ w.1 = (K.zero, K.zero, K.one) := by
  constructor
  · intro hinv
    have h1 : w.1.1 = K.zero := Classical.byContradiction fun hw1 => by
      -- Pick x = (-w2, w1, 0): dot3 w x = 0, but dot3 w (u x) = dot3 w (w1, 0, 0) = w1^2 ≠ 0!
      have hdot : dot3 K w.1 (K.neg w.1.2.1, w.1.1, K.zero) = K.zero := by
        dsimp only [dot3]
        rw [mul_neg, K.mul_comm w.1.1 w.1.2.1, neg_add, mul_zero, add_zero]
      have hu := hinv _ hdot
      dsimp only [dot3, nilpOp] at hu
      rw [mul_zero, mul_zero, add_zero, add_zero] at hu
      rcases (mul_eq_zero_iff K w.1.1 w.1.1).mp hu with h | h <;> exact hw1 h
    have h2 : w.1.2.1 = K.zero := Classical.byContradiction fun hw2 => by
      -- Pick x = (0, -w3, w2): dot3 w x = 0, but dot3 w (u x) = dot3 w (-w3, w2, 0) = w2^2 ≠ 0!
      have hdot : dot3 K w.1 (K.zero, K.neg w.1.2.2, w.1.2.1) = K.zero := by
        dsimp only [dot3]
        rw [mul_zero, K.zero_add, mul_neg, K.mul_comm w.1.2.1 w.1.2.2, neg_add]
      have hu := hinv _ hdot
      dsimp only [dot3, nilpOp] at hu
      rw [h1, zero_mul, K.zero_add, mul_zero, add_zero] at hu
      rcases (mul_eq_zero_iff K w.1.2.1 w.1.2.1).mp hu with h | h <;> exact hw2 h
    rcases w.2 with ha | ⟨_, hb⟩ | ⟨_, _, hc⟩
    · exact absurd (ha.symm.trans h1) K.one_ne_zero
    · exact absurd (hb.symm.trans h2) K.one_ne_zero
    · exact Prod.ext h1 (Prod.ext h2 hc)
  · intro h x _
    rw [h]; dsimp only [dot3, nilpOp]
    rw [zero_mul, zero_mul, mul_zero, K.zero_add, K.zero_add]

private theorem lineInv_p21_iff (K : FinField) (l : Line3 K) :
    LineInv K .p21 l.1 ↔ l.1.2.1 = K.zero := by
  constructor
  · rintro ⟨c, hc⟩
    have h3 : K.zero = K.mul c l.1.2.2 := congrArg (fun p : Vec3 K => p.2.2) hc
    have h2 : K.zero = K.mul c l.1.2.1 := congrArg (fun p : Vec3 K => p.2.1) hc
    have h1 : l.1.2.1 = K.mul c l.1.1 := congrArg Prod.fst hc
    by_cases hc0 : c = K.zero
    · subst hc0; rw [zero_mul] at h1; exact h1
    · rcases (mul_eq_zero_iff K c l.1.2.1).mp h2.symm with h | h
      · exact absurd h hc0
      · exact h
  · intro h; refine ⟨K.zero, ?_⟩
    dsimp only [nilpOp, smul3]; rw [h, zero_mul, zero_mul, zero_mul]

private theorem planeInv_p21_iff (K : FinField) (w : Plane3 K) :
    PlaneInv K .p21 w.1 ↔ w.1.1 = K.zero := by
  constructor
  · intro hinv
    exact Classical.byContradiction fun hw1 => by
      have hdot : dot3 K w.1 (K.neg w.1.2.1, w.1.1, K.zero) = K.zero := by
        dsimp only [dot3]
        rw [mul_neg, K.mul_comm w.1.1 w.1.2.1, neg_add, mul_zero, add_zero]
      have hu := hinv _ hdot
      dsimp only [dot3, nilpOp] at hu
      rw [mul_zero, mul_zero, add_zero, add_zero] at hu
      rcases (mul_eq_zero_iff K w.1.1 w.1.1).mp hu with h | h <;> exact hw1 h
  · intro h x _
    dsimp only [dot3, nilpOp]
    rw [h, zero_mul, mul_zero, mul_zero, K.zero_add, K.zero_add]

private theorem quotZero_p21_iff (K : FinField) (l : Line3 K) :
    QuotZero K .p21 l.1 ↔ l.1 = (K.one, K.zero, K.zero) := by
  constructor
  · intro hq
    rcases hq (K.zero, K.one, K.zero) with ⟨c, hc⟩
    have h1 : K.one = K.mul c l.1.1 := congrArg Prod.fst hc
    have h2 : K.zero = K.mul c l.1.2.1 := congrArg (fun p : Vec3 K => p.2.1) hc
    have h3 : K.zero = K.mul c l.1.2.2 := congrArg (fun p : Vec3 K => p.2.2) hc
    have hc0 : c ≠ K.zero := fun h => by subst h; rw [zero_mul] at h1; exact K.one_ne_zero h1
    have hv2 : l.1.2.1 = K.zero := by
      rcases (mul_eq_zero_iff K c l.1.2.1).mp h2.symm with h | h
      · exact absurd h hc0
      · exact h
    have hv3 : l.1.2.2 = K.zero := by
      rcases (mul_eq_zero_iff K c l.1.2.2).mp h3.symm with h | h
      · exact absurd h hc0
      · exact h
    rcases l.2 with ha | ⟨_, hb⟩ | ⟨_, _, hc'⟩
    · exact Prod.ext ha (Prod.ext hv2 hv3)
    · exact absurd (hb.symm.trans hv2) K.one_ne_zero
    · exact absurd (hc'.symm.trans hv3) K.one_ne_zero
  · intro h x
    refine ⟨x.2.1, ?_⟩
    rw [h]; dsimp only [nilpOp, smul3]; rw [mul_one, mul_zero]

private theorem equivFin_invLine_p3 (K : FinField) : EquivFin (InvLine3 K .p3) 1 := by
  let pt : InvLine3 K .p3 := ⟨⟨(K.one, K.zero, K.zero), Or.inl rfl⟩,
    (lineInv_p3_iff K ⟨(K.one, K.zero, K.zero), Or.inl rfl⟩).mpr rfl⟩
  refine ⟨fun _ => ⟨0, by decide⟩, fun _ => pt, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    apply Subtype.ext; apply Subtype.ext
    exact ((lineInv_p3_iff K l).mp hl).symm
  · intro i; apply Fin.ext; have := i.2; omega

private theorem equivFin_invLine_p21 (K : FinField) : EquivFin (InvLine3 K .p21) (K.q + 1) := by
  let toF : InvLine3 K .p21 → Fin (K.q + 1) := fun ⟨⟨v, _⟩, _⟩ =>
    if v.1 = K.one then ⟨v.2.2.1, by have := v.2.2.2; omega⟩ else ⟨K.q, by omega⟩
  let ofF : Fin (K.q + 1) → InvLine3 K .p21 := fun i =>
    if h : i.1 < K.q then
      ⟨⟨(K.one, K.zero, ⟨i.1, h⟩), Or.inl rfl⟩, (lineInv_p21_iff K _).mpr rfl⟩
    else
      ⟨⟨(K.zero, K.zero, K.one), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, (lineInv_p21_iff K _).mpr rfl⟩
  refine ⟨toF, ofF, ?_, ?_⟩
  · rintro ⟨⟨⟨v1, v2, v3⟩, hv⟩, hinv⟩
    have hv2 : v2 = K.zero := (lineInv_p21_iff K ⟨(v1, v2, v3), hv⟩).mp hinv
    apply Subtype.ext; apply Subtype.ext
    dsimp only [toF, ofF]
    rcases hv with hv1 | ⟨_, h10⟩ | ⟨hv1, _, hv3⟩
    · dsimp only at hv1; subst hv1; subst hv2
      simp [v3.2]; rfl
    · exact absurd (h10.symm.trans hv2) K.one_ne_zero
    · dsimp only at hv1 hv3; subst hv1; subst hv2; subst hv3
      simp [K.one_ne_zero.symm]; rfl
  · intro i
    by_cases h : i.1 < K.q
    · simp [ofF, toF, h]
    · simp [ofF, toF, h, K.one_ne_zero.symm]
      apply Fin.ext; dsimp only; have := i.2; omega

private theorem equivFin_invLine_p111 (K : FinField) : EquivFin (InvLine3 K .p111) (K.q * K.q + K.q + 1) := by
  rcases equivFin_line3 K with ⟨f, g, hfg, hgf⟩
  refine ⟨fun ⟨l, _⟩ => f l, fun i => ⟨g i, ⟨K.zero, by
    dsimp only [nilpOp, smul3]; rw [zero_mul, zero_mul, zero_mul]⟩⟩, ?_, ?_⟩
  · rintro ⟨l, _⟩; apply Subtype.ext; exact hfg l
  · intro i; exact hgf i

private theorem equivFin_springer_p3 (K : FinField) : EquivFin (SpringerFiber3 K .p3) 1 := by
  let l0 : Line3 K := ⟨(K.one, K.zero, K.zero), Or.inl rfl⟩
  let w0 : Plane3 K := ⟨(K.zero, K.zero, K.one), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  let fl0 : SpringerFiber3 K .p3 := ⟨⟨(l0, w0), by
    dsimp only [dot3, l0, w0]; rw [zero_mul, zero_mul, mul_zero, K.zero_add, K.zero_add]⟩,
    ⟨(lineInv_p3_iff K l0).mpr rfl, (planeInv_p3_iff K w0).mpr rfl⟩⟩
  refine ⟨fun _ => ⟨0, by decide⟩, fun _ => fl0, ?_, ?_⟩
  · rintro ⟨⟨⟨l, w⟩, _⟩, ⟨hl, hw⟩⟩
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; exact ((lineInv_p3_iff K l).mp hl).symm
    · apply Subtype.ext; exact ((planeInv_p3_iff K w).mp hw).symm
  · intro i; apply Fin.ext; have := i.2; omega

private theorem equivFin_springer_p21 (K : FinField) : EquivFin (SpringerFiber3 K .p21) (2 * K.q + 1) := by
  let toF : SpringerFiber3 K .p21 → Fin (2 * K.q + 1) := fun ⟨⟨⟨⟨v, _⟩, ⟨w, _⟩⟩, _⟩, _⟩ =>
    if v.1 = K.one ∧ v.2.2 = K.zero then
      if w.2.1 = K.one then ⟨w.2.2.1, by have := w.2.2.2; omega⟩
      else ⟨K.q, by omega⟩
    else if v.1 = K.zero then ⟨K.q + 1 + K.zero.1, by have := K.zero.2; omega⟩
    else ⟨K.q + 1 + v.2.2.1, by have := v.2.2.2; omega⟩
  let ofF : Fin (2 * K.q + 1) → SpringerFiber3 K .p21 := fun i =>
    if h1 : i.1 < K.q then
      let l : Line3 K := ⟨(K.one, K.zero, K.zero), Or.inl rfl⟩
      let w : Plane3 K := ⟨(K.zero, K.one, ⟨i.1, h1⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      ⟨⟨(l, w), by dsimp only [dot3, l, w]; rw [zero_mul, mul_zero, mul_zero, K.zero_add, K.zero_add]⟩,
       ⟨(lineInv_p21_iff K l).mpr rfl, (planeInv_p21_iff K w).mpr rfl⟩⟩
    else if h2 : i.1 = K.q then
      let l : Line3 K := ⟨(K.one, K.zero, K.zero), Or.inl rfl⟩
      let w : Plane3 K := ⟨(K.zero, K.zero, K.one), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
      ⟨⟨(l, w), by dsimp only [dot3, l, w]; rw [zero_mul, zero_mul, mul_zero, K.zero_add, K.zero_add]⟩,
       ⟨(lineInv_p21_iff K l).mpr rfl, (planeInv_p21_iff K w).mpr rfl⟩⟩
    else
      let a : Fin K.q := ⟨i.1 - (K.q + 1), by have := i.2; omega⟩
      let w : Plane3 K := ⟨(K.zero, K.one, K.zero), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      if ha : a = K.zero then
        let l : Line3 K := ⟨(K.zero, K.zero, K.one), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
        ⟨⟨(l, w), by dsimp only [dot3, l, w]; rw [zero_mul, mul_zero, zero_mul, K.zero_add, K.zero_add]⟩,
         ⟨(lineInv_p21_iff K l).mpr rfl, (planeInv_p21_iff K w).mpr rfl⟩⟩
      else
        let l : Line3 K := ⟨(K.one, K.zero, a), Or.inl rfl⟩
        ⟨⟨(l, w), by dsimp only [dot3, l, w]; rw [zero_mul, mul_zero, zero_mul, K.zero_add, K.zero_add]⟩,
         ⟨(lineInv_p21_iff K l).mpr rfl, (planeInv_p21_iff K w).mpr rfl⟩⟩
  refine ⟨toF, ofF, ?_, ?_⟩
  · rintro ⟨⟨⟨⟨⟨v1, v2, v3⟩, hv⟩, ⟨⟨w1, w2, w3⟩, hw⟩⟩, hdot⟩, ⟨hlinv, hwinv⟩⟩
    have hv2 : v2 = K.zero := (lineInv_p21_iff K ⟨(v1, v2, v3), hv⟩).mp hlinv
    have hw1 : w1 = K.zero := (planeInv_p21_iff K ⟨(w1, w2, w3), hw⟩).mp hwinv
    apply Subtype.ext; apply Subtype.ext
    dsimp only [toF, ofF]
    subst hv2; subst hw1
    dsimp only [dot3] at hdot
    have hdot' : K.mul w3 v3 = K.zero := by
      rw [zero_mul, mul_zero, K.zero_add, K.zero_add] at hdot; exact hdot
    rcases hv with hv1 | ⟨_, h10⟩ | ⟨hv1, _, hv3⟩
    · dsimp only at hv1; subst hv1
      by_cases hv3 : v3 = K.zero
      · subst hv3
        rcases hw with h10 | ⟨_, hw2⟩ | ⟨_, hw2, hw3⟩
        · exact absurd h10.symm K.one_ne_zero
        · dsimp only at hw2; subst hw2; simp [w3.2]
        · dsimp only at hw2 hw3; subst hw2; subst hw3; simp [K.one_ne_zero.symm]
      · have hw3 : w3 = K.zero := by
          rcases (mul_eq_zero_iff K w3 v3).mp hdot' with h | h
          · exact h
          · exact absurd h hv3
        subst hw3
        rcases hw with h10 | ⟨_, hw2⟩ | ⟨_, _, h10⟩
        · exact absurd h10.symm K.one_ne_zero
        · dsimp only at hw2; subst hw2
          have h1 : ¬ (K.q + 1 + v3.1 < K.q) := by omega
          have h2 : ¬ (K.q + 1 + v3.1 = K.q) := by omega
          simp [K.one_ne_zero, h1, h2, hv3]
        · exact absurd h10.symm K.one_ne_zero
    · exact absurd h10.symm K.one_ne_zero
    · dsimp only at hv1 hv3; subst hv1; subst hv3
      have hnot : ¬ (K.zero = K.one ∧ K.one = K.zero) := fun h => K.one_ne_zero h.2
      rw [mul_one] at hdot'; subst hdot'
      rcases hw with h10 | ⟨_, hw2⟩ | ⟨_, _, h10⟩
      · exact absurd h10.symm K.one_ne_zero
      · dsimp only at hw2; subst hw2
        have h1 : ¬ (K.q + 1 + K.zero.1 < K.q) := by omega
        have h2 : ¬ (K.q + 1 + K.zero.1 = K.q) := by omega
        simp [hnot, h1, h2]
      · exact absurd h10.symm K.one_ne_zero
  · intro i
    by_cases h1 : i.1 < K.q
    · simp [ofF, toF, h1]
    · by_cases h2 : i.1 = K.q
      · simp [ofF, toF, h2, K.one_ne_zero.symm]
        apply Fin.ext; exact h2.symm
      · by_cases ha : (⟨i.1 - (K.q + 1), by have := i.2; omega⟩ : Fin K.q) = K.zero
        · simp [ofF, toF, h1, h2, ha, K.one_ne_zero]
          apply Fin.ext; dsimp only
          have hval := congrArg Fin.val ha; dsimp only at hval; omega
        · simp [ofF, toF, h1, h2, ha, K.one_ne_zero]
          apply Fin.ext; dsimp only; omega

private theorem equivFin_springer_p111 (K : FinField) :
    EquivFin (SpringerFiber3 K .p111) (springerCount .p111 K.q) := by
  -- Biject SpringerFiber3 K .p111 with Line3 K × Fin (K.q + 1)!
  have hcount : (K.q * K.q + K.q + 1) * (K.q + 1) = springerCount .p111 K.q := by
    dsimp only [springerCount, fDeg3, kfTilde]
    grind
  suffices h : EquivFin (SpringerFiber3 K .p111) ((K.q * K.q + K.q + 1) * (K.q + 1)) from
    equivFin_congr h hcount
  -- Build explicit bijection SpringerFiber3 K .p111 ↔ Line3 K × Fin (K.q + 1)
  let toPair : SpringerFiber3 K .p111 → Line3 K × Fin (K.q + 1) := fun ⟨⟨⟨l, ⟨w, _⟩⟩, _⟩, _⟩ =>
    let idx : Fin (K.q + 1) :=
      if l.1.1 = K.one then
        if w.2.1 ≠ K.zero then ⟨(K.mul (K.inv w.2.1) w.2.2).1, by have := (K.mul (K.inv w.2.1) w.2.2).2; omega⟩
        else ⟨K.q, by omega⟩
      else if l.1.2.1 = K.one then
        if w.1 ≠ K.zero then ⟨(K.mul (K.inv w.1) w.2.2).1, by have := (K.mul (K.inv w.1) w.2.2).2; omega⟩
        else ⟨K.q, by omega⟩
      else
        if w.1 ≠ K.zero then ⟨(K.mul (K.inv w.1) w.2.1).1, by have := (K.mul (K.inv w.1) w.2.1).2; omega⟩
        else ⟨K.q, by omega⟩
    (l, idx)
  let mkPlane : Line3 K → Fin (K.q + 1) → Vec3 K := fun l idx =>
    if l.1.1 = K.one then
      if h : idx.1 < K.q then
        let c : Fin K.q := ⟨idx.1, h⟩
        normVec3 K (K.neg (K.add l.1.2.1 (K.mul c l.1.2.2)), K.one, c)
      else normVec3 K (K.neg l.1.2.2, K.zero, K.one)
    else if l.1.2.1 = K.one then
      if h : idx.1 < K.q then
        let c : Fin K.q := ⟨idx.1, h⟩
        normVec3 K (K.one, K.neg (K.mul c l.1.2.2), c)
      else normVec3 K (K.zero, K.neg l.1.2.2, K.one)
    else
      if h : idx.1 < K.q then
        let c : Fin K.q := ⟨idx.1, h⟩
        normVec3 K (K.one, c, K.zero)
      else normVec3 K (K.zero, K.one, K.zero)
  have hmk_norm : ∀ l idx, IsNormVec3 K (mkPlane l idx) := by
    intro l idx; dsimp only [mkPlane]
    split
    · split
      · exact normVec3_isNorm K _ (Or.inr (Or.inl K.one_ne_zero))
      · exact normVec3_isNorm K _ (Or.inr (Or.inr K.one_ne_zero))
    · split
      · split
        · exact normVec3_isNorm K _ (Or.inl K.one_ne_zero)
        · exact normVec3_isNorm K _ (Or.inr (Or.inr K.one_ne_zero))
      · split
        · exact normVec3_isNorm K _ (Or.inl K.one_ne_zero)
        · exact normVec3_isNorm K _ (Or.inr (Or.inl K.one_ne_zero))
  have hmk_dot : ∀ l idx, dot3 K (mkPlane l idx) l.1 = K.zero := by
    intro ⟨⟨v1, v2, v3⟩, hv⟩ idx; dsimp only [mkPlane]
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1
      rw [if_pos rfl]
      split
      · apply normVec3_dot_zero; dsimp only [dot3]
        rw [mul_one, K.one_mul, K.add_assoc, neg_add]
      · apply normVec3_dot_zero; dsimp only [dot3]
        rw [mul_one, zero_mul, add_zero, K.one_mul, neg_add]
    · dsimp only at hv1 hv2; subst hv1; subst hv2
      rw [if_neg K.one_ne_zero.symm, if_pos rfl]
      split
      · apply normVec3_dot_zero; dsimp only [dot3]
        rw [mul_zero, K.zero_add, mul_one, neg_add]
      · apply normVec3_dot_zero; dsimp only [dot3]
        rw [zero_mul, K.zero_add, mul_one, K.one_mul, neg_add]
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      rw [if_neg K.one_ne_zero.symm, if_neg K.one_ne_zero.symm]
      split
      · apply normVec3_dot_zero; dsimp only [dot3]
        rw [mul_zero, mul_zero, zero_mul, K.zero_add, K.zero_add]
      · apply normVec3_dot_zero; dsimp only [dot3]
        rw [zero_mul, mul_zero, zero_mul, K.zero_add, K.zero_add]
  let ofPair : Line3 K × Fin (K.q + 1) → SpringerFiber3 K .p111 := fun ⟨l, idx⟩ =>
    ⟨⟨(l, ⟨mkPlane l idx, hmk_norm l idx⟩), hmk_dot l idx⟩,
     ⟨⟨K.zero, by dsimp only [nilpOp, smul3]; rw [zero_mul, zero_mul, zero_mul]⟩,
      fun _ _ => by dsimp only [dot3, nilpOp]; rw [mul_zero, mul_zero, mul_zero, K.zero_add, K.zero_add]⟩⟩
  have hnorm_smul : ∀ (c : Fin K.q) (w : Vec3 K), c ≠ K.zero → IsNormVec3 K w →
      normVec3 K (smul3 K c w) = w := by
    intro c ⟨w1, w2, w3⟩ hc hw
    unfold normVec3
    rcases hw with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · dsimp only [smul3]; simp [mul_one, hc, inv_mul K c hc]
      rw [← K.mul_assoc, inv_mul K c hc, K.one_mul, ← K.mul_assoc, inv_mul K c hc, K.one_mul]
    · dsimp only [smul3]; simp [mul_zero, mul_one, hc, inv_mul K c hc]
      rw [← K.mul_assoc, inv_mul K c hc, K.one_mul]
    · dsimp only [smul3]; simp [mul_zero, mul_one, inv_mul K c hc]; rfl
  have hlr : ∀ fl, ofPair (toPair fl) = fl := by
    rintro ⟨⟨⟨⟨⟨v1, v2, v3⟩, hv⟩, ⟨⟨w1, w2, w3⟩, hw⟩⟩, hdot⟩, _⟩
    dsimp only [ofPair, toPair, mkPlane]
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    apply Subtype.ext; dsimp only
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1
      simp only [↓reduceIte]
      dsimp only [dot3] at hdot; rw [mul_one] at hdot
      by_cases hw2 : w2 ≠ K.zero
      · simp only [if_pos hw2, dif_pos (K.mul (K.inv w2) w3).2]
        have heq : (K.neg (K.add v2 (K.mul (K.mul (K.inv w2) w3) v3)), K.one, K.mul (K.inv w2) w3) =
            smul3 K (K.inv w2) (w1, w2, w3) := by
          dsimp only [smul3]
          apply Prod.ext
          · have h1 : w1 = K.neg (K.add (K.mul w2 v2) (K.mul w3 v3)) := by
              rw [K.add_assoc] at hdot; exact (add_eq_zero_iff K _ _).mp hdot
            rw [h1, mul_neg, K.left_distrib, ← K.mul_assoc, inv_mul K w2 hw2, K.one_mul, ← K.mul_assoc]
          · exact Prod.ext (inv_mul K w2 hw2).symm rfl
        rw [heq]
        have hinv_ne : K.inv w2 ≠ K.zero := fun h => by
          have := inv_mul K w2 hw2; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm
        exact hnorm_smul (K.inv w2) (w1, w2, w3) hinv_ne hw
      · simp only [if_neg hw2, dif_neg (Nat.lt_irrefl K.q)]
        have hw2' : w2 = K.zero := Classical.byContradiction hw2
        subst hw2'; rw [zero_mul, add_zero] at hdot
        have hw3 : w3 ≠ K.zero := by
          intro hw3'; subst hw3'; rw [zero_mul, add_zero] at hdot; subst hdot
          rcases hw with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact K.one_ne_zero h.symm
        have heq : (K.neg v3, K.zero, K.one) = smul3 K (K.inv w3) (w1, K.zero, w3) := by
          dsimp only [smul3]
          apply Prod.ext
          · have h1 : w1 = K.neg (K.mul w3 v3) := (add_eq_zero_iff K _ _).mp hdot
            rw [h1, mul_neg, ← K.mul_assoc, inv_mul K w3 hw3, K.one_mul]
          · exact Prod.ext (mul_zero K _).symm (inv_mul K w3 hw3).symm
        rw [heq]
        have hinv_ne : K.inv w3 ≠ K.zero := fun h => by
          have := inv_mul K w3 hw3; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm
        exact hnorm_smul (K.inv w3) (w1, K.zero, w3) hinv_ne hw
    · dsimp only at hv1 hv2; subst hv1; subst hv2
      simp only [if_neg K.one_ne_zero.symm, ↓reduceIte]
      dsimp only [dot3] at hdot; rw [mul_zero, K.zero_add, mul_one] at hdot
      by_cases hw1 : w1 ≠ K.zero
      · simp only [if_pos hw1, dif_pos (K.mul (K.inv w1) w3).2]
        have heq : (K.one, K.neg (K.mul (K.mul (K.inv w1) w3) v3), K.mul (K.inv w1) w3) =
            smul3 K (K.inv w1) (w1, w2, w3) := by
          dsimp only [smul3]
          apply Prod.ext (inv_mul K w1 hw1).symm
          apply Prod.ext
          · have h2 : w2 = K.neg (K.mul w3 v3) := (add_eq_zero_iff K _ _).mp hdot
            rw [h2, mul_neg, ← K.mul_assoc]
          · rfl
        rw [heq]
        have hinv_ne : K.inv w1 ≠ K.zero := fun h => by
          have := inv_mul K w1 hw1; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm
        exact hnorm_smul (K.inv w1) (w1, w2, w3) hinv_ne hw
      · simp only [if_neg hw1, dif_neg (Nat.lt_irrefl K.q)]
        have hw1' : w1 = K.zero := Classical.byContradiction hw1
        subst hw1'
        rw [mul_zero, K.zero_add, mul_one] at hdot
        have hw3 : w3 ≠ K.zero := by
          intro hw3'; subst hw3'; rw [zero_mul, add_zero] at hdot; subst hdot
          rcases hw with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact K.one_ne_zero h.symm
        have heq : (K.zero, K.neg v3, K.one) = smul3 K (K.inv w3) (K.zero, w2, w3) := by
          dsimp only [smul3]
          apply Prod.ext (mul_zero K _).symm
          apply Prod.ext
          · have h2 : w2 = K.neg (K.mul w3 v3) := (add_eq_zero_iff K _ _).mp hdot
            rw [h2, mul_neg, ← K.mul_assoc, inv_mul K w3 hw3, K.one_mul]
          · exact (inv_mul K w3 hw3).symm
        rw [heq]
        have hinv_ne : K.inv w3 ≠ K.zero := fun h => by
          have := inv_mul K w3 hw3; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm
        exact hnorm_smul (K.inv w3) (K.zero, w2, w3) hinv_ne hw
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      simp only [if_neg K.one_ne_zero.symm]
      dsimp only [dot3] at hdot; rw [mul_zero, mul_zero, K.zero_add, K.zero_add, mul_one] at hdot
      subst hdot
      by_cases hw1 : w1 ≠ K.zero
      · simp only [if_pos hw1, dif_pos (K.mul (K.inv w1) w2).2]
        have heq : (K.one, K.mul (K.inv w1) w2, K.zero) = smul3 K (K.inv w1) (w1, w2, K.zero) := by
          dsimp only [smul3]
          exact Prod.ext (inv_mul K w1 hw1).symm (Prod.ext rfl (mul_zero K _).symm)
        rw [heq]
        have hinv_ne : K.inv w1 ≠ K.zero := fun h => by
          have := inv_mul K w1 hw1; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm
        exact hnorm_smul (K.inv w1) (w1, w2, K.zero) hinv_ne hw
      · simp only [if_neg hw1, dif_neg (Nat.lt_irrefl K.q)]
        have hw1' : w1 = K.zero := Classical.byContradiction hw1
        subst hw1'
        rcases hw with h10 | ⟨_, hw2⟩ | ⟨_, _, h10⟩
        · exact absurd h10.symm K.one_ne_zero
        · dsimp only at hw2; rw [hw2]
          simp [normVec3, smul3, mul_zero, K.one_ne_zero, inv_mul K K.one K.one_ne_zero]; rfl
        · exact absurd h10.symm K.one_ne_zero
  have hrl : ∀ p, toPair (ofPair p) = p := by
    rintro ⟨⟨⟨v1, v2, v3⟩, hv⟩, idx⟩
    dsimp only [ofPair, toPair, mkPlane]
    apply Prod.ext
    · rfl
    dsimp only
    have hratio : ∀ (a b c : Fin K.q) (hb : b ≠ K.zero),
        let u := normVec3 K (a, b, c)
        u.2.1 ≠ K.zero ∧ K.mul (K.inv u.2.1) u.2.2 = K.mul (K.inv b) c := by
      intro a b c hb
      -- normVec3 scales by some nonzero s
      have hscale : ∀ (s : Fin K.q), s ≠ K.zero →
          K.mul s b ≠ K.zero ∧ K.mul (K.inv (K.mul s b)) (K.mul s c) = K.mul (K.inv b) c := by
        intro s hs
        have hsb : K.mul s b ≠ K.zero := fun h => by
          rcases (mul_eq_zero_iff K s b).mp h with h1 | h2
          · exact hs h1
          · exact hb h2
        refine ⟨hsb, ?_⟩
        have hinv : K.inv (K.mul s b) = K.mul (K.inv s) (K.inv b) := by
          have h1 : K.mul (K.mul s b) (K.mul (K.inv s) (K.inv b)) = K.one := by
            rw [K.mul_assoc s b, ← K.mul_assoc b (K.inv s), K.mul_comm b (K.inv s),
              K.mul_assoc (K.inv s), ← K.mul_assoc s (K.inv s), K.mul_inv s hs, K.one_mul, K.mul_inv b hb]
          have h2 := congrArg (K.mul (K.inv (K.mul s b))) h1
          rw [← K.mul_assoc, inv_mul K _ hsb, K.one_mul, mul_one] at h2
          exact h2.symm
        rw [hinv, K.mul_assoc, ← K.mul_assoc (K.inv b) s, K.mul_comm (K.inv b) s,
          K.mul_assoc s (K.inv b) c, ← K.mul_assoc (K.inv s) s, inv_mul K s hs, K.one_mul]
      unfold normVec3
      by_cases ha : a ≠ K.zero
      · rw [if_pos ha]; exact hscale (K.inv a) (fun h => by
          have := inv_mul K a ha; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm)
      · rw [if_neg ha, if_pos hb]; exact hscale (K.inv b) (fun h => by
          have := inv_mul K b hb; rw [h, zero_mul] at this; exact K.one_ne_zero this.symm)
    have hratio13 : ∀ (a b c : Fin K.q) (ha : a ≠ K.zero),
        let u := normVec3 K (a, b, c)
        u.1 ≠ K.zero ∧ K.mul (K.inv u.1) u.2.2 = K.mul (K.inv a) c := by
      intro a b c ha
      unfold normVec3; rw [if_pos ha]
      dsimp only [smul3]; rw [inv_mul K a ha]
      refine ⟨K.one_ne_zero, ?_⟩
      have h1 : K.inv K.one = K.one := by
        have := K.mul_inv K.one K.one_ne_zero; rw [K.one_mul] at this; exact this
      rw [h1, K.one_mul]
    have hratio12 : ∀ (a b c : Fin K.q) (ha : a ≠ K.zero),
        let u := normVec3 K (a, b, c)
        u.1 ≠ K.zero ∧ K.mul (K.inv u.1) u.2.1 = K.mul (K.inv a) b := by
      intro a b c ha
      unfold normVec3; rw [if_pos ha]
      dsimp only [smul3]; rw [inv_mul K a ha]
      refine ⟨K.one_ne_zero, ?_⟩
      have h1 : K.inv K.one = K.one := by
        have := K.mul_inv K.one K.one_ne_zero; rw [K.one_mul] at this; exact this
      rw [h1, K.one_mul]
    have hinv1 : K.inv K.one = K.one := by
      have := K.mul_inv K.one K.one_ne_zero; rw [K.one_mul] at this; exact this
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1
      simp only [↓reduceIte]
      by_cases h : idx.1 < K.q
      · simp only [dif_pos h]
        rcases hratio _ K.one ⟨idx.1, h⟩ K.one_ne_zero with ⟨hne, heq⟩
        rw [if_pos hne]; apply Fin.ext; dsimp only; rw [heq, hinv1, K.one_mul]
      · simp only [dif_neg h]
        have hz : (normVec3 K (K.neg v3, K.zero, K.one)).2.1 = K.zero := by
          unfold normVec3; split <;> dsimp only [smul3]
          · exact mul_zero K _
          · simp [mul_zero]
        rw [if_neg (fun hn => hn hz)]
        apply Fin.ext; dsimp only; have := idx.2; omega
    · dsimp only at hv1 hv2; subst hv1; subst hv2
      simp only [if_neg K.one_ne_zero.symm, ↓reduceIte]
      by_cases h : idx.1 < K.q
      · simp only [dif_pos h]
        rcases hratio13 K.one _ ⟨idx.1, h⟩ K.one_ne_zero with ⟨hne, heq⟩
        rw [if_pos hne]; apply Fin.ext; dsimp only; rw [heq, hinv1, K.one_mul]
      · simp only [dif_neg h]
        have hz : (normVec3 K (K.zero, K.neg v3, K.one)).1 = K.zero := by
          unfold normVec3; rw [if_neg (fun h => h rfl)]
          split <;> dsimp only [smul3] <;> exact mul_zero K _
        rw [if_neg (fun hn => hn hz)]
        apply Fin.ext; dsimp only; have := idx.2; omega
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      simp only [if_neg K.one_ne_zero.symm]
      by_cases h : idx.1 < K.q
      · simp only [dif_pos h]
        rcases hratio12 K.one ⟨idx.1, h⟩ K.zero K.one_ne_zero with ⟨hne, heq⟩
        rw [if_pos hne]; apply Fin.ext; dsimp only; rw [heq, hinv1, K.one_mul]
      · simp only [dif_neg h]
        have hz : (normVec3 K (K.zero, K.one, K.zero)).1 = K.zero := by
          unfold normVec3; rw [if_neg (fun h => h rfl), if_pos K.one_ne_zero]
          exact mul_zero K _
        rw [if_neg (fun hn => hn hz)]
        apply Fin.ext; dsimp only; have := idx.2; omega
  rcases equivFin_prod (equivFin_line3 K) ⟨id, id, fun _ => rfl, fun _ => rfl⟩ with ⟨f, g, hfg, hgf⟩
  exact ⟨fun fl => f (toPair fl), fun i => ofPair (g i),
    fun fl => by dsimp only; rw [hfg, hlr], fun i => by dsimp only; rw [hrl, hgf]⟩

private theorem part4 (K : FinField) (μ : Partition3) :
    EquivFin (SpringerFiber3 K μ) (springerCount μ K.q) ∧
    EquivFin (InvLine3 K μ) (spalt12Count μ K.q) := by
  cases μ with
  | p3 => exact ⟨equivFin_springer_p3 K, equivFin_invLine_p3 K⟩
  | p21 =>
    refine ⟨equivFin_congr (equivFin_springer_p21 K) (by dsimp [springerCount, fDeg3, kfTilde]; omega),
            equivFin_congr (equivFin_invLine_p21 K) (by dsimp [spalt12Count, kfTilde]; omega)⟩
  | p111 =>
    refine ⟨equivFin_springer_p111 K,
            equivFin_congr (equivFin_invLine_p111 K) (by dsimp [spalt12Count, kfTilde]; omega)⟩

private theorem part5 (K : FinField) :
    EquivFin (HallSub21To11 K) 1 ∧ EquivFin (HallSub21To2 K) K.q := by
  constructor
  · let l0 : InvLine3 K .p21 := ⟨⟨(K.one, K.zero, K.zero), Or.inl rfl⟩, (lineInv_p21_iff K _).mpr rfl⟩
    let pt : HallSub21To11 K := ⟨l0, (quotZero_p21_iff K l0.1).mpr rfl⟩
    refine ⟨fun _ => ⟨0, by decide⟩, fun _ => pt, ?_, ?_⟩
    · rintro ⟨⟨l, _⟩, hq⟩
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact ((quotZero_p21_iff K l).mp hq).symm
    · intro i; apply Fin.ext; have := i.2; omega
  · let toF : HallSub21To2 K → Fin K.q := fun x =>
      if x.1.1.1.1 = K.zero then K.zero else x.1.1.1.2.2
    let ofF : Fin K.q → HallSub21To2 K := fun a =>
      if ha : a = K.zero then
        let l : Line3 K := ⟨(K.zero, K.zero, K.one), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
        ⟨⟨l, (lineInv_p21_iff K l).mpr rfl⟩, fun hq =>
          K.one_ne_zero (congrArg Prod.fst ((quotZero_p21_iff K l).mp hq)).symm⟩
      else
        let l : Line3 K := ⟨(K.one, K.zero, a), Or.inl rfl⟩
        ⟨⟨l, (lineInv_p21_iff K l).mpr rfl⟩, fun hq =>
          ha (congrArg (fun p : Vec3 K => p.2.2) ((quotZero_p21_iff K l).mp hq))⟩
    refine ⟨toF, ofF, ?_, ?_⟩
    · rintro ⟨⟨⟨⟨v1, v2, v3⟩, hv⟩, hinv⟩, hnq⟩
      have hv2 : v2 = K.zero := (lineInv_p21_iff K ⟨(v1, v2, v3), hv⟩).mp hinv
      rcases hv with hv1 | ⟨_, h10⟩ | ⟨hv1, _, hv3⟩
      · have hv3 : v3 ≠ K.zero := fun h => by
          apply hnq
          exact (quotZero_p21_iff K ⟨(v1, v2, v3), Or.inl hv1⟩).mpr (Prod.ext hv1 (Prod.ext hv2 h))
        dsimp only at hv1
        have hto : toF ⟨⟨⟨(v1, v2, v3), Or.inl hv1⟩, hinv⟩, hnq⟩ = v3 := by
          dsimp only [toF]; rw [if_neg (by rw [hv1]; exact K.one_ne_zero)]
        rw [hto]; dsimp only [ofF]; simp [hv3]
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact Prod.ext hv1.symm (Prod.ext hv2.symm rfl)
      · exact absurd (h10.symm.trans hv2) K.one_ne_zero
      · dsimp only at hv1 hv3
        have hto : toF ⟨⟨⟨(v1, v2, v3), Or.inr (Or.inr ⟨hv1, hv2, hv3⟩)⟩, hinv⟩, hnq⟩ = K.zero := by
          dsimp only [toF]; rw [if_pos hv1]
        rw [hto]; dsimp only [ofF]; simp
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact Prod.ext hv1.symm (Prod.ext hv2.symm hv3.symm)
    · intro a
      by_cases ha : a = K.zero
      · simp [ofF, toF, ha]
      · simp [ofF, toF, ha, K.one_ne_zero]

/-! ## Section 5: General-`n` `q`-Binomial and `|GL_n(F_q)|` Identities (Part 6) -/

private theorem qInt_add (q a b : Nat) :
    qInt q (a + b) = q ^ b * qInt q a + qInt q b := by
  induction b with
  | zero => simp [qInt]
  | succ b ih =>
    rw [Nat.add_succ]
    change 1 + q * qInt q (a + b) = q ^ (b + 1) * qInt q a + (1 + q * qInt q b)
    rw [ih, Nat.pow_succ]
    grind

private theorem qBinom_fact (q : Nat) : ∀ (n k : Nat), k ≤ n →
    qBinom q n k * qFact q k * qFact q (n - k) = qFact q n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [qBinom, qFact]
    | succ k' =>
      by_cases hlt : k' + 1 ≤ n
      · change (q ^ (k' + 1) * qBinom q n (k' + 1) + qBinom q n k') *
          qFact q (k' + 1) * qFact q (n + 1 - (k' + 1)) = qInt q (n + 1) * qFact q n
        have hsub : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub]
        have ih1 := ih (k' + 1) hlt
        have ih2 := ih k' (by omega)
        have hqint : qInt q (n + 1) = q ^ (k' + 1) * qInt q (n - k') + qInt q (k' + 1) := by
          have : n + 1 = (n - k') + (k' + 1) := by omega
          rw [this, qInt_add]
        rw [hqint]
        have hf1 : qFact q (n - k') = qInt q (n - k') * qFact q (n - (k' + 1)) := by
          rw [hsub2]; rfl
        have hf2 : qFact q (k' + 1) = qInt q (k' + 1) * qFact q k' := rfl
        calc (q ^ (k' + 1) * qBinom q n (k' + 1) + qBinom q n k') * qFact q (k' + 1) * qFact q (n - k')
            = q ^ (k' + 1) * qInt q (n - k') * (qBinom q n (k' + 1) * qFact q (k' + 1) * qFact q (n - (k' + 1))) +
              qInt q (k' + 1) * (qBinom q n k' * qFact q k' * qFact q (n - k')) := by
                rw [hf1] at *
                calc (q ^ (k' + 1) * qBinom q n (k' + 1) + qBinom q n k') * qFact q (k' + 1) *
                      (qInt q (n - k') * qFact q (n - (k' + 1)))
                    = q ^ (k' + 1) * qBinom q n (k' + 1) * qFact q (k' + 1) *
                        (qInt q (n - k') * qFact q (n - (k' + 1))) +
                      qBinom q n k' * qFact q (k' + 1) *
                        (qInt q (n - k') * qFact q (n - (k' + 1))) := by grind
                  _ = q ^ (k' + 1) * qInt q (n - k') * (qBinom q n (k' + 1) * qFact q (k' + 1) * qFact q (n - (k' + 1))) +
                      qInt q (k' + 1) * (qBinom q n k' * qFact q k' * (qInt q (n - k') * qFact q (n - (k' + 1)))) := by
                        rw [hf2]; grind
          _ = q ^ (k' + 1) * qInt q (n - k') * qFact q n + qInt q (k' + 1) * qFact q n := by
                rw [ih1, ih2]
          _ = (q ^ (k' + 1) * qInt q (n - k') + qInt q (k' + 1)) * qFact q n := by grind
      · have heq : k' = n := by omega
        subst heq
        have hzero : ∀ m, qBinom q m (m + 1) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            change q ^ (m + 2) * qBinom q m (m + 2) + qBinom q m (m + 1) = 0
            have hgt : ∀ a b, a < b → qBinom q a b = 0 := by
              intro a; induction a with
              | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
              | succ a iha =>
                intro b hb; cases b with
                | zero => omega
                | succ b' =>
                  change q ^ (b' + 1) * qBinom q a (b' + 1) + qBinom q a b' = 0
                  rw [iha (b' + 1) (by omega), iha b' (by omega)]; simp
            rw [hgt m (m + 2) (by omega), ihm]; simp
        have hone : ∀ m, qBinom q m m = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            change q ^ (m + 1) * qBinom q m (m + 1) + qBinom q m m = 1
            rw [hzero m, ihm]; simp
        rw [hone (k' + 1), Nat.sub_self]
        simp [qFact]

private theorem q_sub_one_mul_qInt (q : Nat) (hq : 1 ≤ q) (m : Nat) :
    (q - 1) * qInt q m = q ^ m - 1 := by
  induction m with
  | zero => simp [qInt]
  | succ m ih =>
    change (q - 1) * (1 + q * qInt q m) = q ^ (m + 1) - 1
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have h1 : (q - 1) * (1 + q * qInt q m) = (q - 1) + q * ((q - 1) * qInt q m) := by grind
    rw [h1, ih, Nat.pow_succ]
    have h2 : q * (q ^ m - 1) = q * q ^ m - q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hle : q ≤ q * q ^ m := Nat.le_mul_of_pos_right q hpow
    rw [h2, Nat.mul_comm (q ^ m) q]; omega

private theorem glOrder_eq (q : Nat) (hq : 1 ≤ q) (n : Nat) :
    glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n := by
  -- Prove by induction on k ≤ n:
  -- glOrderAux q n k * qFact q (n - k) = (q - 1)^k * q^(k*(k-1)/2) * qFact q n
  have haux : ∀ k, k ≤ n →
      glOrderAux q n k * qFact q (n - k) = (q - 1) ^ k * q ^ (k * (k - 1) / 2) * qFact q n := by
    intro k
    induction k with
    | zero =>
      intro _; simp [glOrderAux, Nat.sub_zero]
    | succ k ih =>
      intro hk
      have hfactor : q ^ n - q ^ k = q ^ k * (q - 1) * qInt q (n - k) := by
        have h1 : q ^ n = q ^ k * q ^ (n - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [h1, Nat.mul_assoc, q_sub_one_mul_qInt q hq, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfact : qFact q (n - k) = qInt q (n - k) * qFact q (n - (k + 1)) := by
        rw [hsub]; rfl
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => rfl
        | succ k' =>
          have : (k' + 2) * (k' + 1) = (k' + 1) * k' + 2 * (k' + 1) := by grind
          rw [this, Nat.add_mul_div_left _ _ (by decide)]
          simp
      change (q ^ n - q ^ k) * glOrderAux q n k * qFact q (n - (k + 1)) =
        (q - 1) ^ (k + 1) * q ^ ((k + 1) * k / 2) * qFact q n
      rw [hfactor, htri, Nat.pow_add q, Nat.pow_succ (q - 1)]
      calc q ^ k * (q - 1) * qInt q (n - k) * glOrderAux q n k * qFact q (n - (k + 1))
          = q ^ k * (q - 1) * (glOrderAux q n k * (qInt q (n - k) * qFact q (n - (k + 1)))) := by grind
        _ = q ^ k * (q - 1) * (glOrderAux q n k * qFact q (n - k)) := by rw [← hfact]
        _ = q ^ k * (q - 1) * ((q - 1) ^ k * q ^ (k * (k - 1) / 2) * qFact q n) := by rw [ih (by omega)]
        _ = (q - 1) ^ k * (q - 1) * (q ^ (k * (k - 1) / 2) * q ^ k) * qFact q n := by grind
  have h := haux n (Nat.le_refl n)
  rw [Nat.sub_self] at h
  change glOrder q n * 1 = _ at h
  rw [Nat.mul_one] at h
  exact h

end Mo491404Proof

theorem OMA.solution : type_of% @OMA.S_mo_491404.main :=
  ⟨Mo491404Proof.part1,
   Mo491404Proof.part2,
   Mo491404Proof.part3,
   Mo491404Proof.part4,
   Mo491404Proof.part5,
   fun q n k => ⟨Mo491404Proof.qBinom_fact q n k, fun hq => Mo491404Proof.glOrder_eq q hq n⟩,
   ⟨rfl, rfl⟩⟩
