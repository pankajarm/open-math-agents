import OMAStatements.S_mo_251944
import Mathlib.Tactic

open OMA.S_mo_251944

theorem w25b_der_ext {k : Type*} [CommRing k] {D₁ D₂ : DerTruncPoly2 k}
    (h : ∀ w, D₁.toFun w = D₂.toFun w) : D₁ = D₂ := by
  obtain ⟨f1, _, _, _⟩ := D₁
  obtain ⟨f2, _, _, _⟩ := D₂
  have hf : f1 = f2 := funext h
  subst hf
  rfl

def w25bD (k : Type*) [CommRing k] : DerTruncPoly2 k where
  toFun w := ⟨0, w.c1, 0⟩
  map_add u v := by
    simp [TruncPoly2.add]
  map_smul r u := by
    simp [TruncPoly2.smul]
  leibniz u v := by
    simp only [TruncPoly2.add, TruncPoly2.mul, TruncPoly2.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

theorem w25b_part1 (k : Type*) [CommRing k] [Nontrivial k] :
    (∀ lam : LinearFormTruncPoly2 k,
        ∃ v : TruncPoly2 k, v ≠ TruncPoly2.zero ∧ ∀ w : TruncPoly2 k, lam.toFun (v.mul w) = 0) ∧
      ¬ ∃ Delta : DerTruncPoly2 k → TruncPoly2 k,
          (∀ D₁ D₂, Delta (D₁.add D₂) = (Delta D₁).add (Delta D₂)) ∧
          (∀ (z : TruncPoly2 k) (D : DerTruncPoly2 k),
            D.toFun z = (Delta (DerTruncPoly2.act z D)).add (z.mul (Delta D)).neg) := by
  constructor
  · intro lam
    by_cases hx : lam.toFun ⟨0, 1, 0⟩ = 0
    · refine ⟨⟨0, 1, 0⟩, ?_, ?_⟩
      · intro h
        have := congrArg TruncPoly2.c1 h
        simp [TruncPoly2.zero] at this
      · intro w
        have e : TruncPoly2.mul ⟨0, 1, 0⟩ w = TruncPoly2.smul w.c0 ⟨(0 : k), 1, 0⟩ := by
          simp only [TruncPoly2.mul, TruncPoly2.smul, TruncPoly2.mk.injEq]
          refine ⟨by ring, by ring, by ring⟩
        rw [e, lam.map_smul, hx, mul_zero]
    · refine ⟨⟨0, lam.toFun ⟨0, 0, 1⟩, -lam.toFun ⟨0, 1, 0⟩⟩, ?_, ?_⟩
      · intro h
        have := congrArg TruncPoly2.c2 h
        simp [TruncPoly2.zero] at this
        exact hx this
      · intro w
        have e : TruncPoly2.mul ⟨0, lam.toFun ⟨0, 0, 1⟩, -lam.toFun ⟨0, 1, 0⟩⟩ w =
            (TruncPoly2.smul (w.c0 * lam.toFun ⟨0, 0, 1⟩) ⟨(0 : k), 1, 0⟩).add
              (TruncPoly2.smul (w.c0 * -lam.toFun ⟨0, 1, 0⟩) ⟨(0 : k), 0, 1⟩) := by
          simp only [TruncPoly2.mul, TruncPoly2.smul, TruncPoly2.add, TruncPoly2.mk.injEq]
          refine ⟨by ring, by ring, by ring⟩
        rw [e, lam.map_add, lam.map_smul, lam.map_smul]
        ring
  · rintro ⟨Δ, -, hΔ⟩
    have hxy : DerTruncPoly2.act ⟨0, 1, 0⟩ (w25bD k) = DerTruncPoly2.act ⟨0, 0, 1⟩ (w25bD k) := by
      apply w25b_der_ext
      intro w
      simp [DerTruncPoly2.act, w25bD, TruncPoly2.mul]
    have h1 := hΔ ⟨0, 1, 0⟩ (w25bD k)
    have h2 := hΔ ⟨0, 0, 1⟩ (w25bD k)
    rw [hxy] at h1
    generalize Δ (DerTruncPoly2.act ⟨0, 0, 1⟩ (w25bD k)) = T at h1 h2
    generalize Δ (w25bD k) = d at h1 h2
    have e1 := congrArg TruncPoly2.c1 h1
    have e2 := congrArg TruncPoly2.c1 h2
    have e3 := congrArg TruncPoly2.c2 h1
    have e4 := congrArg TruncPoly2.c2 h2
    simp only [w25bD, TruncPoly2.add, TruncPoly2.mul, TruncPoly2.neg] at e1 e2 e3 e4
    exact one_ne_zero (by linear_combination e1 - e2 - e4 + e3 : (1 : k) = 0)

theorem w25b_part2 (k : Type*) [CommRing k] :
    (∀ u v : DualNum k, (u.mul v).trace = (v.mul u).trace) ∧
      (∀ v : DualNum k, (∀ w : DualNum k, (v.mul w).trace = 0) → v = ⟨0, 0⟩) ∧
      (∀ (c : k) (z : DualNum k),
        DualNum.eulerDer c z =
          (DualNum.mk (-(z.c0 * c)) 0).add (z.mul ⟨-c, 0⟩).neg) := by
  refine ⟨fun u v => ?_, fun v hv => ?_, fun c z => ?_⟩
  · simp only [DualNum.mul, DualNum.trace]; ring
  · have h1 := hv ⟨1, 0⟩
    have h2 := hv ⟨0, 1⟩
    simp only [DualNum.mul, DualNum.trace] at h1 h2
    obtain ⟨v0, v1⟩ := v
    simp only [DualNum.mk.injEq]
    constructor
    · linear_combination h2
    · linear_combination h1
  · simp only [DualNum.eulerDer, DualNum.add, DualNum.mul, DualNum.neg, DualNum.mk.injEq]
    constructor <;> ring

/-! Part 3 tuple lemmas -/

section P3
variable {k A : Type*} [CommRing k] [Ring A]

theorem w25b_cons_apply {n : ℕ} (x : A) (p : Fin (n + 1) → A) (m : ℕ) (h : m < n + 2) :
    (Fin.cons x p : Fin (n + 2) → A) ⟨m, h⟩ = if hm : m = 0 then x else p ⟨m - 1, by omega⟩ := by
  rcases m with _ | m
  · rfl
  · rfl

theorem w25b_face0_cons {n : ℕ} (a : Fin (n + 2) → A) :
    faceTuple (n := n + 1) ⟨0, by omega⟩ (Fin.cons (1 : A) a : Fin (n + 3) → A) = a := by
  funext ⟨m, hm⟩
  simp only [faceTuple, w25b_cons_apply]
  split_ifs <;> (try simp only [one_mul, mul_one]) <;> first
    | contradiction
    | omega
    | rfl
    | (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega)
    | (congr 1 <;> (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega))

theorem w25b_faceS_cons {n : ℕ} (a : Fin (n + 2) → A) (j : ℕ) (hj : j ≤ n) :
    faceTuple (n := n + 1) ⟨j + 1, by omega⟩ (Fin.cons (1 : A) a : Fin (n + 3) → A) =
      Fin.cons (1 : A) (faceTuple (n := n) ⟨j, by omega⟩ a) := by
  funext ⟨m, hm⟩
  simp only [faceTuple, w25b_cons_apply]
  split_ifs <;> (try simp only [one_mul, mul_one]) <;> first
    | contradiction
    | omega
    | rfl
    | (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega)
    | (congr 1 <;> (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega))

theorem w25b_R1 {n : ℕ} (a : Fin (n + 2) → A) (i j : Fin (n + 2)) (hi : i.1 = 0) (hj : j.1 = n + 1) :
    faceTuple i (cycTuple a) = faceTuple j a := by
  funext ⟨m, hm⟩
  simp only [faceTuple, cycTuple]
  split_ifs <;> (try simp only [one_mul, mul_one]) <;> first
    | contradiction
    | omega
    | rfl
    | (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega)
    | (congr 1 <;> (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega))

theorem w25b_R2 {n : ℕ} (a : Fin (n + 2) → A) (i j : Fin (n + 2)) (hij : j.1 = i.1 + 1) :
    faceTuple j (cycTuple a) = cycTuple (faceTuple i a) := by
  funext ⟨m, hm⟩
  simp only [faceTuple, cycTuple]
  split_ifs <;> (try simp only [one_mul, mul_one]) <;> first
    | contradiction
    | omega
    | rfl
    | (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega)
    | (congr 1 <;> (apply congrArg a; apply Fin.ext; (try simp only [Fin.val_mk, Fin.val_zero]); omega))

theorem w25b_iter_formula {n : ℕ} (a : Fin (n + 1) → A) (r : ℕ) (hr : r ≤ n + 1) (m : ℕ)
    (hm : m < n + 1) :
    (cycTuple^[r] a) ⟨m, hm⟩ =
      a ⟨if r ≤ m then m - r else m + (n + 1) - r, by split_ifs <;> omega⟩ := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : m = 0
    · subst h0
      show (cycTuple^[r] a) ⟨n, by omega⟩ = _
      rw [ih (by omega) n (by omega)]
      apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; split_ifs <;> omega
    · show (if m = 0 then _ else (cycTuple^[r] a) ⟨m - 1, by omega⟩) = _
      rw [if_neg h0, ih (by omega) (m - 1) (by omega)]
      apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; split_ifs <;> omega

theorem w25b_iter_id {n : ℕ} (a : Fin (n + 1) → A) : cycTuple^[n + 1] a = a := by
  funext ⟨m, hm⟩
  rw [w25b_iter_formula a (n + 1) le_rfl m hm]
  apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; split_ifs <;> omega

theorem w25b_pow {n : ℕ} (f : Cochain k A n) (r : ℕ) (a : Fin (n + 1) → A) :
    cycOpPow r f a = signPow k (n * r) * f (cycTuple^[r] a) := by
  induction r generalizing a with
  | zero => simp [cycOpPow, signPow]
  | succ r ih =>
    show signPow k n * cycOpPow r f (cycTuple a) = _
    rw [ih, Function.iterate_succ_apply, signPow, signPow, signPow, Nat.mul_succ, pow_add]
    ring

theorem w25b_tele (c : ℕ → k) (n : ℕ) (h : c (n + 1) = c 0) :
    ∑ r : Fin (n + 1), (c r.1 - c (r.1 + 1)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => c r - c (r + 1)), Finset.sum_range_sub', h, sub_self]

theorem w25b_pow_last {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) :
    cycOpPow (n + 1) f a = cycOpPow 0 f a := by
  rw [w25b_pow, w25b_iter_id, signPow, Even.neg_one_pow (Nat.even_mul_succ_self n), one_mul]
  rfl

theorem w25b_p3ii_a {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp f a - cycOp (normOp f) a = 0 := by
  have hshift : cycOp (normOp f) a = ∑ r : Fin (n + 1), cycOpPow (r.1 + 1) f a := by
    simp only [cycOp, normOp, Finset.mul_sum]; rfl
  rw [hshift, normOp, ← Finset.sum_sub_distrib]
  exact w25b_tele (fun r => cycOpPow r f a) n (w25b_pow_last f a)

theorem w25b_p3ii_b {n : ℕ} (f : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp (fun x => f x - cycOp f x) a = 0 := by
  have hg : ∀ r : ℕ, cycOpPow r (fun x => f x - cycOp f x) a = cycOpPow r f a - cycOpPow (r + 1) f a := by
    intro r
    rw [w25b_pow, w25b_pow, w25b_pow]
    simp only [cycOp]
    rw [Function.iterate_succ_apply', signPow, signPow, signPow, Nat.mul_succ, pow_add]
    ring
  simp only [normOp, hg]
  exact w25b_tele (fun r => cycOpPow r f a) n (w25b_pow_last f a)

theorem w25b_p3i {n : ℕ} (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    barCoboundary (extraDeg f) a + extraDeg (barCoboundary f) a = f a := by
  simp only [barCoboundary, extraDeg]
  rw [Fin.sum_univ_succ (n := n + 1)]
  have h0 : signPow k ((0 : Fin (n + 2)).1) *
      f (faceTuple (n := n + 1) ⟨(0 : Fin (n + 2)).1, by omega⟩ (Fin.cons (1 : A) a)) = f a := by
    simp only [Fin.val_zero, signPow, pow_zero, one_mul]
    rw [w25b_face0_cons]
  have hS : ∀ i : Fin (n + 1), signPow k (i.succ.1) *
      f (faceTuple (n := n + 1) ⟨i.succ.1, by omega⟩ (Fin.cons (1 : A) a)) =
      -(signPow k i.1 * f (Fin.cons 1 (faceTuple ⟨i.1, by omega⟩ a))) := by
    intro i
    simp only [Fin.val_succ]
    rw [w25b_faceS_cons a i.1 (by omega), signPow, signPow, pow_succ]
    ring
  rw [h0, Finset.sum_congr rfl (fun i _ => hS i), Finset.sum_neg_distrib]
  ring

theorem w25b_p3iii_a {n : ℕ} (f : Cochain k A n) (a : Fin (n + 2) → A) :
    hochCoboundary f a - cycOp (hochCoboundary f) a =
      barCoboundary (fun x => f x - cycOp f x) a := by
  simp only [hochCoboundary, cycOp, barCoboundary]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 2) => signPow k i.1 * f (faceTuple i a)),
    Fin.sum_univ_succ (fun i : Fin (n + 2) => signPow k i.1 * f (faceTuple i (cycTuple a)))]
  rw [w25b_R1 a 0 (Fin.last (n + 1)) rfl rfl]
  have eS : ∀ i : Fin (n + 1),
      faceTuple i.succ (cycTuple a) = cycTuple (faceTuple ⟨i.1, by omega⟩ a) :=
    fun i => w25b_R2 a _ _ rfl
  have eC : ∀ i : Fin (n + 1), faceTuple (Fin.castSucc i) a = faceTuple ⟨i.1, by omega⟩ a :=
    fun i => rfl
  simp only [eS, eC, Fin.val_succ, Fin.coe_castSucc, Fin.val_last, Fin.val_zero]
  have key : ∀ i : Fin (n + 1), signPow k (n + 1) *
      (signPow k (i.1 + 1) * f (cycTuple (faceTuple ⟨i.1, by omega⟩ a))) =
      signPow k i.1 * (signPow k n * f (cycTuple (faceTuple ⟨i.1, by omega⟩ a))) := by
    intro i; simp only [signPow, pow_succ]; ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => key i)]
  simp only [mul_sub, Finset.sum_sub_distrib, signPow, pow_zero]
  ring

theorem w25b_T1 {n : ℕ} (a : Fin (n + 2) → A) :
    ∀ (r : ℕ) (i j : Fin (n + 2)), i.1 + r = j.1 → j.1 ≤ n →
      cycTuple^[r] (faceTuple i a) = faceTuple j (cycTuple^[r] a) := by
  intro r
  induction r with
  | zero =>
    intro i j h _
    have : i = j := Fin.ext (by omega)
    rw [this]; rfl
  | succ r ih =>
    intro i j h hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih i ⟨i.1 + r, by omega⟩ rfl (by simp; omega)]
    exact (w25b_R2 _ _ _ (by simp; omega)).symm

theorem w25b_T2 {n : ℕ} (a : Fin (n + 2) → A) :
    ∀ (d : ℕ) (i j : Fin (n + 2)) (r : ℕ), r + i.1 = n + 1 + d → j.1 = d → r ≤ n →
      cycTuple^[r] (faceTuple i a) = faceTuple j (cycTuple^[r + 1] a) := by
  intro d
  induction d with
  | zero =>
    intro i j r h hj hr
    by_cases hi : i.1 = n + 1
    · have hr0 : r = 0 := by omega
      subst hr0
      exact (w25b_R1 a j i hj hi).symm
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have e1 := w25b_T1 a r' i ⟨n, by omega⟩ (by simp; omega) le_rfl
      have e2 := w25b_R2 (cycTuple^[r'] a) ⟨n, by omega⟩ (Fin.last (n + 1)) rfl
      have e3 := w25b_R1 (cycTuple (cycTuple^[r'] a)) j (Fin.last (n + 1)) hj rfl
      rw [Function.iterate_succ_apply', e1, ← e2, ← e3, Function.iterate_succ_apply' cycTuple (r' + 1) a,
        Function.iterate_succ_apply' cycTuple r' a]
  | succ d ih =>
    intro i j r h hj hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Function.iterate_succ_apply', ih i ⟨d, by omega⟩ r' (by omega) rfl (by omega),
      ← w25b_R2 _ _ _ (by simp; omega), ← Function.iterate_succ_apply' cycTuple (r' + 1) a]

def w25bφ (n : ℕ) (p : Fin (n + 2) × Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  if h : p.1.1 + p.2.1 ≤ n then (⟨p.2.1, by omega⟩, ⟨p.1.1 + p.2.1, by omega⟩)
  else (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1 + p.2.1 - n - 1, by omega⟩)

def w25bψ (n : ℕ) (q : Fin (n + 2) × Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  if h : q.1.1 ≤ q.2.1 then (⟨q.2.1 - q.1.1, by omega⟩, ⟨q.1.1, by omega⟩)
  else (⟨q.2.1 + n + 2 - q.1.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩)

theorem w25bφ_pos (n : ℕ) (p : Fin (n + 2) × Fin (n + 1)) (h : p.1.1 + p.2.1 ≤ n) :
    w25bφ n p = (⟨p.2.1, by omega⟩, ⟨p.1.1 + p.2.1, by omega⟩) := dif_pos h

theorem w25bφ_neg (n : ℕ) (p : Fin (n + 2) × Fin (n + 1)) (h : ¬ p.1.1 + p.2.1 ≤ n) :
    w25bφ n p = (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1 + p.2.1 - n - 1, by omega⟩) := dif_neg h

theorem w25bψ_pos (n : ℕ) (q : Fin (n + 2) × Fin (n + 1)) (h : q.1.1 ≤ q.2.1) :
    w25bψ n q = (⟨q.2.1 - q.1.1, by omega⟩, ⟨q.1.1, by omega⟩) := dif_pos h

theorem w25bψ_neg (n : ℕ) (q : Fin (n + 2) × Fin (n + 1)) (h : ¬ q.1.1 ≤ q.2.1) :
    w25bψ n q = (⟨q.2.1 + n + 2 - q.1.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩) := dif_neg h

theorem w25b_ψφ (n : ℕ) (p : Fin (n + 2) × Fin (n + 1)) : w25bψ n (w25bφ n p) = p := by
  by_cases h : p.1.1 + p.2.1 ≤ n
  · rw [w25bφ_pos n p h, w25bψ_pos _ _ (by simp)]
    ext <;> simp
  · rw [w25bφ_neg n p h, w25bψ_neg _ _ (by simp; omega)]
    ext <;> simp <;> omega

theorem w25b_φψ (n : ℕ) (q : Fin (n + 2) × Fin (n + 1)) : w25bφ n (w25bψ n q) = q := by
  by_cases h : q.1.1 ≤ q.2.1
  · rw [w25bψ_pos n q h, w25bφ_pos _ _ (by simp; omega)]
    ext <;> simp <;> omega
  · rw [w25bψ_neg n q h, w25bφ_neg _ _ (by simp; omega)]
    ext <;> simp <;> omega

theorem w25b_sign (x y c : ℕ) (h : y = x + 2 * c) : (-1 : k) ^ x = (-1 : k) ^ y := by
  subst h; simp [pow_add, pow_mul]

theorem w25b_p3iii_b {n : ℕ} (f : Cochain k A n) (a : Fin (n + 2) → A) :
    hochCoboundary (normOp f) a = normOp (barCoboundary f) a := by
  simp only [hochCoboundary, normOp, w25b_pow, barCoboundary, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_nbij' (w25bφ n) (w25bψ n) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun p _ => w25b_ψφ n p) (fun q _ => w25b_φψ n q) ?_
  rintro ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ -
  by_cases h : i + r ≤ n
  · simp only [w25bφ, h, dite_true]
    rw [w25b_T1 a r ⟨i, hi⟩ ⟨i + r, by omega⟩ rfl h]
    have e : (n + 1) * r + (i + r) = i + n * r + 2 * r := by ring
    have hs : signPow k i * signPow k (n * r) = signPow k ((n + 1) * r) * signPow k (i + r) := by
      simp only [signPow, ← pow_add]; exact w25b_sign (k := k) _ _ r e
    rw [← mul_assoc, ← mul_assoc, hs]
  · simp only [w25bφ, h, dite_false]
    rw [w25b_T2 a (i + r - n - 1) ⟨i, hi⟩ ⟨i + r - n - 1, by omega⟩ r (by simp; omega) rfl
      (by omega)]
    have e : (n + 1) * (r + 1) + (i + r - n - 1) = i + n * r + 2 * r := by
      have h2 : (n + 1) * (r + 1) = n * r + n + r + 1 := by ring
      omega
    have hs : signPow k i * signPow k (n * r) =
        signPow k ((n + 1) * (r + 1)) * signPow k (i + r - n - 1) := by
      simp only [signPow, ← pow_add]; exact w25b_sign (k := k) _ _ r e
    rw [← mul_assoc, ← mul_assoc, hs]

theorem w25b_face_reg {n : ℕ} (a : Fin (n + 2) → A) (i : Fin (n + 2)) (hi : i.1 ≤ n) (m : ℕ)
    (hm : m < n + 1) :
    faceTuple i a ⟨m, hm⟩ = if m < i.1 then a ⟨m, by omega⟩ else if m = i.1 then
      a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩ else a ⟨m + 1, by omega⟩ := by
  simp only [faceTuple, hi, dite_true]

theorem w25b_face_cyc {n : ℕ} (a : Fin (n + 2) → A) (i : Fin (n + 2)) (hi : i.1 = n + 1) (m : ℕ)
    (hm : m < n + 1) :
    faceTuple i a ⟨m, hm⟩ = if m = 0 then a ⟨n + 1, by omega⟩ * a ⟨0, by omega⟩ else a ⟨m, by omega⟩ := by
  simp only [faceTuple, show ¬ i.1 ≤ n by omega, dite_false]

theorem w25b_S {n : ℕ} (a : Fin (n + 3) → A) (i : Fin (n + 2)) (j : Fin (n + 3))
    (i' : Fin (n + 3)) (j' : Fin (n + 2))
    (hij : i.1 < j.1) (hi : i'.1 = i.1) (hj : j'.1 + 1 = j.1) :
    faceTuple i (faceTuple j a) = faceTuple j' (faceTuple i' a) := by
  funext ⟨m, hm⟩
  rcases Nat.lt_or_ge j.1 (n + 2) with hjn | hjn
  · -- all regular
    rw [w25b_face_reg _ i (by omega), w25b_face_reg _ j' (by omega)]
    split_ifs <;> simp only [w25b_face_reg _ j (show j.1 ≤ n + 1 by omega),
      w25b_face_reg _ i' (show i'.1 ≤ n + 1 by omega)] <;> split_ifs <;>
      (try simp only [mul_assoc]) <;> first
      | contradiction
      | omega
      | (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)
      | (congr 1 <;> (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega))
      | (congr 1 <;> first
        | (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)
        | (congr 1 <;> (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)))
  · rw [w25b_face_cyc _ j' (by omega)]
    rcases Nat.lt_or_ge i.1 (n + 1) with hin | hin
    · rw [w25b_face_reg _ i (by omega)]
      split_ifs <;> (try simp only [w25b_face_cyc _ j (show j.1 = n + 1 + 1 by omega),
        w25b_face_reg _ i' (show i'.1 ≤ n + 1 by omega)]) <;> split_ifs <;> (try simp only [mul_assoc]) <;> first
      | contradiction
      | omega
      | (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)
      | (congr 1 <;> (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega))
      | (congr 1 <;> first
        | (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)
        | (congr 1 <;> (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)))
    · rw [w25b_face_cyc _ i (by omega)]
      split_ifs <;> (try simp only [w25b_face_cyc _ j (show j.1 = n + 1 + 1 by omega),
        w25b_face_reg _ i' (show i'.1 ≤ n + 1 by omega)]) <;> split_ifs <;> (try simp only [mul_assoc]) <;> first
      | contradiction
      | omega
      | (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)
      | (congr 1 <;> (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega))
      | (congr 1 <;> first
        | (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)
        | (congr 1 <;> (apply congrArg a; apply Fin.ext; simp only [Fin.val_mk]; omega)))

def w25bσ (n : ℕ) (p : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
  if h : p.2.1 < p.1.1 then (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
  else (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)

theorem w25bσ_pos (n : ℕ) (p : Fin (n + 3) × Fin (n + 2)) (h : p.2.1 < p.1.1) :
    w25bσ n p = (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩) := dif_pos h

theorem w25bσ_neg (n : ℕ) (p : Fin (n + 3) × Fin (n + 2)) (h : ¬ p.2.1 < p.1.1) :
    w25bσ n p = (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩) := dif_neg h

theorem w25b_p3iv {n : ℕ} (f : Cochain k A n) (a : Fin (n + 3) → A) :
    hochCoboundary (hochCoboundary f) a = 0 := by
  simp only [hochCoboundary, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (w25bσ n) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases h : i < j
    · simp only [w25bσ, h, dite_true]
      rw [w25b_S a ⟨i, hi⟩ ⟨j, hj⟩ ⟨i, by omega⟩ ⟨j - 1, by omega⟩ h rfl (by simp; omega)]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, signPow, pow_succ]
      ring
    · simp only [w25bσ, h, dite_false]
      rw [w25b_S a ⟨j, by omega⟩ ⟨i + 1, by omega⟩ ⟨j, hj⟩ ⟨i, hi⟩ (by simp; omega) rfl rfl]
      simp only [signPow, pow_succ]
      ring
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _ heq
    by_cases h : i < j
    · rw [w25bσ_pos n _ h] at heq
      have e1 := congrArg (fun q => q.1.1) heq
      simp only at e1
      omega
    · rw [w25bσ_neg n _ h] at heq
      have e1 := congrArg (fun q => q.1.1) heq
      have e2 := congrArg (fun q => q.2.1) heq
      simp only at e1 e2
      omega
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases h : i < j
    · rw [w25bσ_pos n (⟨j, hj⟩, ⟨i, hi⟩) h, w25bσ_neg n (⟨i, by omega⟩, ⟨j - 1, by omega⟩) (by simp; omega)]
      ext <;> simp <;> omega
    · rw [w25bσ_neg n (⟨j, hj⟩, ⟨i, hi⟩) h, w25bσ_pos n (⟨i + 1, by omega⟩, ⟨j, by omega⟩) (by simp; omega)]
      ext <;> simp <;> omega

theorem w25b_p3v {n : ℕ} (f : Cochain k A (n + 2)) (a : Fin (n + 1) → A) :
    connesB (connesB f) a = 0 := by
  have h : (fun x => connesB f x - cycOp (connesB f) x) = fun _ => 0 := by
    funext x; exact w25b_p3ii_a _ x
  show normOp (extraDeg (fun x => connesB f x - cycOp (connesB f) x)) a = 0
  rw [h]
  simp [normOp, w25b_pow, extraDeg]

theorem w25b_normOp_add {n : ℕ} (g h : Cochain k A n) (a : Fin (n + 1) → A) :
    normOp g a + normOp h a = normOp (fun x => g x + h x) a := by
  simp only [normOp, w25b_pow, ← Finset.sum_add_distrib, mul_add]

theorem w25b_p3vi {n : ℕ} (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A) :
    hochCoboundary (connesB f) a + connesB (hochCoboundary f) a = 0 := by
  have h1 : hochCoboundary (connesB f) a =
      normOp (barCoboundary (extraDeg (fun x => f x - cycOp f x))) a :=
    w25b_p3iii_b _ a
  have h2 : (fun x => hochCoboundary f x - cycOp (hochCoboundary f) x) =
      barCoboundary (fun x => f x - cycOp f x) := by
    funext x; exact w25b_p3iii_a f x
  have h3 : connesB (hochCoboundary f) a =
      normOp (extraDeg (barCoboundary (fun x => f x - cycOp f x))) a := by
    show normOp (extraDeg (fun x => hochCoboundary f x - cycOp (hochCoboundary f) x)) a = _
    rw [h2]
  have h4 : (fun x => barCoboundary (extraDeg (fun x => f x - cycOp f x)) x +
      extraDeg (barCoboundary (fun x => f x - cycOp f x)) x) = fun x => f x - cycOp f x := by
    funext x; exact w25b_p3i _ x
  rw [h1, h3, w25b_normOp_add, h4]
  exact w25b_p3ii_b f a

end P3

theorem OMA.solution : type_of% @OMA.S_mo_251944.main := by
  refine ⟨fun k _ _ => w25b_part1 k, fun k _ => w25b_part2 k, ?_⟩
  intro k A _ _ n
  exact ⟨w25b_p3i, fun f a => ⟨w25b_p3ii_a f a, w25b_p3ii_b f a⟩,
    fun f a => ⟨w25b_p3iii_a f a, w25b_p3iii_b f a⟩, w25b_p3iv, w25b_p3v, w25b_p3vi⟩
