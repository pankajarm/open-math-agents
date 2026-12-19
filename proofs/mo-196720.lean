import OMAStatements.S_mo_196720
import Mathlib
-- Credit: @pankajarm

namespace OMA.X196720
open OMA.S_mo_196720 hiding RingHom

def W {R : Type} (_CR : CommRingData R) : Type := R

def up {R : Type} (CR : CommRingData R) (x : R) : W CR := x

theorem cr_add_zero {R : Type} (CR : CommRingData R) (a : R) : CR.add a CR.zero = a :=
  (CR.add_comm a CR.zero).trans (CR.zero_add a)

theorem cr_idem {R : Type} (CR : CommRingData R) (m : R) (h1 : m = CR.add m m) : m = CR.zero :=
  calc m = CR.add CR.zero m := (CR.zero_add _).symm
    _ = CR.add (CR.add (CR.neg m) m) m := by rw [CR.add_left_neg]
    _ = CR.add (CR.neg m) (CR.add m m) := CR.add_assoc _ _ _
    _ = CR.add (CR.neg m) m := by rw [← h1]
    _ = CR.zero := CR.add_left_neg _

theorem cr_mul_zero {R : Type} (CR : CommRingData R) (a : R) : CR.mul a CR.zero = CR.zero := by
  apply cr_idem
  rw [← CR.left_distrib, CR.zero_add]

theorem cr_rd {R : Type} (CR : CommRingData R) (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

instance instZ {R : Type} (CR : CommRingData R) : Zero (W CR) := ⟨CR.zero⟩
instance instO {R : Type} (CR : CommRingData R) : One (W CR) := ⟨CR.one⟩
instance instA {R : Type} (CR : CommRingData R) : Add (W CR) := ⟨CR.add⟩
instance instN {R : Type} (CR : CommRingData R) : Neg (W CR) := ⟨CR.neg⟩
instance instM {R : Type} (CR : CommRingData R) : Mul (W CR) := ⟨CR.mul⟩
instance instS {R : Type} (CR : CommRingData R) : Sub (W CR) := ⟨fun a b => CR.add a (CR.neg b)⟩

instance instCR {R : Type} (CR : CommRingData R) : CommRing (W CR) where
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := CR.add_assoc
  zero_add := CR.zero_add
  add_zero := cr_add_zero CR
  add_comm := CR.add_comm
  neg_add_cancel := CR.add_left_neg
  mul_assoc := CR.mul_assoc
  one_mul := CR.one_mul
  mul_one := fun a => (CR.mul_comm a CR.one).trans (CR.one_mul a)
  left_distrib := CR.left_distrib
  right_distrib := cr_rd CR
  zero_mul := fun a => (CR.mul_comm CR.zero a).trans (cr_mul_zero CR a)
  mul_zero := cr_mul_zero CR
  mul_comm := CR.mul_comm

theorem up_add {R : Type} (CR : CommRingData R) (a b : R) : up CR (CR.add a b) = up CR a + up CR b := rfl
theorem up_mul {R : Type} (CR : CommRingData R) (a b : R) : up CR (CR.mul a b) = up CR a * up CR b := rfl
theorem up_neg {R : Type} (CR : CommRingData R) (a : R) : up CR (CR.neg a) = - up CR a := rfl
theorem up_zero {R : Type} (CR : CommRingData R) : up CR CR.zero = 0 := rfl
theorem up_one {R : Type} (CR : CommRingData R) : up CR CR.one = 1 := rfl
theorem up_inj {R : Type} (CR : CommRingData R) (a b : R) (h : up CR a = up CR b) : a = b := h

theorem nmul_eq {R : Type} (CR : CommRingData R) (x : R) :
    ∀ n : ℕ, up CR (ringNMul CR n x) = n • up CR x
  | 0 => by rw [zero_smul]; rfl
  | k+1 => by rw [succ_nsmul, ← nmul_eq CR x k]; rfl

theorem zmul_eq {R : Type} (CR : CommRingData R) (x : R) :
    ∀ c : ℤ, up CR (ringZMul CR c x) = c • up CR x
  | Int.ofNat n => by
      show up CR (ringNMul CR n x) = _
      rw [nmul_eq, Int.ofNat_eq_natCast, natCast_zsmul]
  | Int.negSucc k => by
      show up CR (CR.neg (ringNMul CR (k+1) x)) = _
      rw [negSucc_zsmul, up_neg, nmul_eq]

def toRH {R1 R2 : Type} {CR1 : CommRingData R1} {CR2 : CommRingData R2}
    (φ : OMA.S_mo_196720.RingHom CR1 CR2) : W CR1 →+* W CR2 where
  toFun := φ.toFun
  map_one' := φ.map_one
  map_mul' := φ.map_mul
  map_zero' := φ.map_zero
  map_add' := φ.map_add

theorem toRH_up {R1 R2 : Type} {CR1 : CommRingData R1} {CR2 : CommRingData R2}
    (φ : OMA.S_mo_196720.RingHom CR1 CR2) (x : R1) : toRH φ (up CR1 x) = up CR2 (φ.toFun x) := rfl

def ev (q : PrimePower) : W pcfRing →+* ℤ where
  toFun := fun f => (f : PCF) q
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem ev_up (q : PrimePower) (f : PCF) : ev q (up pcfRing f) = f q := rfl

open Polynomial

noncomputable def toPoly : IntPoly → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * toPoly cs

theorem toPoly_coeff : ∀ (P : IntPoly) (i : ℕ), (toPoly P).coeff i = polyCoeff P i
  | [], i => by simp [toPoly, polyCoeff]
  | c :: cs, 0 => by simp [toPoly, polyCoeff]
  | c :: cs, i+1 => by
      simp only [toPoly, coeff_add, coeff_C, coeff_X_mul, polyCoeff, toPoly_coeff cs i]
      simp

theorem polyEq_iff (P Q : IntPoly) : PolyEq P Q ↔ toPoly P = toPoly Q := by
  rw [Polynomial.ext_iff]
  simp only [toPoly_coeff, PolyEq]

theorem polyEval_eq : ∀ (P : IntPoly) (x : ℤ), polyEval P x = (toPoly P).eval x
  | [], x => by simp [toPoly, polyEval]
  | c :: cs, x => by simp [toPoly, polyEval, polyEval_eq cs x]

theorem per_eq {R : Type} (CR : CommRingData R) (L : R) :
    ∀ P : IntPoly, up CR (polyEvalRing CR P L) = (toPoly P).eval₂ (Int.castRingHom (W CR)) (up CR L)
  | [] => by simp [toPoly]; rfl
  | c :: cs => by
      show up CR (CR.add (ringZMul CR c CR.one) (CR.mul L (polyEvalRing CR cs L))) = _
      rw [up_add, up_mul, zmul_eq, per_eq CR L cs, up_one]
      simp only [toPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, eq_intCast, zsmul_eq_mul, mul_one]
      rw [← Polynomial.C_eq_intCast, Polynomial.eval₂_C, eq_intCast, Int.cast_id]

theorem chi_per {R : Type} (CR : CommRingData R) (χ : OMA.S_mo_196720.RingHom CR pcfRing) (L : R)
    (P : IntPoly) (q : PrimePower) :
    χ.toFun (polyEvalRing CR P L) q = polyEval P (χ.toFun L q) := by
  have h := congrArg ((ev q).comp (toRH χ)) (per_eq CR L P)
  rw [Polynomial.hom_eval₂] at h
  have e : ((ev q).comp (toRH χ)).comp (Int.castRingHom (W CR)) = RingHom.id ℤ := RingHom.ext_int _ _
  rw [e, RingHom.comp_apply, RingHom.comp_apply, toRH_up, toRH_up, ev_up, ev_up] at h
  rw [h, polyEval_eq]
  rfl

theorem per_congr {R : Type} (CR : CommRingData R) (L : R) (P Q : IntPoly) (h : toPoly P = toPoly Q) :
    polyEvalRing CR P L = polyEvalRing CR Q L := by
  apply up_inj CR
  rw [per_eq, per_eq, h]

theorem prime2 : IsPrimeNat 2 := ⟨le_refl 2, fun d h1 h2 => by omega⟩
theorem prime3 : IsPrimeNat 3 := ⟨by norm_num, fun d h1 h2 => by
  have : d = 2 := by omega
  subst this; norm_num⟩

def pp2 (r : ℕ) : PrimePower := ⟨2, r+1, prime2, by omega⟩
def pp3 : PrimePower := ⟨3, 1, prime3, le_refl 1⟩

theorem pp2_val (r : ℕ) : Int.ofNat (pp2 r).val = (2:ℤ) ^ (r+1) := by
  simp [pp2, PrimePower.val]

theorem zero_of_roots (p : ℤ[X]) (h : ∀ r : ℕ, p.eval ((2:ℤ) ^ (r+1)) = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := Set.range (fun r : ℕ => (2:ℤ) ^ (r+1)))
  · rintro _ ⟨r, rfl⟩; exact h r
  · apply Set.infinite_range_of_injective
    intro a b hab
    have := pow_right_injective₀ (by norm_num : (0:ℤ) < 2) (by norm_num) hab
    omega

theorem pillar2 : Pillar2TatePolynomialInjectivityAndArtinBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [polyEq_iff]
    apply zero_of_roots
    intro r
    have := hP (pp2 r)
    rw [polyEval_eq, pp2_val] at this
    simpa [toPoly] using this
  · intro R CR χ L hL P Q
    have key : χ.toFun (polyEvalRing CR P L) = χ.toFun (polyEvalRing CR Q L) ↔ PolyEq P Q := by
      constructor
      · intro h
        rw [polyEq_iff, ← sub_eq_zero]
        apply zero_of_roots
        intro r
        have := congrFun h (pp2 r)
        rw [chi_per, chi_per, hL, pp2_val, polyEval_eq, polyEval_eq] at this
        simp [this]
      · intro h
        rw [polyEq_iff] at h
        rw [per_congr CR L P Q h]
    refine ⟨key, ?_⟩
    constructor
    · intro h; exact key.1 (by rw [h])
    · intro h
      rw [polyEq_iff] at h
      exact per_congr CR L P Q h
  · rintro ⟨P, hP⟩
    have h1 : toPoly P - 1 = 0 := by
      apply zero_of_roots
      intro r
      have := hP (pp2 r)
      rw [polyEval_eq, pp2_val] at this
      have g : gaussPtCount (pp2 r) = 1 := by
        simp [gaussPtCount, pp2, PrimePower.val, Nat.pow_succ]
      simp [this, g]
    have := hP pp3
    rw [polyEval_eq, sub_eq_zero.mp h1] at this
    simp [gaussPtCount, pp3, PrimePower.val] at this

theorem nonneg_eval : ∀ (P : IntPoly), (∀ i, 0 ≤ polyCoeff P i) → ∀ x : ℤ, 0 ≤ x → 0 ≤ polyEval P x
  | [], _, x, _ => by simp [polyEval]
  | c :: cs, h, x, hx => by
      have h0 := h 0
      have h1 := nonneg_eval cs (fun i => h (i+1)) x hx
      simp only [polyCoeff] at h0
      simp only [polyEval]
      positivity

theorem pos_eval : ∀ (P : IntPoly), (∀ i, 0 ≤ polyCoeff P i) → (∃ i, 0 < polyCoeff P i) →
    ∀ x : ℤ, 0 < x → 0 < polyEval P x
  | [], _, ⟨i, hi⟩, x, _ => by simp [polyCoeff] at hi
  | c :: cs, h, ⟨i, hi⟩, x, hx => by
      have h0 := h 0
      have h1 := nonneg_eval cs (fun i => h (i+1)) x hx.le
      simp only [polyCoeff] at h0
      simp only [polyEval]
      cases i with
      | zero =>
        simp only [polyCoeff] at hi
        positivity
      | succ j =>
        have h2 := pos_eval cs (fun i => h (i+1)) ⟨j, hi⟩ x hx
        have : 0 < x * polyEval cs x := mul_pos hx h2
        omega

theorem pow_eq' {R : Type} (CR : CommRingData R) (x : R) :
    ∀ n : ℕ, up CR (ringPow CR x n) = (up CR x) ^ n
  | 0 => by rw [pow_zero]; rfl
  | k+1 => by
      rw [pow_succ']
      show up CR (CR.mul x (ringPow CR x k)) = _
      rw [up_mul, pow_eq' CR x k]

theorem pp_pos (q : PrimePower) : (0:ℤ) < Int.ofNat q.val := by
  have := q.p_prime.1
  simp only [PrimePower.val, Int.ofNat_eq_natCast]
  positivity

theorem proj_ge {R : Type} (CR : CommRingData R) (L : R) (ψ : W CR →+* ℤ) (hq : 0 < ψ (up CR L)) :
    ∀ n : ℕ, 1 ≤ ψ (up CR (projClass CR L n))
  | 0 => by
      show 1 ≤ ψ (up CR CR.one)
      rw [up_one, map_one]
  | n+1 => by
      show 1 ≤ ψ (up CR (CR.add (projClass CR L n) (ringPow CR L (n+1))))
      rw [up_add, map_add, pow_eq', map_pow]
      have := proj_ge CR L ψ hq n
      have : 0 ≤ ψ (up CR L) ^ (n+1) := by positivity
      omega

theorem pillar3 : Pillar3KernelNilradicalAndLefschetzTorsion := by
  intro R CR χ L hL
  have ψdef : ∀ (q : PrimePower) (y : R), ((ev q).comp (toRH χ)) (up CR y) = χ.toFun y q :=
    fun _ _ => rfl
  have hLq : ∀ q, ((ev q).comp (toRH χ)) (up CR L) = Int.ofNat q.val := fun q => (hL q)
  have hz : ∀ q, ((ev q).comp (toRH χ)) (up CR CR.zero) = 0 := fun q => map_zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α n h
    funext q
    have := congrArg ((ev q).comp (toRH χ)) (pow_eq' CR α n)
    rw [h, map_pow, hz] at this
    simp only [ψdef] at this
    show _ = (0:ℤ)
    exact eq_zero_of_pow_eq_zero this.symm
  · intro α n h
    funext q
    have := congrArg ((ev q).comp (toRH χ)) (congrArg (up CR) h)
    rw [up_mul, map_mul, pow_eq', map_pow, hLq, hz] at this
    simp only [ψdef] at this
    show _ = (0:ℤ)
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (eq_zero_of_pow_eq_zero h1) (pp_pos q).ne'
    · exact h1
  · intro α n h
    funext q
    have := congrArg ((ev q).comp (toRH χ)) (congrArg (up CR) h)
    rw [up_mul, map_mul, hz] at this
    have hp := proj_ge CR L ((ev q).comp (toRH χ)) (by rw [hLq]; exact pp_pos q) n
    simp only [ψdef] at this hp
    show _ = (0:ℤ)
    rcases mul_eq_zero.mp this with h1 | h1
    · omega
    · exact h1
  · intro P α hP h
    funext q
    have := congrArg ((ev q).comp (toRH χ)) (congrArg (up CR) h)
    rw [up_mul, map_mul, hz] at this
    simp only [ψdef] at this
    rw [chi_per, hL] at this
    have hp := pos_eval P hP.1 hP.2 _ (pp_pos q)
    show _ = (0:ℤ)
    rcases mul_eq_zero.mp this with h1 | h1
    · omega
    · exact h1

section K0part

def pm (C : CutPasteCategory) (a b : Int × C.Obj) : Int × C.Obj := (a.1 * b.1, C.prod a.2 b.2)
def lmul (C : CutPasteCategory) (l r : List (Int × C.Obj)) : List (Int × C.Obj) :=
  l.flatMap (fun a => r.map (pm C a))
def lneg (C : CutPasteCategory) (l : List (Int × C.Obj)) : List (Int × C.Obj) :=
  l.map (fun a => (-a.1, a.2))

variable {C : CutPasteCategory}

theorem rel_perm {l₁ l₂ : List (Int × C.Obj)} (h : l₁.Perm l₂) : K0Rel C l₁ l₂ := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact K0Rel.append_cong (l₁ := [x]) (l₂ := [x]) (.refl _) ih
  | swap x y l => exact .swap _ _ l
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem rel_cons (a : Int × C.Obj) {l₁ l₂ : List (Int × C.Obj)} (h : K0Rel C l₁ l₂) :
    K0Rel C (a :: l₁) (a :: l₂) :=
  K0Rel.append_cong (l₁ := [a]) (l₂ := [a]) (.refl _) h

theorem neg_resp {l₁ l₂ : List (Int × C.Obj)} (h : K0Rel C l₁ l₂) :
    K0Rel C (lneg C l₁) (lneg C l₂) := by
  induction h with
  | refl l => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | append_cong _ _ ih1 ih2 =>
      simp only [lneg, List.map_append] at *
      exact .append_cong ih1 ih2
  | swap a b l => exact .swap _ _ _
  | coeff_add c₁ c₂ X l =>
      simp only [lneg, List.map_cons]
      rw [neg_add]; exact .coeff_add _ _ _ _
  | coeff_zero X l =>
      simp only [lneg, List.map_cons]
      rw [neg_zero]; exact .coeff_zero _ _
  | empty_zero c l => exact .empty_zero _ _
  | scissor c h l => exact .scissor _ h _

theorem pm_comm (a b : Int × C.Obj) : pm C a b = pm C b a :=
  Prod.ext (mul_comm _ _) (C.prod_comm _ _)

theorem pm_assoc (a b c : Int × C.Obj) : pm C (pm C a b) c = pm C a (pm C b c) :=
  Prod.ext (mul_assoc _ _ _) (C.prod_assoc _ _ _)

theorem perm_aux {α β : Type} (f : α → β) (g : α → List β) :
    ∀ r : List α, (r.map f ++ r.flatMap g).Perm (r.flatMap (fun b => f b :: g b))
  | [] => by simp
  | b :: r => by
      simp only [List.map_cons, List.flatMap_cons, List.cons_append]
      apply List.Perm.cons
      exact (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ (perm_aux f g r))

theorem lmul_cons (a : Int × C.Obj) (l r : List (Int × C.Obj)) :
    lmul C (a :: l) r = r.map (pm C a) ++ lmul C l r := by simp [lmul]

theorem lmul_nil (r : List (Int × C.Obj)) : lmul C [] r = [] := by simp [lmul]

theorem lmul_append (l₁ l₂ r : List (Int × C.Obj)) :
    lmul C (l₁ ++ l₂) r = lmul C l₁ r ++ lmul C l₂ r := by simp [lmul, List.flatMap_append]

theorem lmul_comm_perm : ∀ l r : List (Int × C.Obj), (lmul C l r).Perm (lmul C r l)
  | [], r => by simp [lmul]
  | a :: l, r => by
      rw [lmul_cons]
      refine (List.Perm.append_left _ (lmul_comm_perm l r)).trans ?_
      have e : r.map (pm C a) = r.map (fun b => pm C b a) :=
        List.map_congr_left (fun b _ => pm_comm a b)
      rw [e]
      have e2 : lmul C r (a :: l) = r.flatMap (fun b => pm C b a :: l.map (pm C b)) := by
        simp [lmul]
      rw [e2]
      exact perm_aux _ _ r

theorem addA (c₁ c₂ : Int) (X : C.Obj) : ∀ (r t : List (Int × C.Obj)),
    K0Rel C (r.map (pm C (c₁, X)) ++ (r.map (pm C (c₂, X)) ++ t)) (r.map (pm C (c₁ + c₂, X)) ++ t)
  | [], t => by simpa using K0Rel.refl t
  | b :: r, t => by
      simp only [List.map_cons, List.cons_append]
      refine K0Rel.trans (rel_perm (List.Perm.cons _ List.perm_middle)) ?_
      have e : pm C ((c₁ + c₂), X) b = (c₁ * b.1 + c₂ * b.1, C.prod X b.2) := by simp [pm, add_mul]
      rw [e]
      exact K0Rel.trans (K0Rel.coeff_add (c₁ * b.1) (c₂ * b.1) (C.prod X b.2) _) (rel_cons _ (addA c₁ c₂ X r t))

theorem zeroA (X : C.Obj) : ∀ (r t : List (Int × C.Obj)),
    K0Rel C (r.map (pm C (0, X)) ++ t) t
  | [], t => by simpa using K0Rel.refl t
  | b :: r, t => by
      simp only [List.map_cons, List.cons_append]
      have e : pm C (0, X) b = (0, C.prod X b.2) := by simp [pm]
      rw [e]
      exact K0Rel.trans (K0Rel.coeff_zero _ _) (zeroA X r t)

theorem emptyA (c : Int) : ∀ (r t : List (Int × C.Obj)),
    K0Rel C (r.map (pm C (c, C.empty)) ++ t) t
  | [], t => by simpa using K0Rel.refl t
  | b :: r, t => by
      simp only [List.map_cons, List.cons_append]
      have e : pm C (c, C.empty) b = (c * b.1, C.empty) := by simp [pm, C.empty_prod]
      rw [e]
      exact K0Rel.trans (K0Rel.empty_zero _ _) (emptyA c r t)

theorem scisA (c : Int) {X Z U : C.Obj} (h : C.CutRel X Z U) : ∀ (r t : List (Int × C.Obj)),
    K0Rel C (r.map (pm C (c, X)) ++ t) (r.map (pm C (c, Z)) ++ (r.map (pm C (c, U)) ++ t))
  | [], t => by simpa using K0Rel.refl t
  | b :: r, t => by
      simp only [List.map_cons, List.cons_append]
      refine K0Rel.trans (K0Rel.scissor (c * b.1) (C.cut_prod_left X Z U b.2 h) _) ?_
      refine K0Rel.trans (rel_cons _ (rel_cons _ (scisA c h r t))) ?_
      exact rel_perm (List.Perm.cons _ List.perm_middle.symm)

theorem mul_resp_left {l₁ l₂ : List (Int × C.Obj)} (h : K0Rel C l₁ l₂) (r : List (Int × C.Obj)) :
    K0Rel C (lmul C l₁ r) (lmul C l₂ r) := by
  induction h with
  | refl l => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | append_cong _ _ ih1 ih2 =>
      rw [lmul_append, lmul_append]
      exact .append_cong ih1 ih2
  | swap a b l =>
      rw [lmul_cons, lmul_cons, lmul_cons, lmul_cons]
      exact rel_perm (List.perm_append_comm_assoc _ _ _)
  | coeff_add c₁ c₂ X l =>
      rw [lmul_cons, lmul_cons, lmul_cons]
      exact addA c₁ c₂ X r _
  | coeff_zero X l =>
      rw [lmul_cons]
      exact zeroA X r _
  | empty_zero c l =>
      rw [lmul_cons]
      exact emptyA c r _
  | scissor c h l =>
      rw [lmul_cons, lmul_cons, lmul_cons]
      exact scisA c h r _

theorem mul_resp_right {r₁ r₂ : List (Int × C.Obj)} (h : K0Rel C r₁ r₂) (l : List (Int × C.Obj)) :
    K0Rel C (lmul C l r₁) (lmul C l r₂) :=
  (rel_perm (lmul_comm_perm l r₁)).trans ((mul_resp_left h l).trans (rel_perm (lmul_comm_perm r₂ l)))

theorem lneg_cancel : ∀ l : List (Int × C.Obj), K0Rel C (lneg C l ++ l) []
  | [] => .refl _
  | a :: l => by
      simp only [lneg, List.map_cons, List.cons_append]
      refine K0Rel.trans (rel_perm (List.Perm.cons _ List.perm_middle)) ?_
      refine K0Rel.trans (K0Rel.coeff_add _ _ _ _) ?_
      rw [neg_add_cancel]
      exact K0Rel.trans (K0Rel.coeff_zero _ _) (lneg_cancel l)

theorem map_pm_lmul (x : Int × C.Obj) : ∀ b c : List (Int × C.Obj),
    lmul C (b.map (pm C x)) c = (lmul C b c).map (pm C x)
  | [], c => by simp [lmul]
  | y :: b, c => by
      rw [List.map_cons, lmul_cons, lmul_cons, map_pm_lmul x b c, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z _
      exact pm_assoc x y z

theorem lmul_assoc : ∀ a b c : List (Int × C.Obj), lmul C (lmul C a b) c = lmul C a (lmul C b c)
  | [], b, c => by simp [lmul]
  | x :: a, b, c => by
      rw [lmul_cons, lmul_append, lmul_assoc a b c, lmul_cons, map_pm_lmul]

theorem lmul_one (l : List (Int × C.Obj)) : lmul C [(1, C.pt)] l = l := by
  have e : pm C (1, C.pt) = id := funext fun b => Prod.ext (one_mul _) (C.pt_prod _)
  simp [lmul, e]

variable (C) in
def qadd : K0 C → K0 C → K0 C :=
  Quot.map₂ (fun l r => l ++ r) (fun l _ _ h => K0Rel.append_cong (.refl l) h)
    (fun _ _ r h => K0Rel.append_cong h (.refl r))

variable (C) in
def qneg : K0 C → K0 C := Quot.map (lneg C) (fun _ _ h => neg_resp h)

variable (C) in
def qmul : K0 C → K0 C → K0 C :=
  Quot.map₂ (lmul C) (fun l _ _ h => mul_resp_right h l) (fun _ _ r h => mul_resp_left h r)

variable (C) in
def k0CR : CommRingData (K0 C) where
  zero := Quot.mk _ []
  one := k0Class C.pt
  add := qadd C
  neg := qneg C
  mul := qmul C
  add_assoc := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk _) (List.append_assoc _ _ _)
  add_comm := by
    intro a b
    induction a using Quot.ind; induction b using Quot.ind
    exact Quot.sound (rel_perm List.perm_append_comm)
  zero_add := by
    intro a
    induction a using Quot.ind
    rfl
  add_left_neg := by
    intro a
    induction a using Quot.ind
    exact Quot.sound (lneg_cancel _)
  mul_assoc := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk _) (lmul_assoc _ _ _)
  mul_comm := by
    intro a b
    induction a using Quot.ind; induction b using Quot.ind
    exact Quot.sound (rel_perm (lmul_comm_perm _ _))
  one_mul := by
    intro a
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (lmul_one _)
  left_distrib := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    rename_i a b c
    apply Quot.sound
    apply rel_perm
    refine (lmul_comm_perm a (b ++ c)).trans ?_
    rw [lmul_append]
    exact (lmul_comm_perm b a).append (lmul_comm_perm c a)

end K0part

section Univ

variable {C : CutPasteCategory} {R : Type} (CRR : CommRingData R) (inv : C.Obj → R)

def evalL (l : List (Int × C.Obj)) : W CRR :=
  (l.map (fun a => ((a.1 : ℤ) : W CRR) * up CRR (inv a.2))).sum

theorem evalL_nil : evalL CRR inv [] = 0 := by simp [evalL]

theorem evalL_cons (a : Int × C.Obj) (l : List (Int × C.Obj)) :
    evalL CRR inv (a :: l) = ((a.1 : ℤ) : W CRR) * up CRR (inv a.2) + evalL CRR inv l := by
  simp [evalL]

theorem evalL_append (l r : List (Int × C.Obj)) :
    evalL CRR inv (l ++ r) = evalL CRR inv l + evalL CRR inv r := by
  simp [evalL, List.sum_append]

variable {CRR inv}

theorem eval_resp (h0 : inv C.empty = CRR.zero)
    (hc : ∀ X Z U, C.CutRel X Z U → inv X = CRR.add (inv Z) (inv U))
    {l₁ l₂ : List (Int × C.Obj)} (h : K0Rel C l₁ l₂) : evalL CRR inv l₁ = evalL CRR inv l₂ := by
  induction h with
  | refl l => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_cong _ _ ih1 ih2 => rw [evalL_append, evalL_append, ih1, ih2]
  | swap a b l => rw [evalL_cons, evalL_cons, evalL_cons, evalL_cons]; ring
  | coeff_add c₁ c₂ X l => rw [evalL_cons, evalL_cons, evalL_cons]; push_cast; ring
  | coeff_zero X l => rw [evalL_cons]; simp
  | empty_zero c l =>
      rw [evalL_cons]
      have e : up CRR (inv C.empty) = 0 := congrArg (up CRR) h0
      simp only [e, mul_zero, zero_add]
  | scissor c h l =>
      rw [evalL_cons, evalL_cons, evalL_cons]
      have e : up CRR (inv _) = up CRR (inv _) + up CRR (inv _) := congrArg (up CRR) (hc _ _ _ h)
      simp only at e ⊢
      rw [e]; ring

theorem eval_map_pm (hm : ∀ X Y, inv (C.prod X Y) = CRR.mul (inv X) (inv Y))
    (a : Int × C.Obj) : ∀ r : List (Int × C.Obj),
    evalL CRR inv (r.map (pm C a)) = (((a.1 : ℤ) : W CRR) * up CRR (inv a.2)) * evalL CRR inv r
  | [] => by simp [evalL]
  | b :: r => by
      rw [List.map_cons, evalL_cons, evalL_cons, eval_map_pm hm a r]
      have e : up CRR (inv (pm C a b).2) = up CRR (inv a.2) * up CRR (inv b.2) :=
        congrArg (up CRR) (hm _ _)
      rw [e]
      simp only [pm]
      push_cast; ring

theorem eval_mul (hm : ∀ X Y, inv (C.prod X Y) = CRR.mul (inv X) (inv Y)) :
    ∀ l r : List (Int × C.Obj), evalL CRR inv (lmul C l r) = evalL CRR inv l * evalL CRR inv r
  | [], r => by rw [lmul_nil, evalL_nil, zero_mul]
  | a :: l, r => by
      rw [lmul_cons, evalL_append, eval_map_pm hm, eval_mul hm l r, evalL_cons]; ring

theorem single_eq (c : Int) (X : C.Obj) :
    up (k0CR C) (Quot.mk (K0Rel C) [(c, X)]) = c • up (k0CR C) (k0Class X) := by
  let g : ℤ →+ W (k0CR C) := AddMonoidHom.mk' (fun c => up (k0CR C) (Quot.mk (K0Rel C) [(c, X)]))
    (fun a b => Quot.sound (K0Rel.symm (K0Rel.coeff_add a b X [])))
  calc up (k0CR C) (Quot.mk (K0Rel C) [(c, X)]) = g (c • (1:ℤ)) := by rw [smul_eq_mul, mul_one]; rfl
    _ = c • g 1 := map_zsmul g c 1
    _ = _ := rfl

theorem phi_eq (φ : OMA.S_mo_196720.RingHom (k0CR C) CRR) (hφ : ∀ X, φ.toFun (k0Class X) = inv X) :
    ∀ l : List (Int × C.Obj), up CRR (φ.toFun (Quot.mk (K0Rel C) l)) = evalL CRR inv l
  | [] => by
      rw [evalL_nil]
      exact congrArg (up CRR) φ.map_zero
  | (c, X) :: l => by
      have e2 : up CRR (φ.toFun (Quot.mk (K0Rel C) ((c, X) :: l))) =
          up CRR (φ.toFun (Quot.mk (K0Rel C) [(c, X)])) + up CRR (φ.toFun (Quot.mk (K0Rel C) l)) :=
        congrArg (up CRR) (φ.map_add (Quot.mk (K0Rel C) [(c, X)] : K0 C) (Quot.mk (K0Rel C) l : K0 C))
      rw [e2, phi_eq φ hφ l, evalL_cons]
      congr 1
      let ψ : W (k0CR C) →+ W CRR := AddMonoidHom.mk' (fun x => up CRR (φ.toFun x)) φ.map_add
      have h1 : up CRR (φ.toFun (Quot.mk (K0Rel C) [(c, X)])) = ψ (up (k0CR C) (Quot.mk (K0Rel C) [(c, X)])) := rfl
      rw [h1, single_eq, map_zsmul, zsmul_eq_mul]
      congr 1
      exact congrArg (up CRR) (hφ X)

theorem univ (h0 : inv C.empty = CRR.zero) (h1 : inv C.pt = CRR.one)
    (hm : ∀ X Y, inv (C.prod X Y) = CRR.mul (inv X) (inv Y))
    (hc : ∀ X Z U, C.CutRel X Z U → inv X = CRR.add (inv Z) (inv U)) :
    (∃ φ : OMA.S_mo_196720.RingHom (k0CR C) CRR, ∀ X, φ.toFun (k0Class X) = inv X) ∧
    (∀ φ₁ φ₂ : OMA.S_mo_196720.RingHom (k0CR C) CRR,
      (∀ X, φ₁.toFun (k0Class X) = inv X) → (∀ X, φ₂.toFun (k0Class X) = inv X) →
      ∀ α : K0 C, φ₁.toFun α = φ₂.toFun α) := by
  refine ⟨?_, ?_⟩
  · let φ : OMA.S_mo_196720.RingHom (k0CR C) CRR :=
      { toFun := Quot.lift (fun l => (evalL CRR inv l : R)) (fun _ _ h => eval_resp h0 hc h)
        map_zero := evalL_nil CRR inv
        map_one := by
          show evalL CRR inv [(1, C.pt)] = (1 : W CRR)
          rw [evalL_cons, evalL_nil]
          have e : up CRR (inv C.pt) = 1 := congrArg (up CRR) h1
          simp only [e]
          simp
        map_add := by
          intro a b
          induction a using Quot.ind; induction b using Quot.ind
          exact evalL_append CRR inv _ _
        map_mul := by
          intro a b
          induction a using Quot.ind; induction b using Quot.ind
          exact eval_mul hm _ _ }
    refine ⟨φ, fun X => ?_⟩
    show evalL CRR inv [(1, X)] = up CRR (inv X)
    rw [evalL_cons, evalL_nil]
    simp
  · intro φ₁ φ₂ h₁ h₂ α
    induction α using Quot.ind
    rename_i l
    apply up_inj CRR
    rw [phi_eq φ₁ h₁, phi_eq φ₂ h₂]

end Univ

theorem pillar1 : Pillar1GrothendieckRingAndPointCounting := by
  intro C
  refine ⟨k0CR C, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact Quot.sound (K0Rel.symm (K0Rel.empty_zero 1 []))
  · intro X Y
    exact congrArg (Quot.mk _) (by simp [lmul, pm])
  · intro X Z U h
    exact Quot.sound (K0Rel.scissor 1 h [])
  · intro R CRR inv h0 h1 hm hc
    exact univ h0 h1 hm hc
  · exact (univ C.ptCount_empty C.ptCount_pt C.ptCount_prod C.ptCount_cut).1

theorem solve196720 : Pillar1GrothendieckRingAndPointCounting ∧
    Pillar2TatePolynomialInjectivityAndArtinBoundary ∧
    Pillar3KernelNilradicalAndLefschetzTorsion := ⟨pillar1, pillar2, pillar3⟩

end OMA.X196720

theorem OMA.solution : type_of% @OMA.S_mo_196720.main := OMA.X196720.solve196720
