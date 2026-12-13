import OMAStatements.S_mo_271192
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

namespace W24K
open OMA.S_mo_271192

/-! Part 1 -/

theorem sgn_swapK (a b : ℤ) : sgnProd (-b) (-a) = -sgnProd a b := by
  unfold sgnProd
  split_ifs <;> first | (exfalso; omega) | ring1

theorem sgn_negK (a b : ℤ) : sgnProd a b + sgnProd (-a) (-b) = 0 := by
  unfold sgnProd
  split_ifs <;> first | (exfalso; omega) | ring1

theorem part1K (n : ℕ) (B : Fin n → Fin n → ℤ) (k : Fin n) (hB : IsSkewSymm B) :
    IsSkewSymm (mutateMatrix B k) ∧ mutateMatrix (mutateMatrix B k) k = B := by
  constructor
  · intro i j
    unfold mutateMatrix
    by_cases h : i = k ∨ j = k
    · have h' : j = k ∨ i = k := h.symm
      rw [if_pos h, if_pos h', hB i j]
    · have h' : ¬ (j = k ∨ i = k) := fun h'' => h h''.symm
      rw [if_neg h, if_neg h', hB j i, hB j k, hB k i, sgn_swapK]
      ring
  · funext i j
    unfold mutateMatrix
    by_cases h : i = k ∨ j = k
    · simp only [h, if_true, neg_neg]
    · simp only [h, if_false, or_true, true_or, if_true]
      have := sgn_negK (B i k) (B k j)
      omega

/-! Part 5 -/

theorem stepK (b : ℕ) (hb : 2 ≤ b) (x y z : ℤ) (hx : 1 ≤ x) (hxy : x < y)
    (h : x * z = y ^ b + 1) : y < z := by
  have hy : 1 ≤ y := by omega
  have hyb : y ^ 2 ≤ y ^ b := pow_le_pow_right₀ hy hb
  have h1 : x * y < x * z := by nlinarith
  exact lt_of_mul_lt_mul_left h1 (by omega)

theorem part5K (b : ℕ) (v : ℤ → ℤ) (hb : 2 ≤ b) (h1 : v 1 = 1) (h2 : v 2 = 1)
    (hpos : ∀ m, 1 ≤ v m) (hrec : ∀ m : ℤ, v (m - 1) * v (m + 1) = (v m) ^ b + 1) :
    (∀ k : ℕ, v (Int.ofNat k + 2) < v (Int.ofNat k + 3) ∧ Int.ofNat k + 1 ≤ v (Int.ofNat k + 2)) ∧
    (∀ k : ℕ, v (1 - Int.ofNat k) < v (-(Int.ofNat k)) ∧ Int.ofNat k + 1 ≤ v (1 - Int.ofNat k)) ∧
    (∀ (m N : ℤ), v m = N → 1 - N ≤ m ∧ m ≤ N + 2) := by
  have up : ∀ k : ℕ, v ((k : ℤ) + 2) < v ((k : ℤ) + 3) ∧ (k : ℤ) + 1 ≤ v ((k : ℤ) + 2) := by
    intro k
    induction k with
    | zero =>
      have h := hrec 2
      norm_num at h
      rw [h1, h2] at h
      simp at h
      norm_num
      constructor
      · rw [h2]; omega
      · rw [h2]
    | succ k ih =>
      have h := hrec ((k : ℤ) + 3)
      have e1 : (k : ℤ) + 3 - 1 = (k : ℤ) + 2 := by ring
      have e2 : ((k + 1 : ℕ) : ℤ) + 2 = (k : ℤ) + 3 := by push_cast; ring
      have e3 : ((k + 1 : ℕ) : ℤ) + 3 = (k : ℤ) + 3 + 1 := by push_cast; ring
      rw [e1] at h
      rw [e2, e3]
      refine ⟨stepK b hb _ _ _ (hpos _) ih.1 h, ?_⟩
      push_cast
      have := ih.1
      have := ih.2
      omega
  have down : ∀ k : ℕ, v (1 - (k : ℤ)) < v (-(k : ℤ)) ∧ (k : ℤ) + 1 ≤ v (1 - (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      have h := hrec 1
      norm_num at h
      rw [h1, h2] at h
      simp at h
      norm_num
      constructor
      · rw [h1]; omega
      · rw [h1]
    | succ k ih =>
      have h := hrec (-(k : ℤ))
      have e1 : -(k : ℤ) + 1 = 1 - (k : ℤ) := by ring
      have e2 : 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
      have e3 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      rw [e1, mul_comm] at h
      rw [e2, e3]
      refine ⟨stepK b hb _ _ _ (hpos _) ih.1 h, ?_⟩
      push_cast
      have := ih.1
      have := ih.2
      omega
  refine ⟨fun k => up k, fun k => down k, ?_⟩
  intro m N hm
  have hN := hpos m
  rw [hm] at hN
  by_cases hm2 : 2 ≤ m
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k : ℤ) + 2 := ⟨(m - 2).toNat, by omega⟩
    have := (up k).2
    rw [← hk, hm] at this
    omega
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 1 - (k : ℤ) := ⟨(1 - m).toNat, by omega⟩
    have := (down k).2
    rw [← hk, hm] at this
    omega

/-! Part 2 -/

theorem coeffOf_consK (p : (ℤ × ℤ) × ℤ) (L : Laur2) (a b : ℤ) :
    coeffOf (p :: L) a b = if p.1 == (a, b) then p.2 + coeffOf L a b else coeffOf L a b := rfl

theorem coeffOf_zeroK (L : Laur2) (a b : ℤ) (h : ∀ p ∈ L, p.1 ≠ (a, b)) : coeffOf L a b = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [coeffOf_consK, if_neg (by simpa using h p (by simp)),
      ih (fun q hq => h q (by simp [hq]))]

theorem part2aK (L1 L2 : Laur2) : laurEqBool L1 L2 = true ↔ laurEq L1 L2 := by
  constructor
  · intro h a b
    unfold laurEqBool at h
    rw [List.all_eq_true] at h
    by_cases hab : ∃ p ∈ L1 ++ L2, p.1 = (a, b)
    · obtain ⟨p, hp, hpab⟩ := hab
      have := h p hp
      rw [hpab] at this
      simpa using this
    · push_neg at hab
      rw [coeffOf_zeroK L1 a b (fun p hp => hab p (by simp [hp])),
        coeffOf_zeroK L2 a b (fun p hp => hab p (by simp [hp]))]
  · intro h
    unfold laurEqBool
    rw [List.all_eq_true]
    intro p _
    simp [h p.1.1 p.1.2]

open AddMonoidAlgebra

noncomputable def toFK (L : Laur2) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  (L.map (fun p => single p.1 p.2)).sum

theorem toFK_cons (p : (ℤ × ℤ) × ℤ) (L : Laur2) : toFK (p :: L) = single p.1 p.2 + toFK L := by
  simp [toFK]

theorem toFK_append (L1 L2 : Laur2) : toFK (L1 ++ L2) = toFK L1 + toFK L2 := by
  simp [toFK]

theorem toFK_neg (L : Laur2) : toFK (laurNeg L) = -toFK L := by
  induction L with
  | nil => simp [toFK, laurNeg]
  | cons p L ih =>
    have : laurNeg (p :: L) = (p.1, -p.2) :: laurNeg L := rfl
    rw [this, toFK_cons, toFK_cons, ih, neg_add]
    show single p.1 (-p.2) + _ = _
    rw [AddMonoidAlgebra.single_neg]

theorem toFK_mul (L1 L2 : Laur2) : toFK (laurMul L1 L2) = toFK L1 * toFK L2 := by
  induction L1 with
  | nil => simp [toFK, laurMul]
  | cons p L ih =>
    have : laurMul (p :: L) L2 =
        L2.map (fun q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), p.2 * q.2)) ++ laurMul L L2 := rfl
    rw [this, toFK_append, ih, toFK_cons, add_mul]
    congr 1
    clear ih this
    induction L2 with
    | nil => simp [toFK]
    | cons q L2 ih2 =>
      rw [List.map_cons, toFK_cons, ih2, toFK_cons, mul_add, single_mul_single]
      rfl

theorem coeff_toFK (L : Laur2) (a b : ℤ) : coeffOf L a b = (toFK L).coeff (a, b) := by
  induction L with
  | nil => simp [toFK, coeffOf]
  | cons p L ih =>
    rw [coeffOf_consK, toFK_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← ih,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : p.1 = (a, b)
    · simp [h]
    · simp [h]

theorem laurEq_iffK (L1 L2 : Laur2) : laurEq L1 L2 ↔ toFK L1 = toFK L2 := by
  constructor
  · intro h
    apply AddMonoidAlgebra.coeff_injective
    ext x
    have := h x.1 x.2
    rw [coeff_toFK, coeff_toFK] at this
    exact this
  · intro h a b
    rw [coeff_toFK, coeff_toFK, h]

noncomputable def epsK : AddMonoidAlgebra ℤ (ℤ × ℤ) →ₐ[ℤ] ℤ := lift ℤ ℤ (ℤ × ℤ) 1

theorem eval11_epsK (L : Laur2) : eval11 L = epsK (toFK L) := by
  induction L with
  | nil => simp [toFK, eval11]
  | cons p L ih =>
    rw [toFK_cons, map_add, ← ih]
    simp [epsK, eval11]

theorem part2bK (L1 L2 : Laur2) (h : laurEq L1 L2) : eval11 L1 = eval11 L2 := by
  rw [eval11_epsK, eval11_epsK, (laurEq_iffK L1 L2).1 h]

theorem eval11_mulK (L1 L2 : Laur2) : eval11 (laurMul L1 L2) = eval11 L1 * eval11 L2 := by
  rw [eval11_epsK, eval11_epsK, eval11_epsK, toFK_mul, map_mul]

theorem eval11_addK (L1 L2 : Laur2) : eval11 (laurAdd L1 L2) = eval11 L1 + eval11 L2 := by
  rw [eval11_epsK, eval11_epsK, eval11_epsK, laurAdd, toFK_append, map_add]

theorem eval11_subK (L1 L2 : Laur2) : eval11 (laurSub L1 L2) = eval11 L1 - eval11 L2 := by
  rw [eval11_epsK, eval11_epsK, eval11_epsK, laurSub, laurAdd, toFK_append, toFK_neg, map_add,
    map_neg, sub_eq_add_neg]

/-! Part 3: A2 -/

theorem a2Var_finK (m : ℤ) (r : ℕ) (hr : r < 5) (h : ((m - 1) % 5).toNat % 5 = r) :
    a2Var m = a2Cycle ⟨r, hr⟩ := by
  unfold a2Var
  congr 1
  exact Fin.ext h

theorem a2_checkK : ∀ r : Fin 5,
    laurEqBool (laurMul (a2Cycle ⟨(r.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
      (a2Cycle ⟨(r.val + 1) % 5, Nat.mod_lt _ (by decide)⟩)) (laurAdd (a2Cycle r) laurOne) = true := by
  decide

theorem part3K :
    (∀ m : Int,
        a2Var (m + 5) = a2Var m ∧
        laurEq (laurMul (a2Var (m - 1)) (a2Var (m + 1))) (laurAdd (a2Var m) laurOne)) ∧
      (∀ L : Laur2,
        decideA2 L = true ↔ ∃ m : Int, laurEq L (a2Var m)) := by
  refine ⟨fun m => ⟨?_, ?_⟩, fun L => ?_⟩
  · unfold a2Var
    congr 2
    omega
  · have hr : ((m - 1) % 5).toNat % 5 < 5 := Nat.mod_lt _ (by decide)
    have t0 : (((m - 1) % 5).toNat : ℤ) = (m - 1) % 5 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have t1 : (((m - 1 - 1) % 5).toNat : ℤ) = (m - 1 - 1) % 5 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have t2 : (((m + 1 - 1) % 5).toNat : ℤ) = (m + 1 - 1) % 5 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    rw [a2Var_finK m _ hr rfl, a2Var_finK (m - 1) ((((m - 1) % 5).toNat % 5 + 4) % 5)
      (Nat.mod_lt _ (by decide)) (by omega), a2Var_finK (m + 1) ((((m - 1) % 5).toNat % 5 + 1) % 5)
      (Nat.mod_lt _ (by decide)) (by omega)]
    exact (part2aK _ _).1 (a2_checkK ⟨_, hr⟩)
  · unfold decideA2
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, _, h⟩
      exact ⟨Int.ofNat k + 1, (part2aK _ _).1 h⟩
    · rintro ⟨m, h⟩
      refine ⟨((m - 1) % 5).toNat % 5, List.mem_range.2 (Nat.mod_lt _ (by decide)), ?_⟩
      rw [part2aK]
      have : a2Var (Int.ofNat (((m - 1) % 5).toNat % 5) + 1) = a2Var m := by
        unfold a2Var
        congr 2
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [this]
      exact h

/-! Part 4: Kronecker -/

noncomputable def TK : AddMonoidAlgebra ℤ (ℤ × ℤ) := toFK laurKronT
noncomputable def wK (m : ℤ) : AddMonoidAlgebra ℤ (ℤ × ℤ) := toFK (kronVar m)

theorem toFK_subK (L1 L2 : Laur2) : toFK (laurSub L1 L2) = toFK L1 - toFK L2 := by
  rw [laurSub, laurAdd, toFK_append, toFK_neg, sub_eq_add_neg]

theorem kronPos_recK (n : ℕ) :
    toFK (kronPos (n + 2)) = TK * toFK (kronPos (n + 1)) - toFK (kronPos n) := by
  rw [kronPos, toFK_subK, toFK_mul]; rfl

theorem kronNeg_recK (n : ℕ) :
    toFK (kronNeg (n + 2)) = TK * toFK (kronNeg (n + 1)) - toFK (kronNeg n) := by
  rw [kronNeg, toFK_subK, toFK_mul]; rfl

theorem wK_ofNat (n : ℕ) : wK ((n : ℤ) + 1) = toFK (kronPos n) := rfl
theorem wK_zero : wK 0 = toFK (kronNeg 2) := rfl
theorem wK_neg (n : ℕ) : wK (-(n : ℤ) - 1) = toFK (kronNeg (n + 3)) := by
  have : -(n : ℤ) - 1 = Int.negSucc n := by omega
  rw [this]; rfl

theorem wK_rec (m : ℤ) : wK (m + 1) + wK (m - 1) = TK * wK m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rcases n with _ | n
    · rw [show -((0 : ℕ) : ℤ) - 1 + 1 = 0 by omega,
        show -((0 : ℕ) : ℤ) - 1 - 1 = -((1 : ℕ) : ℤ) - 1 by omega, wK_zero, wK_neg, wK_neg,
        kronNeg_recK 2]
      ring
    · rw [show -((n + 1 : ℕ) : ℤ) - 1 + 1 = -(n : ℤ) - 1 by omega,
        show -((n + 1 : ℕ) : ℤ) - 1 - 1 = -((n + 2 : ℕ) : ℤ) - 1 by omega, wK_neg, wK_neg, wK_neg,
        kronNeg_recK (n + 3)]
      ring
  · rw [show (0 : ℤ) + 1 = ((0 : ℕ) : ℤ) + 1 by omega, show (0 : ℤ) - 1 = -((0 : ℕ) : ℤ) - 1 by omega,
      wK_ofNat, wK_neg, wK_zero, kronNeg_recK 1]
    have : kronNeg 1 = kronPos 0 := rfl
    rw [this]
    ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    rcases n with _ | n
    · rw [show ((0 : ℕ) : ℤ) + 1 + 1 = ((1 : ℕ) : ℤ) + 1 by omega,
        show ((0 : ℕ) : ℤ) + 1 - 1 = 0 by omega, wK_ofNat, wK_ofNat, wK_zero, kronNeg_recK 0]
      have h1 : kronNeg 1 = kronPos 0 := rfl
      have h0 : kronNeg 0 = kronPos 1 := rfl
      rw [h1, h0]
      ring
    · rw [show ((n + 1 : ℕ) : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) + 1 by omega,
        show ((n + 1 : ℕ) : ℤ) + 1 - 1 = (n : ℤ) + 1 by omega, wK_ofNat, wK_ofNat, wK_ofNat,
        kronPos_recK n]
      ring

theorem TK_identity : TK * toFK laurX1 * toFK laurX2 =
    toFK laurX1 * toFK laurX1 + toFK laurX2 * toFK laurX2 + 1 := by
  simp only [TK, toFK, laurKronT, laurX1, laurX2, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, add_mul, single_mul_single, AddMonoidAlgebra.one_def, Prod.mk_add_mk]
  norm_num
  abel

noncomputable def DK (m : ℤ) : AddMonoidAlgebra ℤ (ℤ × ℤ) := wK (m - 1) * wK (m + 1) - wK m * wK m

theorem DK_step (m : ℤ) : DK (m + 1) = DK m := by
  unfold DK
  have h1 := wK_rec m
  have h2 := wK_rec (m + 1)
  rw [add_sub_cancel_right] at h2 ⊢
  linear_combination (wK m) * h2 - (wK (m + 1)) * h1

theorem DK_one : DK 1 = 1 := by
  unfold DK
  show toFK (kronNeg 2) * toFK (kronPos 1) - toFK (kronPos 0) * toFK (kronPos 0) = 1
  rw [kronNeg_recK 0]
  have h1 : kronNeg 1 = laurX1 := rfl
  have h0 : kronNeg 0 = laurX2 := rfl
  have e0 : kronPos 0 = laurX1 := rfl
  have e1 : kronPos 1 = laurX2 := rfl
  rw [h1, h0, e0, e1]
  linear_combination TK_identity

theorem DK_all (m : ℤ) : DK m = 1 := by
  induction m using Int.induction_on with
  | zero =>
    have := DK_step 0
    rw [zero_add] at this
    rw [← this, DK_one]
  | succ i ih => rw [DK_step, ih]
  | pred i ih =>
    have := DK_step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

theorem wK_inv (m : ℤ) : wK (m - 1) * wK (m + 1) = wK m * wK m + 1 := by
  have := DK_all m
  unfold DK at this
  linear_combination this

theorem kron_exK (m : ℤ) : laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1)))
    (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) := by
  rw [laurEq_iffK, toFK_mul, laurAdd, toFK_append, toFK_mul]
  have h1 : toFK laurOne = 1 := by
    simp [toFK, laurOne, AddMonoidAlgebra.one_def]
    rfl
  rw [h1]
  exact wK_inv m

def aK (n : ℕ) : ℤ := eval11 (kronPos n)
def cK (n : ℕ) : ℤ := eval11 (kronNeg n)

theorem evalT : eval11 laurKronT = 3 := by decide

theorem aK_rec (n : ℕ) : aK (n + 2) = 3 * aK (n + 1) - aK n := by
  unfold aK
  rw [kronPos, eval11_subK, eval11_mulK, evalT]

theorem cK_rec (n : ℕ) : cK (n + 2) = 3 * cK (n + 1) - cK n := by
  unfold cK
  rw [kronNeg, eval11_subK, eval11_mulK, evalT]

theorem cK_eq : ∀ n, cK n = aK n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [cK_rec, aK_rec, cK_eq n, cK_eq (n + 1)]

theorem aK_mono : ∀ n, 1 ≤ aK n ∧ aK n ≤ aK (n + 1)
  | 0 => by
      have h0 : aK 0 = 1 := by decide
      have h1 : aK 1 = 1 := by decide
      show 1 ≤ aK 0 ∧ aK 0 ≤ aK 1
      omega
  | n + 1 => by
      have ih := aK_mono n
      have := aK_rec n
      show 1 ≤ aK (n + 1) ∧ aK (n + 1) ≤ aK (n + 2)
      constructor <;> omega

theorem aK_strict (n : ℕ) : aK (n + 1) < aK (n + 2) := by
  have h1 := aK_mono n
  have h2 := aK_mono (n + 1)
  have := aK_rec n
  omega

def vK (m : ℤ) : ℤ := eval11 (kronVar m)

theorem vK_pos (m : ℤ) : 1 ≤ vK m := by
  rcases m with (_ | n) | n
  · show 1 ≤ cK 2
    rw [cK_eq]; exact (aK_mono 2).1
  · show 1 ≤ aK n
    exact (aK_mono n).1
  · show 1 ≤ cK (n + 3)
    rw [cK_eq]; exact (aK_mono _).1

theorem vK_rec (m : ℤ) : vK (m - 1) * vK (m + 1) = (vK m) ^ 2 + 1 := by
  have := part2bK _ _ (kron_exK m)
  rw [eval11_mulK, eval11_addK, eval11_mulK] at this
  unfold vK
  rw [this, sq]
  rfl

theorem part4K :
    ((∀ m : Int,
        laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1)))
          (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne)) ∧
      (∀ i j : Nat, i ≠ j → ¬ laurEq (kronVar (Int.ofNat i + 2)) (kronVar (Int.ofNat j + 2))) ∧
      (∀ L : Laur2,
        decideKronecker L = true ↔ ∃ m : Int, laurEq L (kronVar m))) := by
  refine ⟨kron_exK, ?_, ?_⟩
  · intro i j hij h
    have h2 := part2bK _ _ h
    change aK (i + 1) = aK (j + 1) at h2
    have hsm : StrictMono (fun n => aK (n + 1)) := strictMono_nat_of_lt_succ (fun n => aK_strict n)
    exact hij (hsm.injective h2)
  · intro L
    have h5 := part5K 2 vK le_rfl (by decide) (by decide) vK_pos vK_rec
    simp only [decideKronecker, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨k, _, h⟩
      exact ⟨_, (part2aK _ _).1 h⟩
    · rintro ⟨m, h⟩
      have hv : eval11 L = vK m := part2bK _ _ h
      have hpos := vK_pos m
      have hN : (((eval11 L).toNat : ℕ) : ℤ) = vK m := by
        rw [hv]; exact Int.toNat_of_nonneg (by omega)
      have hw := h5.2.2 m (vK m) rfl
      refine ⟨(m + (eval11 L).toNat + 1).toNat, by omega, ?_⟩
      rw [part2aK]
      have : Int.ofNat (m + ((eval11 L).toNat : ℤ) + 1).toNat - Int.ofNat (eval11 L).toNat - 1 = m := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [this]
      exact h

theorem part2K (L1 L2 : Laur2) :
    (laurEqBool L1 L2 = true ↔ laurEq L1 L2) ∧ (laurEq L1 L2 → eval11 L1 = eval11 L2) :=
  ⟨part2aK L1 L2, part2bK L1 L2⟩

end W24K

theorem OMA.solution : type_of% @OMA.S_mo_271192.main :=
  ⟨fun n B k hB => W24K.part1K n B k hB, fun L1 L2 => W24K.part2K L1 L2, W24K.part3K, W24K.part4K,
    fun b v hb h1 h2 hpos hrec => W24K.part5K b v hb h1 h2 hpos hrec⟩
