import OMAStatements.S_mo_303848_c2

open Matrix
namespace OMA.S_mo_303848_c2

/-! ### Part 1: Basic properties of mirror symmetries and the parent claims -/

private lemma mirror_mul_self {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : IsMirror A) : A * A = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  have hV : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, hv, one_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hV]
  module

private lemma mirror_transpose {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : IsMirror A) : Aᵀ = A := by
  obtain ⟨v, _, rfl⟩ := h
  ext i j
  simp only [transpose_apply, Matrix.sub_apply, one_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, eq_comm]
  ring

private lemma refl2 (v : Fin 2 → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ 1 - (2 : ℝ) • vecMulVec v v = !![x, y; y, -x] := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hv
  refine ⟨1 - 2 * v 0 ^ 2, -2 * v 0 * v 1, by linear_combination (4 * v 0 ^ 2) * h, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, one_apply] <;>
    first | linear_combination (-2) * h | ring

private lemma sq_refl (X Y : ℝ) (h : X ^ 2 + Y ^ 2 = 1) :
    !![X, Y; Y, -X] * !![X, Y; Y, -X] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, one_apply] <;>
    first | linear_combination h | ring

private lemma prod3 (x1 y1 x2 y2 x3 y3 : ℝ) :
    !![x1, y1; y1, -x1] * !![x2, y2; y2, -x2] * !![x3, y3; y3, -x3] =
      !![(x1 * x2 + y1 * y2) * x3 - (y1 * x2 - x1 * y2) * y3,
          (x1 * x2 + y1 * y2) * y3 + (y1 * x2 - x1 * y2) * x3;
         (x1 * x2 + y1 * y2) * y3 + (y1 * x2 - x1 * y2) * x3,
          -((x1 * x2 + y1 * y2) * x3 - (y1 * x2 - x1 * y2) * y3)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring

private lemma part1a (a b c : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : IsMirror a) (hb : IsMirror b) (hc : IsMirror c) :
    a * b * c * a * b * c = 1 := by
  obtain ⟨v1, hv1, rfl⟩ := ha
  obtain ⟨v2, hv2, rfl⟩ := hb
  obtain ⟨v3, hv3, rfl⟩ := hc
  obtain ⟨x1, y1, h1, e1⟩ := refl2 v1 hv1
  obtain ⟨x2, y2, h2, e2⟩ := refl2 v2 hv2
  obtain ⟨x3, y3, h3, e3⟩ := refl2 v3 hv3
  have hassoc : ∀ M N P : Matrix (Fin 2) (Fin 2) ℝ,
      M * N * P * M * N * P = (M * N * P) * (M * N * P) := fun M N P => by
    simp only [mul_assoc]
  rw [e1, e2, e3, hassoc, prod3]
  apply sq_refl
  linear_combination (x2 ^ 2 + y2 ^ 2) * (x3 ^ 2 + y3 ^ 2) * h1 + (x3 ^ 2 + y3 ^ 2) * h2 + h3

private lemma part1b (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ a b : Matrix (Fin n) (Fin n) (ZMod p), IsMirror a → IsMirror b → (a * b) ^ N = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ, Fintype.card_pos, ?_⟩
  intro a b ha hb
  have h2a := mirror_mul_self ha
  have h2b := mirror_mul_self hb
  let u : (Matrix (Fin n) (Fin n) (ZMod p))ˣ :=
    ⟨a * b, b * a, by rw [mul_assoc, ← mul_assoc b, h2b, one_mul, h2a],
      by rw [mul_assoc, ← mul_assoc a, h2a, one_mul, h2b]⟩
  have hu : u ^ Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ = 1 := pow_card_eq_one
  have h2 := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h2
  exact h2

/-! ### Part 2: Three mirrors in `H(3)` generating `C_2 * C_2 * C_2` via mod-5 reduction -/

private def uInt : Fin 3 → (Fin 3 → ℤ) :=
  ![ ![4, 3, 0], ![3, 0, 4], ![0, 4, 3] ]

private def uMod5 (i : Fin 3) : Fin 3 → ZMod 5 :=
  fun j => (uInt i j : ZMod 5)

private def RInt (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  (25 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - (2 : ℤ) • vecMulVec (uInt i) (uInt i)

private def RMod5 (i : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  (3 : ZMod 5) • vecMulVec (uMod5 i) (uMod5 i)

private lemma RInt_map_mod5 (i : Fin 3) :
    (RInt i).map (Int.cast : ℤ → ZMod 5) = RMod5 i := by
  fin_cases i <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [RInt, RMod5, uInt, uMod5, vecMulVec_apply] <;> decide)

private lemma uMod5_dot_ne {i j : Fin 3} (h : i ≠ j) : uMod5 i ⬝ᵥ uMod5 j = 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [uMod5, uInt, dotProduct, Fin.sum_univ_three] <;> decide

private lemma vecMulVec_uMod5_ne_zero (i j : Fin 3) :
    vecMulVec (uMod5 i) (uMod5 j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    (intro h;
     first
     | exact absurd (congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 5) => M 0 0) h) (by decide)
     | exact absurd (congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 5) => M 0 1) h) (by decide)
     | exact absurd (congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 5) => M 1 0) h) (by decide)
     | exact absurd (congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 5) => M 1 1) h) (by decide))

private lemma RMod5_prod_eq (t : List (Fin 3)) :
    ∀ a : Fin 3, (a :: t).IsChain (· ≠ ·) →
      ((a :: t).map RMod5).prod =
        ((3 : ZMod 5) ^ (t.length + 1) * (2 : ZMod 5) ^ t.length) •
          vecMulVec (uMod5 a) (uMod5 ((a :: t).getLast (List.cons_ne_nil a t))) := by
  induction t with
  | nil =>
    intro a _
    simp [RMod5]
  | cons b t ih =>
    intro a hch
    have hab : a ≠ b := List.IsChain.rel hch
    have hch' : (b :: t).IsChain (· ≠ ·) := hch.tail
    have hrec := ih b hch'
    rw [List.map_cons, List.prod_cons, hrec, RMod5, smul_mul_smul_comm,
      vecMulVec_mul_vecMulVec, uMod5_dot_ne hab, vecMulVec_smul, smul_smul, List.length_cons,
      List.getLast_cons (List.cons_ne_nil b t)]
    congr 1
    ring

private lemma RMod5_prod_ne_zero (w : List (Fin 3)) (hne : w ≠ []) (hch : w.IsChain (· ≠ ·)) :
    (w.map RMod5).prod ≠ 0 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a t =>
    rw [RMod5_prod_eq t a hch]
    have h3 : (3 : ZMod 5) ≠ 0 := by decide
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hc : (3 : ZMod 5) ^ (t.length + 1) * (2 : ZMod 5) ^ t.length ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ h2)
    intro h0
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 5) =>
      ((3 : ZMod 5) ^ (t.length + 1) * (2 : ZMod 5) ^ t.length)⁻¹ • M) h0
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h1
    exact vecMulVec_uMod5_ne_zero a ((a :: t).getLast (List.cons_ne_nil a t)) h1

private def rMat (K : Type) [Field K] (i : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  1 - (2 : K) • vecMulVec (fun j => (uInt i j : K) / 5) (fun j => (uInt i j : K) / 5)

private lemma rMat_isMirror (K : Type) [Field K] [CharZero K] (i : Fin 3) :
    IsMirror (rMat K i) := by
  refine ⟨fun j => (uInt i j : K) / 5, ?_, rfl⟩
  have h5 : (5 : K) ≠ 0 := by norm_num
  fin_cases i <;>
    (simp [dotProduct, Fin.sum_univ_three, uInt];
     field_simp; norm_num)

private lemma rMat_scale (K : Type) [Field K] [CharZero K] (i : Fin 3) :
    (25 : K) • rMat K i = (RInt i).map (Int.cast : ℤ → K) := by
  have h5 : (5 : K) ≠ 0 := by norm_num
  ext a b
  simp only [rMat, RInt, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, one_apply,
    vecMulVec_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  split_ifs <;> (simp only [Int.cast_one, Int.cast_zero]; field_simp; ring)

private lemma map_intCast_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    (A * B).map (Int.cast : ℤ → R) =
      A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext a b
  simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma map_intCast_prod {R : Type*} [CommRing R] (w : List (Fin 3)) :
    ((w.map RInt).prod).map (Int.cast : ℤ → R) =
      (w.map (fun i => (RInt i).map (Int.cast : ℤ → R))).prod := by
  induction w with
  | nil =>
    ext a b
    simp only [List.map_nil, List.prod_nil, Matrix.map_apply, one_apply]
    split_ifs <;> simp
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    exact map_intCast_mul (R := R) (RInt i) (t.map RInt).prod

private lemma rMat_prod_scale (K : Type) [Field K] [CharZero K] (w : List (Fin 3)) :
    (25 : K) ^ w.length • (w.map (rMat K)).prod = ((w.map RInt).prod).map (Int.cast : ℤ → K) := by
  induction w with
  | nil =>
    ext a b
    simp only [List.length_nil, pow_zero, one_smul, List.map_nil, List.prod_nil,
      Matrix.map_apply, one_apply]
    split_ifs <;> simp
  | cons i t ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons, ← smul_mul_smul_comm,
      rMat_scale K i, ih, List.map_cons, List.prod_cons]
    exact (map_intCast_mul (R := K) (RInt i) (t.map RInt).prod).symm

private lemma rMat_free (K : Type) [Field K] [CharZero K] (w : List (Fin 3))
    (hne : w ≠ []) (hch : w.IsChain (· ≠ ·)) :
    (w.map (rMat K)).prod ≠ 1 := by
  intro heq
  have h1 := rMat_prod_scale K w
  rw [heq] at h1
  have hint : (w.map RInt).prod = (25 : ℤ) ^ w.length • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext a b
    apply Int.cast_injective (α := K)
    have h1ab := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M a b) h1
    simp only [Matrix.smul_apply, Matrix.map_apply, one_apply, smul_eq_mul] at h1ab ⊢
    rw [← h1ab]
    split_ifs <;> simp
  have hmod := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M.map (Int.cast : ℤ → ZMod 5)) hint
  rw [map_intCast_prod (R := ZMod 5)] at hmod
  have hmap : w.map (fun i => (RInt i).map (Int.cast : ℤ → ZMod 5)) = w.map RMod5 := by
    refine List.map_congr_left fun i _ => RInt_map_mod5 i
  rw [hmap] at hmod
  have hzero : ((25 : ℤ) ^ w.length • (1 : Matrix (Fin 3) (Fin 3) ℤ)).map
      (Int.cast : ℤ → ZMod 5) = 0 := by
    have hlen : w.length ≠ 0 := by
      cases w with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Matrix.zero_apply]
    have h25 : (25 : ZMod 5) = 0 := by decide
    rw [h25, zero_pow hlen, zero_mul]
  rw [hzero] at hmod
  exact RMod5_prod_ne_zero w hne hch hmod

/-! ### Part 3: Countable free family `s_k = (r_0 r_1)^k r_2 (r_1 r_0)^k` in `H(3)` -/

private lemma isMirror_conj {K : Type} [Field K] {n : ℕ}
    {Q A : Matrix (Fin n) (Fin n) K} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hA : IsMirror A) :
    IsMirror (Q * A * Qᵀ) := by
  obtain ⟨v, hv, rfl⟩ := hA
  refine ⟨Q *ᵥ v, ?_, ?_⟩
  · calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
        = (v ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v)) := by rw [← dotProduct_mulVec]
      _ = v ⬝ᵥ ((Qᵀ * Q) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 1 := by rw [hQ2, one_mulVec, hv]
  · have hvec : Q * vecMulVec v v * Qᵀ = vecMulVec (Q *ᵥ v) (Q *ᵥ v) := by
      ext i j
      simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [mul_sub, sub_mul, mul_one, hQ1, mul_smul_comm, smul_mul_assoc, hvec]

private def sMat (K : Type) [Field K] (k : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  (rMat K 0 * rMat K 1) ^ k * rMat K 2 * (rMat K 1 * rMat K 0) ^ k

private lemma r01_transpose (K : Type) [Field K] [CharZero K] (k : ℕ) :
    ((rMat K 0 * rMat K 1) ^ k)ᵀ = (rMat K 1 * rMat K 0) ^ k := by
  rw [transpose_pow, transpose_mul, mirror_transpose (rMat_isMirror K 0),
    mirror_transpose (rMat_isMirror K 1)]

private lemma r01_mul_r10 (K : Type) [Field K] [CharZero K] :
    (rMat K 0 * rMat K 1) * (rMat K 1 * rMat K 0) = 1 := by
  rw [mul_assoc, ← mul_assoc (rMat K 1), mirror_mul_self (rMat_isMirror K 1), one_mul,
    mirror_mul_self (rMat_isMirror K 0)]

private lemma r10_mul_r01 (K : Type) [Field K] [CharZero K] :
    (rMat K 1 * rMat K 0) * (rMat K 0 * rMat K 1) = 1 := by
  rw [mul_assoc, ← mul_assoc (rMat K 0), mirror_mul_self (rMat_isMirror K 0), one_mul,
    mirror_mul_self (rMat_isMirror K 1)]

private lemma r01_pow_mul_r10_pow (K : Type) [Field K] [CharZero K] (k : ℕ) :
    (rMat K 0 * rMat K 1) ^ k * (rMat K 1 * rMat K 0) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (rMat K 0 * rMat K 1), r01_mul_r10 K,
      one_mul, ih]

private lemma r10_pow_mul_r01_pow (K : Type) [Field K] [CharZero K] (k : ℕ) :
    (rMat K 1 * rMat K 0) ^ k * (rMat K 0 * rMat K 1) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (rMat K 1 * rMat K 0), r10_mul_r01 K,
      one_mul, ih]

private lemma sMat_isMirror (K : Type) [Field K] [CharZero K] (k : ℕ) :
    IsMirror (sMat K k) := by
  unfold sMat
  rw [← r01_transpose K k]
  exact isMirror_conj
    (by rw [r01_transpose K k]; exact r01_pow_mul_r10_pow K k)
    (by rw [r01_transpose K k]; exact r10_pow_mul_r01_pow K k)
    (rMat_isMirror K 2)

private def rep01 : ℕ → List (Fin 3)
  | 0 => []
  | k + 1 => 0 :: 1 :: rep01 k

private def rep10 : ℕ → List (Fin 3)
  | 0 => []
  | k + 1 => 1 :: 0 :: rep10 k

private lemma rep01_prod (K : Type) [Field K] (k : ℕ) :
    ((rep01 k).map (rMat K)).prod = (rMat K 0 * rMat K 1) ^ k := by
  induction k with
  | zero => simp [rep01]
  | succ k ih =>
    simp only [rep01, List.map_cons, List.prod_cons, ih, pow_succ', mul_assoc]

private lemma rep10_prod (K : Type) [Field K] (k : ℕ) :
    ((rep10 k).map (rMat K)).prod = (rMat K 1 * rMat K 0) ^ k := by
  induction k with
  | zero => simp [rep10]
  | succ k ih =>
    simp only [rep10, List.map_cons, List.prod_cons, ih, pow_succ', mul_assoc]

private lemma isChain_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), R (l₁.getLast h1) (l₂.head h2)) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b s =>
        simp only [List.cons_append, List.nil_append]
        exact List.IsChain.cons_cons (hlink (List.cons_ne_nil a []) (List.cons_ne_nil b s)) h₂
    | cons b t' =>
      simp only [List.cons_append]
      refine List.IsChain.cons_cons (List.IsChain.rel h₁) (ih h₁.tail ?_)
      intro h1 h2
      simpa [List.getLast_cons h1] using hlink (List.cons_ne_nil a (b :: t')) h2

private lemma rep01_isChain (k : ℕ) : (rep01 k).IsChain (· ≠ ·) := by
  induction k with
  | zero => simp [rep01]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [rep01]
      exact List.IsChain.cons_cons (by decide) (List.isChain_singleton 1)
    | succ k' =>
      simp only [rep01] at ih ⊢
      exact List.IsChain.cons_cons (by decide) (List.IsChain.cons_cons (by decide) ih)

private lemma rep10_isChain (k : ℕ) : (rep10 k).IsChain (· ≠ ·) := by
  induction k with
  | zero => simp [rep10]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [rep10]
      exact List.IsChain.cons_cons (by decide) (List.isChain_singleton 0)
    | succ k' =>
      simp only [rep10] at ih ⊢
      exact List.IsChain.cons_cons (by decide) (List.IsChain.cons_cons (by decide) ih)

private lemma rep01_head {k : ℕ} (h : rep01 k ≠ []) : (rep01 k).head h = 0 := by
  cases k with
  | zero => exact absurd rfl h
  | succ k => rfl

private lemma rep01_getLast {k : ℕ} (h : rep01 k ≠ []) : (rep01 k).getLast h = 1 := by
  induction k with
  | zero => exact absurd rfl h
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hne : rep01 (k' + 1) ≠ [] := by simp [rep01]
      simpa [rep01, List.getLast_cons hne] using ih hne

private lemma rep10_head {k : ℕ} (h : rep10 k ≠ []) : (rep10 k).head h = 1 := by
  cases k with
  | zero => exact absurd rfl h
  | succ k => rfl

private lemma rep10_getLast {k : ℕ} (h : rep10 k ≠ []) : (rep10 k).getLast h = 0 := by
  induction k with
  | zero => exact absurd rfl h
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hne : rep10 (k' + 1) ≠ [] := by simp [rep10]
      simpa [rep10, List.getLast_cons hne] using ih hne

private def bridge (a b : ℕ) : List (Fin 3) :=
  if a ≤ b then rep01 (b - a) else rep10 (a - b)

private lemma bridge_ne_nil {a b : ℕ} (hab : a ≠ b) : bridge a b ≠ [] := by
  unfold bridge
  split_ifs with h
  · have hpos : 0 < b - a := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hd]; simp [rep01]
  · have hpos : 0 < a - b := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hd]; simp [rep10]

private lemma bridge_isChain (a b : ℕ) : (bridge a b).IsChain (· ≠ ·) := by
  unfold bridge
  split_ifs
  · exact rep01_isChain _
  · exact rep10_isChain _

private lemma bridge_head_ne_two {a b : ℕ} (h : bridge a b ≠ []) :
    (bridge a b).head h ≠ 2 := by
  unfold bridge at h ⊢
  split_ifs at h ⊢
  · rw [rep01_head h]; decide
  · rw [rep10_head h]; decide

private lemma bridge_getLast_ne_two {a b : ℕ} (h : bridge a b ≠ []) :
    (bridge a b).getLast h ≠ 2 := by
  unfold bridge at h ⊢
  split_ifs at h ⊢
  · rw [rep01_getLast h]; decide
  · rw [rep10_getLast h]; decide

private lemma bridge_prod (K : Type) [Field K] [CharZero K] (a b : ℕ) :
    ((bridge a b).map (rMat K)).prod =
      (rMat K 1 * rMat K 0) ^ a * (rMat K 0 * rMat K 1) ^ b := by
  unfold bridge
  split_ifs with h
  · rw [rep01_prod]
    have hb : b = a + (b - a) := by omega
    conv_rhs => rw [hb, pow_add, ← mul_assoc, r10_pow_mul_r01_pow K a, one_mul]
  · rw [rep10_prod]
    have ha : a = (a - b) + b := by omega
    conv_rhs => rw [ha, pow_add, mul_assoc, r10_pow_mul_r01_pow K b, mul_one]

private def expandCore : List ℕ → List (Fin 3)
  | [] => []
  | [_] => [2]
  | a :: b :: t => 2 :: (bridge a b ++ expandCore (b :: t))

private lemma expandCore_ne_nil (a : ℕ) (t : List ℕ) : expandCore (a :: t) ≠ [] := by
  cases t <;> simp [expandCore]

private lemma expandCore_head (a : ℕ) (t : List ℕ) :
    (expandCore (a :: t)).head (expandCore_ne_nil a t) = 2 := by
  cases t <;> rfl

private lemma expandCore_getLast (a : ℕ) (t : List ℕ) :
    (expandCore (a :: t)).getLast (expandCore_ne_nil a t) = 2 := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    have hne : bridge a b ++ expandCore (b :: t) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (expandCore_ne_nil b t)
    simp only [expandCore, List.getLast_cons hne, List.getLast_append_of_ne_nil _
      (expandCore_ne_nil b t)]
    exact ih b

private lemma expandCore_isChain (a : ℕ) (t : List ℕ) (hch : (a :: t).IsChain (· ≠ ·)) :
    (expandCore (a :: t)).IsChain (· ≠ ·) := by
  induction t generalizing a with
  | nil => exact List.isChain_singleton 2
  | cons b t ih =>
    have hab : a ≠ b := List.IsChain.rel hch
    have hch' : (b :: t).IsChain (· ≠ ·) := hch.tail
    have hrest : (bridge a b ++ expandCore (b :: t)).IsChain (· ≠ ·) := by
      refine isChain_append (bridge_isChain a b) (ih b hch') ?_
      intro h1 h2
      rw [expandCore_head b t]
      exact bridge_getLast_ne_two h1
    have hbrne : bridge a b ≠ [] := bridge_ne_nil hab
    have hhead : (bridge a b ++ expandCore (b :: t)).head
        (List.append_ne_nil_of_left_ne_nil hbrne _) ≠ 2 := by
      rw [List.head_append_of_ne_nil hbrne]
      exact bridge_head_ne_two hbrne
    change ([2] ++ (bridge a b ++ expandCore (b :: t))).IsChain (· ≠ ·)
    refine isChain_append (List.isChain_singleton 2) hrest ?_
    intro _ _
    exact Ne.symm hhead

private lemma expandCore_prod (K : Type) [Field K] [CharZero K] (a : ℕ) (t : List ℕ) :
    (rMat K 0 * rMat K 1) ^ a * ((expandCore (a :: t)).map (rMat K)).prod *
        (rMat K 1 * rMat K 0) ^ ((a :: t).getLast (List.cons_ne_nil a t)) =
      ((a :: t).map (sMat K)).prod := by
  induction t generalizing a with
  | nil =>
    simp [expandCore, sMat]
  | cons b t ih =>
    simp only [expandCore, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      bridge_prod K a b, List.getLast_cons (List.cons_ne_nil b t), sMat]
    have hih := ih b
    simp only [List.map_cons, List.prod_cons] at hih ⊢
    calc
      (rMat K 0 * rMat K 1) ^ a *
          (rMat K 2 * ((rMat K 1 * rMat K 0) ^ a * (rMat K 0 * rMat K 1) ^ b *
            ((expandCore (b :: t)).map (rMat K)).prod)) *
          (rMat K 1 * rMat K 0) ^ ((b :: t).getLast (List.cons_ne_nil b t))
          = ((rMat K 0 * rMat K 1) ^ a * rMat K 2 * (rMat K 1 * rMat K 0) ^ a) *
              ((rMat K 0 * rMat K 1) ^ b * ((expandCore (b :: t)).map (rMat K)).prod *
                (rMat K 1 * rMat K 0) ^ ((b :: t).getLast (List.cons_ne_nil b t))) := by
            simp only [mul_assoc]
      _ = ((rMat K 0 * rMat K 1) ^ a * rMat K 2 * (rMat K 1 * rMat K 0) ^ a) *
            (sMat K b * (t.map (sMat K)).prod) := by rw [hih]

private lemma sMat_free (K : Type) [Field K] [CharZero K] (w : List ℕ)
    (hne : w ≠ []) (hch : w.IsChain (· ≠ ·)) :
    (w.map (sMat K)).prod ≠ 1 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a t =>
    let lastk : ℕ := (a :: t).getLast (List.cons_ne_nil a t)
    let big : List (Fin 3) := rep01 a ++ expandCore (a :: t) ++ rep10 lastk
    have hbig_ne : big ≠ [] := by
      dsimp only [big]
      exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (expandCore_ne_nil a t)) _
    have hbig_ch : big.IsChain (· ≠ ·) := by
      have h12 : (rep01 a ++ expandCore (a :: t)).IsChain (· ≠ ·) := by
        refine isChain_append (rep01_isChain a) (expandCore_isChain a t hch) ?_
        intro h1 h2
        rw [rep01_getLast h1, expandCore_head a t]
        decide
      refine isChain_append h12 (rep10_isChain lastk) ?_
      intro h1 h2
      rw [List.getLast_append_of_ne_nil _ (expandCore_ne_nil a t), expandCore_getLast a t,
        rep10_head h2]
      decide
    have hprod : (big.map (rMat K)).prod = ((a :: t).map (sMat K)).prod := by
      simp only [big, List.map_append, List.prod_append, rep01_prod, rep10_prod]
      exact expandCore_prod K a t
    rw [← hprod]
    exact rMat_free K big hbig_ne hbig_ch

/-! ### Part 4: Zero-padding from `Fin 3` to `Fin n` (`3 ≤ n`) -/

private def padVec {K : Type} [Field K] (n : ℕ) (_hn : 3 ≤ n) (v : Fin 3 → K) : Fin n → K :=
  fun i => if h : (i : ℕ) < 3 then v ⟨i, h⟩ else 0

private def padMat {K : Type} [Field K] (n : ℕ) (_hn : 3 ≤ n) (A : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if hi : (i : ℕ) < 3 then
      if hj : (j : ℕ) < 3 then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

private lemma padVec_dotProduct {K : Type} [Field K] (n : ℕ) (hn : 3 ≤ n) (u v : Fin 3 → K) :
    padVec n hn u ⬝ᵥ padVec n hn v = u ⬝ᵥ v := by
  simp only [dotProduct, padVec]
  let f : Fin 3 → Fin n := fun i => ⟨i.1, lt_of_lt_of_le i.2 hn⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hsum := Finset.sum_image (s := (Finset.univ : Finset (Fin 3)))
    (f := fun i : Fin n => (if h : (i : ℕ) < 3 then u ⟨i, h⟩ else 0) *
      (if h : (i : ℕ) < 3 then v ⟨i, h⟩ else 0)) (g := f) (fun a _ b _ h => hf h)
  have hsub : Finset.image f Finset.univ ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < 3 := by
      intro hlt
      apply hi
      rw [Finset.mem_image]
      exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hnot]

private lemma padMat_isMirror {K : Type} [Field K] (n : ℕ) (hn : 3 ≤ n)
    {A : Matrix (Fin 3) (Fin 3) K} (hA : IsMirror A) :
    IsMirror (padMat n hn A) := by
  obtain ⟨v, hv, rfl⟩ := hA
  refine ⟨padVec n hn v, by rw [padVec_dotProduct, hv], ?_⟩
  ext i j
  simp only [padMat, Matrix.of_apply, Matrix.sub_apply, one_apply, Matrix.smul_apply,
    vecMulVec_apply, padVec, smul_eq_mul]
  by_cases hi : (i : ℕ) < 3
  · by_cases hj : (j : ℕ) < 3
    · simp only [dif_pos hi, dif_pos hj]
      have heq : (⟨(i : ℕ), hi⟩ : Fin 3) = ⟨(j : ℕ), hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simp only [heq]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · by_cases hj : (j : ℕ) < 3
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hij]
    · simp [hi, hj]

private lemma padMat_one {K : Type} [Field K] (n : ℕ) (hn : 3 ≤ n) :
    padMat n hn (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  ext i j
  simp only [padMat, Matrix.of_apply, one_apply]
  by_cases hi : (i : ℕ) < 3
  · by_cases hj : (j : ℕ) < 3
    · simp only [dif_pos hi, dif_pos hj]
      have heq : (⟨(i : ℕ), hi⟩ : Fin 3) = ⟨(j : ℕ), hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simp only [heq]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

private lemma padMat_mul {K : Type} [Field K] (n : ℕ) (hn : 3 ≤ n)
    (A B : Matrix (Fin 3) (Fin 3) K) :
    padMat n hn (A * B) = padMat n hn A * padMat n hn B := by
  ext i j
  simp only [padMat, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 3
  · by_cases hj : (j : ℕ) < 3
    · simp only [dif_pos hi, dif_pos hj]
      let f : Fin 3 → Fin n := fun k => ⟨k.1, lt_of_lt_of_le k.2 hn⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hsub : Finset.image f Finset.univ ⊆ Finset.univ := Finset.subset_univ _
      symm
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => hf h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [f, k.2]
      · intro k _ hk
        have hnot : ¬ (k : ℕ) < 3 := by
          intro hlt
          apply hk
          rw [Finset.mem_image]
          exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
    · simp only [dif_pos hi, dif_neg hj]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (k : ℕ) < 3
      · simp [hk]
      · simp [hk]
  · simp only [dif_neg hi]
    symm
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · simp

private lemma padMat_prod {K : Type} [Field K] (n : ℕ) (hn : 3 ≤ n)
    (l : List (Matrix (Fin 3) (Fin 3) K)) :
    (l.map (padMat n hn)).prod = padMat n hn l.prod := by
  induction l with
  | nil => simp [padMat_one]
  | cons A t ih => simp only [List.map_cons, List.prod_cons, ih, padMat_mul]

private lemma padMat_injective {K : Type} [Field K] (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (padMat (K := K) n hn) := by
  intro A B h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K =>
    M ⟨i.1, lt_of_lt_of_le i.2 hn⟩ ⟨j.1, lt_of_lt_of_le j.2 hn⟩) h
  simpa [padMat, i.2, j.2] using hij

private lemma countable_free_in_H (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 3 ≤ n) :
    ∃ s : ℕ → Matrix (Fin n) (Fin n) K,
      (∀ k : ℕ, IsMirror (s k)) ∧
      ∀ w : List ℕ, w ≠ [] → w.IsChain (· ≠ ·) → (w.map s).prod ≠ 1 := by
  refine ⟨fun k => padMat n hn (sMat K k), fun k => padMat_isMirror n hn (sMat_isMirror K k), ?_⟩
  intro w hne hch heq
  have hprod : (w.map (fun k => padMat n hn (sMat K k))).prod =
      padMat n hn (w.map (sMat K)).prod := by
    have hmap : w.map (fun k => padMat n hn (sMat K k)) =
        (w.map (sMat K)).map (padMat n hn) := by simp [List.map_map]
    rw [hmap, padMat_prod]
  rw [hprod, ← padMat_one (K := K) n hn] at heq
  exact sMat_free K w hne hch (padMat_injective n hn heq)

/-! ### Part 5: Arbitrary alphabets and exact dimension threshold `3 ≤ n` -/

private lemma isChain_map_of_injOn {α β : Type*} {f : α → β} :
    ∀ {w : List α}, w.IsChain (· ≠ ·) →
      (∀ x ∈ w, ∀ y ∈ w, f x = f y → x = y) →
      (w.map f).IsChain (· ≠ ·) := by
  intro w
  induction w with
  | nil => intro _ _; simp
  | cons a t ih =>
    cases t with
    | nil => intro _ _; exact List.isChain_singleton (f a)
    | cons b t' =>
      intro hch hinj
      have hab : a ≠ b := List.IsChain.rel hch
      have hfab : f a ≠ f b := fun h =>
        hab (hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h)
      refine List.IsChain.cons_cons hfab (ih hch.tail ?_)
      intro x hx y hy hxy
      exact hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy

private lemma no_universal_relation (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : 3 ≤ n)
    (α : Type) (w : List α) (hne : w ≠ []) (hch : w.IsChain (· ≠ ·)) :
    ∃ φ : α → Matrix (Fin n) (Fin n) K,
      (∀ a : α, IsMirror (φ a)) ∧ (w.map φ).prod ≠ 1 := by
  classical
  obtain ⟨s, hs_mir, hs_free⟩ := countable_free_in_H K n hn
  refine ⟨fun a => s (w.idxOf a), fun a => hs_mir _, ?_⟩
  have hmap : w.map (fun a => s (w.idxOf a)) = (w.map w.idxOf).map s := by simp [List.map_map]
  rw [hmap]
  refine hs_free (w.map w.idxOf) (by simpa using hne) (isChain_map_of_injOn hch ?_)
  intro x hx y hy hidx
  have h1 : w[w.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := List.getElem_idxOf _
  have h2 : w[w.idxOf y]'(List.idxOf_lt_length_of_mem hy) = y := List.getElem_idxOf _
  rw [← h1, ← h2]
  congr 1

private lemma mirror_fin1_eq_neg_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : IsMirror A) :
    A = -1 := by
  obtain ⟨v, hv, rfl⟩ := hA
  have hv0 : v 0 * v 0 = 1 := by simpa [dotProduct] using hv
  ext i j
  fin_cases i; fin_cases j
  simp [vecMulVec_apply, one_apply, hv0]
  ring

end OMA.S_mo_303848_c2

open OMA.S_mo_303848_c2

theorem OMA.solution : type_of% @OMA.S_mo_303848_c2.main := by
  refine ⟨⟨part1a, fun p _ n => part1b p n⟩, ?_, ?_, ?_⟩
  · intro K _ _ n hn
    exact countable_free_in_H K n hn
  · intro K _ _ n hn α w hne hch
    exact no_universal_relation K n hn α w hne hch
  · intro n
    constructor
    · intro h
      by_contra hlt
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨φ, hmir, _⟩ := h (Fin 1) [0] (by simp) (List.isChain_singleton 0)
        obtain ⟨v, hv, _⟩ := hmir 0
        simp [dotProduct] at hv
      · have hch : ([0, 1] : List (Fin 2)).IsChain (· ≠ ·) :=
          List.IsChain.cons_cons (by decide) (List.isChain_singleton 1)
        obtain ⟨φ, hmir, hne⟩ := h (Fin 2) [0, 1] (by simp) hch
        apply hne
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mirror_fin1_eq_neg_one (hmir 0), mirror_fin1_eq_neg_one (hmir 1), neg_mul_neg]
      · have hch : ([0, 1, 2, 0, 1, 2] : List (Fin 3)).IsChain (· ≠ ·) :=
          List.IsChain.cons_cons (by decide)
            (List.IsChain.cons_cons (by decide)
              (List.IsChain.cons_cons (by decide)
                (List.IsChain.cons_cons (by decide)
                  (List.IsChain.cons_cons (by decide) (List.isChain_singleton 2)))))
        obtain ⟨φ, hmir, hne⟩ := h (Fin 3) [0, 1, 2, 0, 1, 2] (by simp) hch
        apply hne
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq := part1a (φ 0) (φ 1) (φ 2) (hmir 0) (hmir 1) (hmir 2)
        simpa only [mul_assoc] using heq
    · intro hn α w hne hch
      exact no_universal_relation ℝ n hn α w hne hch
