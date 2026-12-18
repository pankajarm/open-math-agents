import OMAStatements.S_mo_283498
import Mathlib
-- Credit: @pankajarm
-- Proof of the mo-283498 statement (sextic resolvent rings), written from first principles.

namespace OMA.S_mo_283498.Pf

open OMA.S_mo_283498

theorem finSumAux_eq (n : Nat) (f : Fin n → Int) : ∀ (k : Nat) (h : k ≤ n),
    finSumAux k n h f = ∑ i : Fin k, f (Fin.castLE h i)
  | 0, _ => by simp [finSumAux]
  | k + 1, h => by
    rw [finSumAux, finSumAux_eq n f k, Fin.sum_univ_castSucc]
    rfl

theorem fs_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  unfold finSum; rw [finSumAux_eq]; rfl

theorem skipIdx_eq {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i = p.succAbove i := by
  unfold skipIdx Fin.succAbove
  ext
  split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def]; try omega)

theorem sign_eq (j : Nat) : (if j % 2 = 0 then (1:Int) else -1) = (-1) ^ j := by
  rcases Nat.even_or_odd j with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]

theorem det_eq : ∀ (n : Nat) (A : Fin n → Fin n → Int), matDet n A = (Matrix.of A).det
  | 0, A => by simp [matDet]
  | n + 1, A => by
    rw [matDet, fs_eq, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [det_eq n, sign_eq]
    congr 1




theorem stdB {n : Nat} (i j : Fin n) : stdBasis i j = if j = i then 1 else 0 := rfl

theorem ringMul_eq {n : Nat} (R : RankRing n) (x y : Fin n → Int) (k : Fin n) :
    ringMul R x y k = ∑ i, ∑ j, x i * y j * R.c i j k := by
  simp [ringMul, fs_eq]

theorem ringMul_stdR {n : Nat} (R : RankRing n) (x : Fin n → Int) (i k : Fin n) :
    ringMul R x (stdBasis i) k = ∑ a, x a * R.c a i k := by
  rw [ringMul_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [stdB]

theorem ringMul_expR {n : Nat} (R : RankRing n) (x y : Fin n → Int) (k : Fin n) :
    ringMul R x y k = ∑ l, y l * ringMul R x (stdBasis l) k := by
  rw [ringMul_eq]
  simp only [ringMul_stdR, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem ringMul_std2 {n : Nat} (R : RankRing n) (i j k : Fin n) :
    ringMul R (stdBasis i) (stdBasis j) k = R.c i j k := by
  rw [ringMul_stdR]; simp [stdB]

/-- trace vector -/
def tv {n : Nat} (R : RankRing n) (a : Fin n) : Int := ∑ i, R.c a i i

theorem trace_eq {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    ringTrace R x = ∑ a, x a * tv R a := by
  simp only [ringTrace, fs_eq, ringMul_stdR, tv, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem gram_eq {n : Nat} (R : RankRing n) (a b : Fin n) :
    gramMatrix R a b = ∑ m, R.c a b m * tv R m := by
  rw [gramMatrix, trace_eq]; simp [ringMul_std2]

theorem trace_mul {n : Nat} (R : RankRing n) (u v : Fin n → Int) :
    ringTrace R (ringMul R u v) = ∑ a, ∑ b, u a * v b * gramMatrix R a b := by
  simp only [trace_eq, ringMul_eq, gram_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem matVec_eq {m n : Nat} (M : Fin m → Fin n → Int) (v : Fin n → Int) (i : Fin m) :
    matVec M v i = ∑ j, M i j * v j := by simp [matVec, fs_eq]

theorem matVec_std {n : Nat} (M : Fin n → Fin n → Int) (i l : Fin n) :
    matVec M (stdBasis i) l = M l i := by
  rw [matVec_eq]; simp [stdB]

/-- left multiplication matrix -/
def Lm {n : Nat} (R : RankRing n) (x : Fin n → Int) : Matrix (Fin n) (Fin n) Int :=
  Matrix.of fun k i => ringMul R x (stdBasis i) k

theorem Lm_trace {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    (Lm R x).trace = ringTrace R x := by
  simp [Lm, Matrix.trace, ringTrace, fs_eq]

theorem Lm_intertwine {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) (x : Fin n → Int) :
    Matrix.of e.mat * Lm R₁ x = Lm R₂ (matVec e.mat x) * Matrix.of e.mat := by
  ext k i
  have h := congrFun (e.map_mul x (stdBasis i)) k
  rw [matVec_eq] at h
  simp only [Matrix.mul_apply, Lm, Matrix.of_apply]
  rw [h, ringMul_expR]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matVec_std]; ring

theorem trace_pres {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) (x : Fin n → Int) :
    ringTrace R₁ x = ringTrace R₂ (matVec e.mat x) := by
  have hd : (Matrix.of e.mat).det ≠ 0 := by rw [← det_eq]; exact e.det_ne_zero
  rw [← Lm_trace, ← Lm_trace]
  set A := Matrix.of e.mat
  have h1 : A.adjugate * A = A.det • (1 : Matrix (Fin n) (Fin n) Int) := Matrix.adjugate_mul A
  have h2 : A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) Int) := Matrix.mul_adjugate A
  have key : A.det * (Lm R₁ x).trace = A.det * (Lm R₂ (matVec e.mat x)).trace := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.trace_smul]
    have e1 : A.det • Lm R₁ x = A.adjugate * (A * Lm R₁ x) := by
      rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul]
    have e2 : A.det • Lm R₂ (matVec e.mat x) = A * (A.adjugate * Lm R₂ (matVec e.mat x)) := by
      rw [← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.one_mul]
    rw [e1, e2, Lm_intertwine, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact mul_left_cancel₀ hd key

theorem gram_rel {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) :
    Matrix.of (gramMatrix R₁) =
      Matrix.transpose (Matrix.of e.mat) * Matrix.of (gramMatrix R₂) * Matrix.of e.mat := by
  ext i j
  have h : gramMatrix R₁ i j = ringTrace R₂ (matVec e.mat (ringMul R₁ (stdBasis i) (stdBasis j))) :=
    trace_pres e _
  rw [Matrix.of_apply, h, e.map_mul, trace_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, matVec_std,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem part1a (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂) :
    ringDisc R₁ = matDet n e.mat * matDet n e.mat * ringDisc R₂ := by
  simp only [ringDisc, det_eq]
  rw [gram_rel e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

section content
variable {n : Nat} (R : RankRing (n + 1)) (hR : R.one = stdBasis 0) (k : Int)
include hR

theorem c0l (j m : Fin (n + 1)) : R.c 0 j m = if m = j then 1 else 0 := by
  have h := R.one_mul j m
  rw [hR, fs_eq] at h
  rw [← h]; simp [stdB]

theorem c0r (j m : Fin (n + 1)) : R.c j 0 m = if m = j then 1 else 0 := by
  rw [R.c_comm]; exact c0l R hR j m

omit hR

theorem csL0 (j m : Fin (n + 1)) : contentStruct R k 0 j m = if m = j then 1 else 0 := by
  simp [contentStruct]

theorem csR0 (i m : Fin (n + 1)) : contentStruct R k i 0 m = if m = i then 1 else 0 := by
  cases i using Fin.cases <;> simp [contentStruct]

theorem csSSZ (i j : Fin n) :
    contentStruct R k i.succ j.succ 0 = k * k * R.c i.succ j.succ 0 := by
  simp [contentStruct]

theorem csSSS (i j m : Fin n) :
    contentStruct R k i.succ j.succ m.succ = k * R.c i.succ j.succ m.succ := by
  simp [contentStruct]

theorem cs_comm (i j m : Fin (n + 1)) : contentStruct R k i j m = contentStruct R k j i m := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [contentStruct, R.c_comm]

include hR

theorem cs_assoc (i j l q : Fin (n + 1)) :
    ∑ m, contentStruct R k i j m * contentStruct R k m l q =
      ∑ m, contentStruct R k i m q * contentStruct R k j l m := by
  cases i using Fin.cases with
  | zero => simp [csL0, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | succ i =>
  cases j using Fin.cases with
  | zero => simp [csR0, csL0, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | succ j =>
  cases l using Fin.cases with
  | zero => simp [csR0, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  | succ l =>
  have hA := R.c_assoc i.succ j.succ l.succ q
  simp only [fs_eq] at hA
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hA
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [c0l R hR, c0r R hR] at hA
  simp only [csL0, csR0, csSSZ]
  cases q using Fin.cases with
  | zero =>
    have h0l : (0 : Fin (n+1)) ≠ l.succ := (Fin.succ_ne_zero l).symm
    have h0i : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp only [csSSZ, csSSS, h0l, h0i, if_false, mul_zero, zero_mul, zero_add] at hA ⊢
    have e1 : ∀ m : Fin n, k * R.c i.succ j.succ m.succ * (k * k * R.c m.succ l.succ 0) =
        k * k * k * (R.c i.succ j.succ m.succ * R.c m.succ l.succ 0) := fun m => by ring
    have e2 : ∀ m : Fin n, k * k * R.c i.succ m.succ 0 * (k * R.c j.succ l.succ m.succ) =
        k * k * k * (R.c i.succ m.succ 0 * R.c j.succ l.succ m.succ) := fun m => by ring
    simp only [e1, e2, ← Finset.mul_sum, hA]
  | succ q =>
    simp only [csSSS] at hA ⊢
    have e1 : ∀ m : Fin n, k * R.c i.succ j.succ m.succ * (k * R.c m.succ l.succ q.succ) =
        k * k * (R.c i.succ j.succ m.succ * R.c m.succ l.succ q.succ) := fun m => by ring
    have e2 : ∀ m : Fin n, k * R.c i.succ m.succ q.succ * (k * R.c j.succ l.succ m.succ) =
        k * k * (R.c i.succ m.succ q.succ * R.c j.succ l.succ m.succ) := fun m => by ring
    simp only [e1, e2, ← Finset.mul_sum]
    linear_combination (k * k) * hA

/-- the content-k ring -/
def RcRing : RankRing (n + 1) where
  c := contentStruct R k
  one := stdBasis 0
  c_comm := cs_comm R k
  c_assoc := fun i j l m => by
    simp only [fs_eq]; exact cs_assoc R hR k i j l m
  one_mul := fun j m => by
    rw [fs_eq]; simp [stdB, csL0]

/-- scaling vector -/
def dv (m : Fin (n + 1)) : Int := if m = 0 then 1 else k

theorem csd (a b m : Fin (n + 1)) :
    contentStruct R k a b m * dv k m = dv k a * dv k b * R.c a b m := by
  cases a using Fin.cases with
  | zero => rw [csL0, c0l R hR]; by_cases h : m = b <;> simp [h, dv]
  | succ a =>
  cases b using Fin.cases with
  | zero => rw [csR0, c0r R hR]; by_cases h : m = a.succ <;> simp [h, dv]
  | succ b =>
  cases m using Fin.cases with
  | zero => rw [csSSZ]; simp [dv]; try ring
  | succ m => rw [csSSS]; simp [dv]; try ring

theorem tvc (m : Fin (n + 1)) : tv (RcRing R hR k) m = dv k m * tv R m := by
  show ∑ i, contentStruct R k m i i = _
  cases m using Fin.cases with
  | zero => simp [tv, csL0, c0l R hR, dv]
  | succ m =>
    rw [tv, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (0 : Fin (n+1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
    simp [csR0, c0r R hR, csSSS, dv, Finset.mul_sum, h0]

theorem gramc (a b : Fin (n + 1)) :
    gramMatrix (RcRing R hR k) a b = dv k a * dv k b * gramMatrix R a b := by
  rw [gram_eq, gram_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tvc R hR]
  show contentStruct R k a b m * _ = _
  rw [← mul_assoc, csd R hR]; ring

theorem discc : ringDisc (RcRing R hR k) = k ^ (2 * n) * ringDisc R := by
  simp only [ringDisc, det_eq]
  have hM : Matrix.of (gramMatrix (RcRing R hR k)) =
      Matrix.diagonal (dv k) * Matrix.of (gramMatrix R) * Matrix.diagonal (dv k) := by
    ext a b
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, gramc R hR]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [dv, Fin.succ_ne_zero, pow_mul]
  ring

end content

theorem matMul_of {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i k; simp [matMul, fs_eq, Matrix.mul_apply]

theorem matT_of {m n : Nat} (A : Fin m → Fin n → Int) :
    Matrix.of (matTranspose A) = (Matrix.of A).transpose := by ext; rfl

theorem matId_of (n : Nat) : Matrix.of (matId n) = 1 := by
  ext i j; simp [matId, Matrix.one_apply]

theorem skew5_rw (A : Fin 5 → Fin 5 → Int) (h : IsSkew5 A) :
    A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0 ∧ A 4 4 = 0 ∧
    A 1 0 = -A 0 1 ∧ A 2 0 = -A 0 2 ∧ A 3 0 = -A 0 3 ∧ A 4 0 = -A 0 4 ∧
    A 2 1 = -A 1 2 ∧ A 3 1 = -A 1 3 ∧ A 4 1 = -A 1 4 ∧
    A 3 2 = -A 2 3 ∧ A 4 2 = -A 2 4 ∧ A 4 3 = -A 3 4 := by
  obtain ⟨hd, ha⟩ := h
  exact ⟨hd 0, hd 1, hd 2, hd 3, hd 4, ha 1 0, ha 2 0, ha 3 0, ha 4 0, ha 2 1, ha 3 1, ha 4 1,
    ha 3 2, ha 4 2, ha 4 3⟩

theorem skew4_rw (A : Fin 4 → Fin 4 → Int) (h : IsSkew4 A) :
    A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 ∧ A 3 3 = 0 ∧
    A 1 0 = -A 0 1 ∧ A 2 0 = -A 0 2 ∧ A 3 0 = -A 0 3 ∧
    A 2 1 = -A 1 2 ∧ A 3 1 = -A 1 3 ∧
    A 3 2 = -A 2 3 := by
  obtain ⟨hd, ha⟩ := h
  exact ⟨hd 0, hd 1, hd 2, hd 3, ha 1 0, ha 2 0, ha 3 0, ha 2 1, ha 3 1, ha 3 2⟩

theorem pf4 (B : Fin 4 → Fin 4 → Int) (hB : IsSkew4 B) : matDet 4 B = pfaffian4 B * pfaffian4 B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := skew4_rw B hB
  rw [det_eq, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, pfaffian4]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

theorem pfker (A : Fin 5 → Fin 5 → Int) (hA : IsSkew5 A) (i : Fin 5) :
    finSum (fun j => A i j * pfaffianVec5 A j) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := skew5_rw A hA
  rw [fs_eq]
  fin_cases i <;>
  simp [Fin.sum_univ_five, pfaffianVec5, pfaffian4, matMinor, skipIdx,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> ring

theorem actGL4_skew (g4 : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) :
    IsBhargavaQuadruple (actGL4 g4 Q) := by
  intro k
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp [actGL4, fs_eq, (hQ _).1 i]
  · simp only [actGL4, fs_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hQ l).2 i j]; ring

theorem actSL5_skew (g5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) :
    IsBhargavaQuadruple (actSL5 g5 Q) := by
  intro k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := skew5_rw (Q k) (hQ k)
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [actSL5, matMul, matTranspose, fs_eq, Fin.sum_univ_five,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    ring
  · simp only [actSL5, matMul, matTranspose, fs_eq, Fin.sum_univ_five,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    ring

theorem actGL4_id (Q : BhargavaQuadruple) : actGL4 (matId 4) Q = Q := by
  funext k i j; simp [actGL4, matId, fs_eq]

theorem actSL5_id (Q : BhargavaQuadruple) : actSL5 (matId 5) Q = Q := by
  funext k
  apply Matrix.of.injective
  simp only [actSL5, matMul_of, matT_of, matId_of]
  simp

theorem actGL4_comp (g4 h4 : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) :
    actGL4 g4 (actGL4 h4 Q) = actGL4 (matMul g4 h4) Q := by
  funext k i j
  simp only [actGL4, matMul, fs_eq, Fin.sum_univ_four]
  ring

theorem actSL5_comp (g5 h5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) :
    actSL5 g5 (actSL5 h5 Q) = actSL5 (matMul g5 h5) Q := by
  funext k
  apply Matrix.of.injective
  simp only [actSL5, matMul_of, matT_of, Matrix.transpose_mul, Matrix.mul_assoc]

theorem act_comm (g4 : Fin 4 → Fin 4 → Int) (g5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) :
    actGL4 g4 (actSL5 g5 Q) = actSL5 g5 (actGL4 g4 Q) := by
  funext k i j
  simp only [actGL4, actSL5, matMul, matTranspose, fs_eq, Fin.sum_univ_four, Fin.sum_univ_five]
  ring

theorem pairSign_anti (a b : Fin 5) : pairSign b a = -pairSign a b := by
  unfold pairSign
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp [h, Nat.not_lt.mpr h.le]
  · simp [h]
  · simp [h, Nat.not_lt.mpr h.le]

theorem pairSign_self (a : Fin 5) : pairSign a a = 0 := by simp [pairSign]

theorem lc12 (a b c d e : Fin 5) : leviCivita5 b a c d e = -leviCivita5 a b c d e := by
  unfold leviCivita5; rw [pairSign_anti a b]; ring
theorem lc34 (a b c d e : Fin 5) : leviCivita5 a b d c e = -leviCivita5 a b c d e := by
  unfold leviCivita5; rw [pairSign_anti c d]; ring
theorem lc45 (a b c d e : Fin 5) : leviCivita5 a b c e d = -leviCivita5 a b c d e := by
  unfold leviCivita5; rw [pairSign_anti d e]; ring
theorem lcaa (a c d e : Fin 5) : leviCivita5 a a c d e = 0 := by
  unfold leviCivita5; rw [pairSign_self]; ring
theorem lccc (a b c e : Fin 5) : leviCivita5 a b c c e = 0 := by
  unfold leviCivita5; rw [pairSign_self]; ring
theorem lcdd (a b c d : Fin 5) : leviCivita5 a b c d d = 0 := by
  unfold leviCivita5; rw [pairSign_self]; ring
theorem lcce (a b c d : Fin 5) : leviCivita5 a b c d c = 0 := by
  unfold leviCivita5; rw [pairSign_self]; ring

theorem sum_pairs (G : Fin 5 → Fin 5 → Int) :
    finSum (fun p : Fin 5 => finSum (fun q : Fin 5 => if p.val < q.val then G p q else 0)) =
      G 0 1 + G 0 2 + G 0 3 + G 0 4 + G 1 2 + G 1 3 + G 1 4 + G 2 3 + G 2 4 + G 3 4 := by
  simp [fs_eq, Fin.sum_univ_five]; ring

theorem sum_triples (F : Fin 5 → Fin 5 → Fin 5 → Int) :
    finSum (fun i : Fin 5 => finSum (fun j : Fin 5 => finSum (fun k : Fin 5 =>
      if i.val < j.val ∧ j.val < k.val then F i j k else 0))) =
      F 0 1 2 + F 0 1 3 + F 0 1 4 + F 0 2 3 + F 0 2 4 + F 0 3 4 + F 1 2 3 + F 1 2 4 +
        F 1 3 4 + F 2 3 4 := by
  simp [fs_eq, Fin.sum_univ_five]; ring

theorem fs_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by simp [fs_eq]

theorem q2r_alt (Q : BhargavaQuadruple) : IsAltTrilinear5to4 (quadrupleToResolvent Q) := by
  refine ⟨fun i k r => ?_, fun i j r => ?_, fun i j r => ?_, fun i j k r => ?_, fun i j k r => ?_⟩
  · simp [quadrupleToResolvent, lccc, fs_zero]
  · simp [quadrupleToResolvent, lcdd, fs_zero]
  · simp [quadrupleToResolvent, lcce, fs_zero]
  · simp only [quadrupleToResolvent, fs_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [lc34]; split_ifs <;> ring
  · simp only [quadrupleToResolvent, fs_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [lc45]; split_ifs <;> ring

theorem r2q_skew (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) :
    IsBhargavaQuadruple (resolventToQuadruple f) := by
  intro r
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · simp [resolventToQuadruple, lcaa, fs_zero]
  · simp only [resolventToQuadruple, fs_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [lc12]; split_ifs <;> ring

theorem skew_ext (A B : Fin 5 → Fin 5 → Int) (hA : IsSkew5 A) (hB : IsSkew5 B)
    (h : ∀ p q : Fin 5, p < q → A p q = B p q) : A = B := by
  funext p q
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact h p q hpq
  · rw [hA.1, hB.1]
  · rw [hA.2, hB.2, h q p hpq]

theorem alt_ext (F G : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int)
    (hF : IsAltTrilinear5to4 F) (hG : IsAltTrilinear5to4 G)
    (hs : ∀ i j k : Fin 5, i < j → j < k → ∀ r, F i j k r = G i j k r) : F = G := by
  obtain ⟨hF1, hF2, hF3, hF4, hF5⟩ := hF
  obtain ⟨hG1, hG2, hG3, hG4, hG5⟩ := hG
  funext i j k r
  rcases lt_trichotomy i j with hij | hij | hij <;>
  rcases lt_trichotomy j k with hjk | hjk | hjk <;>
  rcases lt_trichotomy i k with hik | hik | hik <;>
  first
   | (subst hij; rw [hF1, hG1])
   | (subst hjk; rw [hF2, hG2])
   | (subst hik; rw [hF3, hG3])
   | exact hs i j k (by assumption) (by assumption) r
   | rw [hF5 i k j, hG5 i k j, hs i k j (by assumption) (by assumption) r]
   | rw [hF4 j i k, hG4 j i k, hs j i k (by assumption) (by assumption) r]
   | rw [hF5 i k j, hF4 k i j, hG5 i k j, hG4 k i j, hs k i j (by assumption) (by assumption) r]
   | rw [hF4 j i k, hF5 j k i, hG4 j i k, hG5 j k i, hs j k i (by assumption) (by assumption) r]
   | rw [hF4 j i k, hF5 j k i, hF4 k j i, hG4 j i k, hG5 j k i, hG4 k j i,
        hs k j i (by assumption) (by assumption) r]
   | (exfalso; simp only [Fin.lt_def] at *; omega)

theorem hodge1 (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) :
    resolventToQuadruple (quadrupleToResolvent Q) = Q := by
  funext r
  apply skew_ext _ _ (r2q_skew _ r) (hQ r)
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp at hpq <;>
  simp only [resolventToQuadruple, quadrupleToResolvent, sum_triples, sum_pairs] <;>
  simp [leviCivita5, pairSign]

theorem hodge2 (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) (hf : IsAltTrilinear5to4 f) :
    quadrupleToResolvent (resolventToQuadruple f) = f := by
  apply alt_ext _ _ (q2r_alt _) hf
  intro i j k hij hjk r
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hjk <;>
  simp only [resolventToQuadruple, quadrupleToResolvent, sum_triples, sum_pairs] <;>
  simp [leviCivita5, pairSign]
/-- explicit fundamental resolvent polynomials -/
def phiP (r : Fin 5) (x y z : Fin 6 → Int) : Int :=
  ![
    (-(x 1)*(y 2)*(z 4) + (x 1)*(y 4)*(z 2) + (x 1)*(y 4)*(z 5) - (x 1)*(y 5)*(z 4) + (x 2)*(y 1)*(z 4) - (x 2)*(y 4)*(z 1) - (x 2)*(y 4)*(z 5) + (x 2)*(y 5)*(z 4) - (x 4)*(y 1)*(z 2) - (x 4)*(y 1)*(z 5) + (x 4)*(y 2)*(z 1) + (x 4)*(y 2)*(z 5) + (x 4)*(y 5)*(z 1) - (x 4)*(y 5)*(z 2) + (x 5)*(y 1)*(z 4) - (x 5)*(y 2)*(z 4) - (x 5)*(y 4)*(z 1) + (x 5)*(y 4)*(z 2)),
    (-(x 1)*(y 2)*(z 3) - (x 1)*(y 2)*(z 5) + (x 1)*(y 3)*(z 2) + (x 1)*(y 3)*(z 5) + (x 1)*(y 5)*(z 2) - (x 1)*(y 5)*(z 3) + (x 2)*(y 1)*(z 3) + (x 2)*(y 1)*(z 5) - (x 2)*(y 3)*(z 1) - (x 2)*(y 5)*(z 1) - (x 3)*(y 1)*(z 2) - (x 3)*(y 1)*(z 5) + (x 3)*(y 2)*(z 1) + (x 3)*(y 5)*(z 1) - (x 5)*(y 1)*(z 2) + (x 5)*(y 1)*(z 3) + (x 5)*(y 2)*(z 1) - (x 5)*(y 3)*(z 1)),
    (-(x 1)*(y 3)*(z 4) - (x 1)*(y 3)*(z 5) + (x 1)*(y 4)*(z 3) + (x 1)*(y 5)*(z 3) + (x 3)*(y 1)*(z 4) + (x 3)*(y 1)*(z 5) - (x 3)*(y 4)*(z 1) - (x 3)*(y 4)*(z 5) - (x 3)*(y 5)*(z 1) + (x 3)*(y 5)*(z 4) - (x 4)*(y 1)*(z 3) + (x 4)*(y 3)*(z 1) + (x 4)*(y 3)*(z 5) - (x 4)*(y 5)*(z 3) - (x 5)*(y 1)*(z 3) + (x 5)*(y 3)*(z 1) - (x 5)*(y 3)*(z 4) + (x 5)*(y 4)*(z 3)),
    ((x 1)*(y 2)*(z 3) + (x 1)*(y 2)*(z 4) + (x 1)*(y 2)*(z 5) - (x 1)*(y 3)*(z 2) + (x 1)*(y 3)*(z 4) - (x 1)*(y 4)*(z 2) - (x 1)*(y 4)*(z 3) - (x 1)*(y 4)*(z 5) - (x 1)*(y 5)*(z 2) + (x 1)*(y 5)*(z 4) - (x 2)*(y 1)*(z 3) - (x 2)*(y 1)*(z 4) - (x 2)*(y 1)*(z 5) + (x 2)*(y 3)*(z 1) + (x 2)*(y 3)*(z 4) + (x 2)*(y 3)*(z 5) + (x 2)*(y 4)*(z 1) - (x 2)*(y 4)*(z 3) + (x 2)*(y 5)*(z 1) - (x 2)*(y 5)*(z 3) + (x 3)*(y 1)*(z 2) - (x 3)*(y 1)*(z 4) - (x 3)*(y 2)*(z 1) - (x 3)*(y 2)*(z 4) - (x 3)*(y 2)*(z 5) + (x 3)*(y 4)*(z 1) + (x 3)*(y 4)*(z 2) + (x 3)*(y 4)*(z 5) + (x 3)*(y 5)*(z 2) - (x 3)*(y 5)*(z 4) + (x 4)*(y 1)*(z 2) + (x 4)*(y 1)*(z 3) + (x 4)*(y 1)*(z 5) - (x 4)*(y 2)*(z 1) + (x 4)*(y 2)*(z 3) - (x 4)*(y 3)*(z 1) - (x 4)*(y 3)*(z 2) - (x 4)*(y 3)*(z 5) - (x 4)*(y 5)*(z 1) + (x 4)*(y 5)*(z 3) + (x 5)*(y 1)*(z 2) - (x 5)*(y 1)*(z 4) - (x 5)*(y 2)*(z 1) + (x 5)*(y 2)*(z 3) - (x 5)*(y 3)*(z 2) + (x 5)*(y 3)*(z 4) + (x 5)*(y 4)*(z 1) - (x 5)*(y 4)*(z 3)),
    (-(x 2)*(y 3)*(z 4) - (x 2)*(y 3)*(z 5) + (x 2)*(y 4)*(z 3) + (x 2)*(y 4)*(z 5) + (x 2)*(y 5)*(z 3) - (x 2)*(y 5)*(z 4) + (x 3)*(y 2)*(z 4) + (x 3)*(y 2)*(z 5) - (x 3)*(y 4)*(z 2) - (x 3)*(y 5)*(z 2) - (x 4)*(y 2)*(z 3) - (x 4)*(y 2)*(z 5) + (x 4)*(y 3)*(z 2) + (x 4)*(y 5)*(z 2) - (x 5)*(y 2)*(z 3) + (x 5)*(y 2)*(z 4) + (x 5)*(y 3)*(z 2) - (x 5)*(y 4)*(z 2))] r

theorem delta_eq (r : Fin 5) (x y z : Fin 6 → Int) :
    synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) =
      16 * phiP r x y z := by
  fin_cases r <;>
  simp [synthemeDet, syntheme, det3, matVec_eq, Fin.sum_univ_six, embedSWMat, phiP] <;> ring

theorem phi_eq (r : Fin 5) (x y z : Fin 6 → Int) :
    splitFundamentalResolvent x y z r = phiP r x y z := by
  rw [splitFundamentalResolvent, delta_eq]; omega

theorem disc5 : ringDisc splitQuintic = 1 := by decide
/-- explicit gram matrix of S_W -/
def gSW : Fin 6 → Fin 6 → Int :=
  ![![6, 4, 4, 4, 4, 4], ![4, 8, 4, 4, 4, 8], ![4, 4, 8, 4, 4, 8], ![4, 4, 4, 8, 4, 8],
    ![4, 4, 4, 4, 8, 8], ![4, 8, 8, 8, 8, 16]]

theorem gram6 : gramMatrix splitSextic = matId 6 := by
  funext i j; revert i j; decide

theorem gramSW : gramMatrix splitSexticResolvent = gSW := by
  funext i j; revert i j; decide

theorem disc6 : ringDisc splitSextic = 1 := by
  rw [ringDisc, gram6]; decide
theorem discSW : ringDisc splitSexticResolvent = 4096 := by
  rw [ringDisc, gramSW]; decide

/-- the embedding of S_W -/
def embSW : RingEmbedding splitSexticResolvent splitSextic where
  mat := embedSWMat
  det_ne_zero := by decide
  map_one := by funext i; fin_cases i <;> decide
  map_mul := fun x y => by
    funext k
    fin_cases k <;>
    simp [matVec_eq, ringMul_eq, Fin.sum_univ_six, embedSWMat, splitSextic,
      splitSexticResolvent, swStruct] <;> ring

theorem detSW : matDet 6 embedSWMat = 64 := by decide

/-- explicit edge predicate -/
abbrev edgeE (r : Fin 5) (u v : Fin 6) : Prop :=
  ((u = (syntheme r).1.1 ∧ v = (syntheme r).1.2) ∨ (u = (syntheme r).1.2 ∧ v = (syntheme r).1.1)) ∨
  ((u = (syntheme r).2.1.1 ∧ v = (syntheme r).2.1.2) ∨
    (u = (syntheme r).2.1.2 ∧ v = (syntheme r).2.1.1)) ∨
  ((u = (syntheme r).2.2.1 ∧ v = (syntheme r).2.2.2) ∨
    (u = (syntheme r).2.2.2 ∧ v = (syntheme r).2.2.1))

theorem edge_iff (r : Fin 5) (u v : Fin 6) : edgeInSyntheme r u v ↔ edgeE r u v := Iff.rfl

instance edgeDec (r : Fin 5) (u v : Fin 6) : Decidable (edgeInSyntheme r u v) :=
  decidable_of_iff _ (edge_iff r u v).symm

theorem edge_part : ∀ u v : Fin 6, u ≠ v →
    ∃ r : Fin 5, edgeInSyntheme r u v ∧ ∀ r' : Fin 5, edgeInSyntheme r' u v → r' = r := by
  decide

theorem synDet_eq (r : Fin 5) (x y z : Fin 6 → Int) :
    synthemeDet r x y z = det3
      (x (syntheme r).1.1 - x (syntheme r).1.2) (x (syntheme r).2.1.1 - x (syntheme r).2.1.2)
      (x (syntheme r).2.2.1 - x (syntheme r).2.2.2)
      (y (syntheme r).1.1 - y (syntheme r).1.2) (y (syntheme r).2.1.1 - y (syntheme r).2.1.2)
      (y (syntheme r).2.2.1 - y (syntheme r).2.2.2)
      (z (syntheme r).1.1 - z (syntheme r).1.2) (z (syntheme r).2.1.1 - z (syntheme r).2.1.2)
      (z (syntheme r).2.2.1 - z (syntheme r).2.2.2) := rfl

theorem syn_distinct : ∀ r : Fin 5,
    (syntheme r).1.1 ≠ (syntheme r).1.2 ∧ (syntheme r).1.1 ≠ (syntheme r).2.1.1 ∧
    (syntheme r).1.1 ≠ (syntheme r).2.1.2 ∧ (syntheme r).1.1 ≠ (syntheme r).2.2.1 ∧
    (syntheme r).1.1 ≠ (syntheme r).2.2.2 ∧
    (syntheme r).1.2 ≠ (syntheme r).2.1.1 ∧ (syntheme r).1.2 ≠ (syntheme r).2.1.2 ∧
    (syntheme r).1.2 ≠ (syntheme r).2.2.1 ∧ (syntheme r).1.2 ≠ (syntheme r).2.2.2 ∧
    (syntheme r).2.1.1 ≠ (syntheme r).2.1.2 ∧ (syntheme r).2.1.1 ≠ (syntheme r).2.2.1 ∧
    (syntheme r).2.1.1 ≠ (syntheme r).2.2.2 ∧
    (syntheme r).2.1.2 ≠ (syntheme r).2.2.1 ∧ (syntheme r).2.1.2 ≠ (syntheme r).2.2.2 ∧
    (syntheme r).2.2.1 ≠ (syntheme r).2.2.2 := by decide

theorem perm_det (a1 b1 a2 b2 a3 b3 p1 q1 p2 q2 p3 q3 : Fin 6)
    (h1 : ((p1 = a1 ∧ q1 = b1) ∨ (p1 = b1 ∧ q1 = a1)) ∨ ((p1 = a2 ∧ q1 = b2) ∨ (p1 = b2 ∧ q1 = a2)) ∨
      ((p1 = a3 ∧ q1 = b3) ∨ (p1 = b3 ∧ q1 = a3)))
    (h2 : ((p2 = a1 ∧ q2 = b1) ∨ (p2 = b1 ∧ q2 = a1)) ∨ ((p2 = a2 ∧ q2 = b2) ∨ (p2 = b2 ∧ q2 = a2)) ∨
      ((p2 = a3 ∧ q2 = b3) ∨ (p2 = b3 ∧ q2 = a3)))
    (h3 : ((p3 = a1 ∧ q3 = b1) ∨ (p3 = b1 ∧ q3 = a1)) ∨ ((p3 = a2 ∧ q3 = b2) ∨ (p3 = b2 ∧ q3 = a2)) ∨
      ((p3 = a3 ∧ q3 = b3) ∨ (p3 = b3 ∧ q3 = a3)))
    (d12 : p1 ≠ p2) (d13 : p1 ≠ q2) (d14 : q1 ≠ p2) (d15 : q1 ≠ q2)
    (d21 : p1 ≠ p3) (d22 : p1 ≠ q3) (d23 : q1 ≠ p3) (d24 : q1 ≠ q3)
    (d31 : p2 ≠ p3) (d32 : p2 ≠ q3) (d33 : q2 ≠ p3) (d34 : q2 ≠ q3) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ x y z : Fin 6 → Int,
      det3 (x p1 - x q1) (x p2 - x q2) (x p3 - x q3)
        (y p1 - y q1) (y p2 - y q2) (y p3 - y q3)
        (z p1 - z q1) (z p2 - z q2) (z p3 - z q3) =
      s * det3 (x a1 - x b1) (x a2 - x b2) (x a3 - x b3)
        (y a1 - y b1) (y a2 - y b2) (y a3 - y b3)
        (z a1 - z b1) (z a2 - z b2) (z a3 - z b3) := by
  rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  rcases h2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  rcases h3 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  first
   | contradiction
   | (refine ⟨1, Or.inl rfl, fun x y z => ?_⟩; unfold det3; ring1)
   | (refine ⟨-1, Or.inr rfl, fun x y z => ?_⟩; unfold det3; ring1)
/-- build a Perm6 -/
def mkP (f g : Fin 6 → Fin 6) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) : Perm6 :=
  ⟨f, g, h1, h2⟩

theorem trans6 (i j : Fin 6) : ∃ σ : Perm6, PreservesSynthemes σ ∧ σ.toFun i = j := by
  fin_cases i <;> fin_cases j
  · exact ⟨mkP ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![1, 0, 2, 5, 4, 3] ![1, 0, 2, 5, 4, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![2, 0, 1, 4, 5, 3] ![1, 2, 0, 5, 3, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![3, 0, 1, 5, 2, 4] ![1, 2, 4, 0, 5, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![4, 0, 1, 2, 3, 5] ![1, 2, 3, 4, 0, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![5, 0, 1, 3, 4, 2] ![1, 2, 5, 3, 4, 0] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![1, 0, 2, 5, 4, 3] ![1, 0, 2, 5, 4, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 2, 1, 3, 5, 4] ![0, 2, 1, 3, 5, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 3, 1, 4, 2, 5] ![0, 2, 4, 1, 3, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 4, 1, 5, 3, 2] ![0, 2, 5, 4, 1, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 5, 1, 2, 4, 3] ![0, 2, 3, 5, 4, 1] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![1, 2, 0, 5, 3, 4] ![2, 0, 1, 4, 5, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 2, 1, 3, 5, 4] ![0, 2, 1, 3, 5, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 3, 4, 5, 2] ![0, 1, 5, 2, 3, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 4, 5, 2, 3] ![0, 1, 4, 5, 2, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 5, 2, 3, 4] ![0, 1, 3, 4, 5, 2] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![1, 2, 4, 0, 5, 3] ![3, 0, 1, 5, 2, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 2, 4, 1, 3, 5] ![0, 3, 1, 4, 2, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 5, 2, 3, 4] ![0, 1, 3, 4, 5, 2] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 3, 4, 5, 2] ![0, 1, 5, 2, 3, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 4, 5, 2, 3] ![0, 1, 4, 5, 2, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![1, 2, 3, 4, 0, 5] ![4, 0, 1, 2, 3, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 2, 5, 4, 1, 3] ![0, 4, 1, 5, 3, 2] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 4, 5, 2, 3] ![0, 1, 4, 5, 2, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 5, 2, 3, 4] ![0, 1, 3, 4, 5, 2] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 3, 4, 5, 2] ![0, 1, 5, 2, 3, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![1, 2, 5, 3, 4, 0] ![5, 0, 1, 3, 4, 2] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 2, 3, 5, 4, 1] ![0, 5, 1, 2, 4, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 3, 4, 5, 2] ![0, 1, 5, 2, 3, 4] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 4, 5, 2, 3] ![0, 1, 4, 5, 2, 3] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 5, 2, 3, 4] ![0, 1, 3, 4, 5, 2] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩
  · exact ⟨mkP ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5] (by decide) (by decide), by unfold PreservesSynthemes; decide, rfl⟩

theorem phi_anti1 (x y z : Fin 6 → Int) (r : Fin 5) :
    splitFundamentalResolvent y x z r = -splitFundamentalResolvent x y z r := by
  rw [phi_eq, phi_eq]; fin_cases r <;> simp [phiP] <;> ring

theorem phi_anti2 (x y z : Fin 6 → Int) (r : Fin 5) :
    splitFundamentalResolvent x z y r = -splitFundamentalResolvent x y z r := by
  rw [phi_eq, phi_eq]; fin_cases r <;> simp [phiP] <;> ring

theorem phi_e0 (y z : Fin 6 → Int) (r : Fin 5) :
    splitFundamentalResolvent (stdBasis 0) y z r = 0 := by
  rw [phi_eq]; fin_cases r <;> simp [phiP, stdB]

theorem phi_sum (x y z : Fin 6 → Int) : finSum (splitFundamentalResolvent x y z) = 0 := by
  rw [fs_eq, Fin.sum_univ_five]; simp only [phi_eq]; simp [phiP]; ring

theorem phi_surj (v : Fin 5 → Int) (hv : finSum v = 0) :
    ∃ (a b c d : Int), ∀ r : Fin 5,
      v r = a * splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r +
            b * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r +
            c * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r +
            d * splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r := by
  refine ⟨v 0, v 1, -v 1 - v 2, -v 4, fun r => ?_⟩
  rw [fs_eq, Fin.sum_univ_five] at hv
  simp only [phi_eq]
  fin_cases r <;> simp [phiP, stdB] <;> linarith

theorem half (a b : Int) (h : (a - b) % 2 = 0) : ∃ u, a = b + 2 * u ∧ (a - b) / 2 = u :=
  ⟨(a - b) / 2, by omega, rfl⟩

theorem par2 (a b c : Int) (ha : (a - c) % 2 = 0) (hb : (b - c) % 2 = 0) : (a - b) % 2 = 0 := by
  omega

theorem sw_inv (σ : Perm6) (x : Fin 6 → Int) (hx : inHyperplaneSubring (fun _ => true) x) :
    inHyperplaneSubring (fun _ => true) (fun i => x (σ.toFun i)) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun i => ?_, ?_⟩
  · exact par2 _ _ _ (h1 _) (h1 _)
  · have hs : ∑ i, x (σ.toFun i) = ∑ i, x i :=
      Equiv.sum_comp ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩ x
    rw [Fin.sum_univ_six, Fin.sum_univ_six] at hs
    simp only [fs_eq, Fin.sum_univ_five, if_true] at h2 ⊢
    have f1 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl
    have f2 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := rfl
    have f3 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := rfl
    have f4 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := rfl
    have f5 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := rfl
    rw [f1, f2, f3, f4, f5] at h2 ⊢
    obtain ⟨u1, hu1, eu1⟩ := half _ _ (h1 1)
    obtain ⟨u2, hu2, eu2⟩ := half _ _ (h1 2)
    obtain ⟨u3, hu3, eu3⟩ := half _ _ (h1 3)
    obtain ⟨u4, hu4, eu4⟩ := half _ _ (h1 4)
    obtain ⟨u5, hu5, eu5⟩ := half _ _ (h1 5)
    obtain ⟨w, hw, -⟩ := half _ _ (h1 (σ.toFun 0))

    obtain ⟨v1, hv1, ev1⟩ := half (x (σ.toFun 1)) (x (σ.toFun 0)) (par2 _ _ _ (h1 _) (h1 _))
    obtain ⟨v2, hv2, ev2⟩ := half (x (σ.toFun 2)) (x (σ.toFun 0)) (par2 _ _ _ (h1 _) (h1 _))
    obtain ⟨v3, hv3, ev3⟩ := half (x (σ.toFun 3)) (x (σ.toFun 0)) (par2 _ _ _ (h1 _) (h1 _))
    obtain ⟨v4, hv4, ev4⟩ := half (x (σ.toFun 4)) (x (σ.toFun 0)) (par2 _ _ _ (h1 _) (h1 _))
    obtain ⟨v5, hv5, ev5⟩ := half (x (σ.toFun 5)) (x (σ.toFun 0)) (par2 _ _ _ (h1 _) (h1 _))
    rw [eu1, eu2, eu3, eu4, eu5] at h2
    rw [ev1, ev2, ev3, ev4, ev5]
    rw [hu1, hu2, hu3, hu4, hu5, hv1, hv2, hv3, hv4, hv5, hw] at hs
    clear h1 eu1 eu2 eu3 eu4 eu5 ev1 ev2 ev3 ev4 ev5 hu1 hu2 hu3 hu4 hu5 hv1 hv2 hv3 hv4 hv5 hw
    omega

theorem sw_int (σ : Perm6) (hσ : PreservesSynthemes σ) (r : Fin 5) :
    ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ x y z : Fin 6 → Int,
      synthemeDet r' (fun i => x (σ.invFun i)) (fun i => y (σ.invFun i))
        (fun i => z (σ.invFun i)) = s * synthemeDet r x y z := by
  obtain ⟨r', hr'⟩ := hσ r
  have hE : ∀ a b, edgeInSyntheme r' a b → edgeInSyntheme r (σ.invFun a) (σ.invFun b) := by
    intro a b h; rw [hr', σ.right_inv, σ.right_inv]; exact h
  have hinj : ∀ a b, a ≠ b → σ.invFun a ≠ σ.invFun b := by
    intro a b h h'; apply h; have := congrArg σ.toFun h'; rwa [σ.right_inv, σ.right_inv] at this
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := syn_distinct r'
  have e1 : edgeInSyntheme r' (syntheme r').1.1 (syntheme r').1.2 :=
    (edge_iff _ _ _).2 (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have e2 : edgeInSyntheme r' (syntheme r').2.1.1 (syntheme r').2.1.2 :=
    (edge_iff _ _ _).2 (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  have e3 : edgeInSyntheme r' (syntheme r').2.2.1 (syntheme r').2.2.2 :=
    (edge_iff _ _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨s, hs, hdet⟩ := perm_det (syntheme r).1.1 (syntheme r).1.2 (syntheme r).2.1.1
    (syntheme r).2.1.2 (syntheme r).2.2.1 (syntheme r).2.2.2 _ _ _ _ _ _
    (hE _ _ e1) (hE _ _ e2) (hE _ _ e3)
    (hinj _ _ d2) (hinj _ _ d3) (hinj _ _ d6) (hinj _ _ d7)
    (hinj _ _ d4) (hinj _ _ d5) (hinj _ _ d8) (hinj _ _ d9)
    (hinj _ _ d11) (hinj _ _ d12) (hinj _ _ d13) (hinj _ _ d14)
  exact ⟨r', s, hs, fun x y z => hdet x y z⟩

theorem part4a (dR dS : Int) (h : dS = (16 * dR) ^ 3) : (∃ k : Int, dS = k ^ 3) ∧ (4096 : Int) ∣ dS :=
  ⟨⟨16 * dR, h⟩, ⟨dR ^ 3, by rw [h]; ring⟩⟩

theorem nt_iff (m : Int) (hm : m ≠ 0) :
    (∃ dR : Int, m * m = (16 * dR) ^ 3) ↔ ∃ t : Nat, t > 0 ∧ m.natAbs = 64 * t ^ 3 := by
  constructor
  · rintro ⟨dR, h⟩
    set w := 16 * dR with hw
    have h2 : w ^ 2 ∣ m ^ 2 := ⟨w, by rw [sq, h]; ring⟩
    obtain ⟨s, hs⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp h2
    have hw0 : w ≠ 0 := by rintro hw0; rw [hw0, zero_mul] at hs; exact hm hs
    have hws : w = s ^ 2 := by
      have : w ^ 2 * w = w ^ 2 * s ^ 2 := by rw [← pow_succ, ← h, hs]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hw0) this
    have h16 : (4 : Int) ^ 2 ∣ s ^ 2 := ⟨dR, by rw [← hws, hw]; ring⟩
    obtain ⟨u, hu⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp h16
    have hmu : m = 64 * u ^ 3 := by rw [hs, hws, hu]; ring
    have hu0 : u ≠ 0 := by rintro rfl; apply hm; rw [hmu]; ring
    refine ⟨u.natAbs, Int.natAbs_pos.mpr hu0, ?_⟩
    rw [hmu, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  · rintro ⟨t, -, ht⟩
    refine ⟨(t : Int) ^ 2, ?_⟩
    rw [← Int.natAbs_mul_self' m, ht]
    push_cast; ring

theorem part4b (S : RankRing 6) (e : RingEmbedding S splitSextic) :
    (∃ dR : Int, ringDisc S = (16 * dR) ^ 3) ↔
      (∃ t : Nat, t > 0 ∧ Int.natAbs (matDet 6 e.mat) = 64 * t ^ 3) := by
  rw [part1a 6 S splitSextic e, disc6, mul_one]
  exact nt_iff _ e.det_ne_zero

/-- structure constants of Z + a Z^6 -/
def scS (a : Int) (i j k : Fin 6) : Int :=
  if i.val = 0 then (if k = j then 1 else 0)
  else if j.val = 0 then (if k = i then 1 else 0)
  else if i = j ∧ j = k then a else 0

/-- Z + 2 Z^6 -/
def S2r : RankRing 6 where
  c := scS 2
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

/-- Z + 4 Z^6 -/
def S4r : RankRing 6 where
  c := scS 4
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

/-- embedding matrix of Z + a Z^6 -/
def emA (a : Int) : Fin 6 → Fin 6 → Int :=
  fun row col => if col.val = 0 then 1 else if row = col then a else 0

theorem detA2 : matDet 6 (emA 2) = 32 := by decide
theorem detA4 : matDet 6 (emA 4) = 1024 := by decide

/-- embedding of Z + 2 Z^6 -/
def emb2 : RingEmbedding S2r splitSextic where
  mat := emA 2
  det_ne_zero := by rw [detA2]; decide
  map_one := by funext i; fin_cases i <;> decide
  map_mul := fun x y => by
    funext k
    fin_cases k <;>
    simp [matVec_eq, ringMul_eq, Fin.sum_univ_six, emA, splitSextic, S2r, scS] <;> ring

/-- embedding of Z + 4 Z^6 -/
def emb4 : RingEmbedding S4r splitSextic where
  mat := emA 4
  det_ne_zero := by rw [detA4]; decide
  map_one := by funext i; fin_cases i <;> decide
  map_mul := fun x y => by
    funext k
    fin_cases k <;>
    simp [matVec_eq, ringMul_eq, Fin.sum_univ_six, emA, splitSextic, S4r, scS] <;> ring

theorem disc2 : ringDisc S2r = 1024 := by
  rw [part1a 6 S2r splitSextic emb2, disc6]; show matDet 6 (emA 2) * matDet 6 (emA 2) * 1 = 1024
  rw [detA2]; norm_num

theorem disc4 : ringDisc S4r = 1048576 := by
  rw [part1a 6 S4r splitSextic emb4, disc6]; show matDet 6 (emA 4) * matDet 6 (emA 4) * 1 = 1048576
  rw [detA4]; norm_num

theorem no_cube256 (d : Int) (h : d ^ 3 = 256) : False := by
  have hd : 0 < d := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg d]
  rcases le_or_gt d 6 with h6 | h6
  · interval_cases d <;> norm_num at h
  · nlinarith [sq_nonneg d]

theorem part4c :
    (¬ ∃ dR : Int, ringDisc splitSextic = (16 * dR) ^ 3) ∧
      (∃ S2 : RankRing 6, (∃ e : RingEmbedding S2 splitSextic, matDet 6 e.mat = 32) ∧
        ringDisc S2 = 1024 ∧ ¬ ∃ dR : Int, ringDisc S2 = (16 * dR) ^ 3) ∧
      (∃ S4 : RankRing 6, (∃ e : RingEmbedding S4 splitSextic, matDet 6 e.mat = 1024) ∧
        ringDisc S4 = 1048576 ∧ (4096 : Int) ∣ ringDisc S4 ∧
        ¬ ∃ dR : Int, ringDisc S4 = (16 * dR) ^ 3) := by
  refine ⟨?_, ⟨S2r, ⟨emb2, detA2⟩, disc2, ?_⟩, ⟨S4r, ⟨emb4, detA4⟩, disc4, ?_, ?_⟩⟩
  · rintro ⟨d, h⟩; rw [disc6] at h
    have : (1 : Int) = 4096 * d ^ 3 := by rw [h]; ring
    omega
  · rintro ⟨d, h⟩; rw [disc2] at h
    have : (1024 : Int) = 4096 * d ^ 3 := by rw [h]; ring
    omega
  · rw [disc4]; norm_num
  · rintro ⟨d, h⟩; rw [disc4] at h
    have : d ^ 3 = 256 := by
      have : (1048576 : Int) = 4096 * d ^ 3 := by rw [h]; ring
      omega
    exact no_cube256 d this

theorem c_decomp (c : Fin 5 → Bool) : c = ![c 0, c 1, c 2, c 3, c 4] := by
  funext i; fin_cases i <;> rfl

theorem p5_one (c : Fin 5 → Bool) : inHyperplaneSubring c (fun _ => 1) := by
  refine ⟨fun i => by simp, ?_⟩
  simp [fs_eq]

theorem prod_half (a b a0 b0 : Int) (ha : (a - a0) % 2 = 0) (hb : (b - b0) % 2 = 0) :
    (a * b - a0 * b0) % 2 = 0 ∧
    (a * b - a0 * b0) / 2 = a0 * ((b - b0) / 2) + b0 * ((a - a0) / 2) +
      2 * (((a - a0) / 2) * ((b - b0) / 2)) := by
  obtain ⟨u, hu, eu⟩ := half _ _ ha
  obtain ⟨v, hv, ev⟩ := half _ _ hb
  rw [eu, ev]
  have : a * b - a0 * b0 = 2 * (a0 * v + b0 * u + 2 * (u * v)) := by rw [hu, hv]; ring
  rw [this]
  exact ⟨by simp, by rw [Int.mul_ediv_cancel_left _ two_ne_zero]⟩

theorem sum_half (a b a0 b0 : Int) (ha : (a - a0) % 2 = 0) (hb : (b - b0) % 2 = 0) :
    (a + b - (a0 + b0)) % 2 = 0 ∧
    (a + b - (a0 + b0)) / 2 = (a - a0) / 2 + (b - b0) / 2 := by
  constructor <;> omega

theorem p5_closed (c : Fin 5 → Bool) (x y : Fin 6 → Int) (hx : inHyperplaneSubring c x)
    (hy : inHyperplaneSubring c y) :
    inHyperplaneSubring c (fun i => x i + y i) ∧ inHyperplaneSubring c (fun i => x i * y i) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [fs_eq] at hx2 hy2
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hx2
  obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hy2
  refine ⟨⟨fun i => (sum_half _ _ _ _ (hx1 i) (hy1 i)).1, ?_⟩,
    ⟨fun i => (prod_half _ _ _ _ (hx1 i) (hy1 i)).1, ?_⟩⟩
  · rw [fs_eq]
    have : ∀ i : Fin 5, (if c i then (x i.succ + y i.succ - (x 0 + y 0)) / 2 else 0) =
        (if c i then (x i.succ - x 0) / 2 else 0) + (if c i then (y i.succ - y 0) / 2 else 0) := by
      intro i; split_ifs
      · exact (sum_half _ _ _ _ (hx1 _) (hy1 _)).2
      · simp
    simp only [this, Finset.sum_add_distrib, ha, hb]
    omega
  · rw [fs_eq]
    have : ∀ i : Fin 5, (if c i then (x i.succ * y i.succ - x 0 * y 0) / 2 else 0) =
        x 0 * (if c i then (y i.succ - y 0) / 2 else 0) +
        y 0 * (if c i then (x i.succ - x 0) / 2 else 0) +
        2 * (if c i then ((x i.succ - x 0) / 2) * ((y i.succ - y 0) / 2) else 0) := by
      intro i; split_ifs
      · exact (prod_half _ _ _ _ (hx1 _) (hy1 _)).2
      · simp
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
    rw [show x 0 * (2 * b) + y 0 * (2 * a) +
        2 * ∑ i : Fin 5, (if c i then ((x i.succ - x 0) / 2) * ((y i.succ - y 0) / 2) else 0) =
        2 * (x 0 * b + y 0 * a +
        ∑ i : Fin 5, (if c i then ((x i.succ - x 0) / 2) * ((y i.succ - y 0) / 2) else 0)) by ring]
    simp

set_option maxHeartbeats 8000000 in
theorem p5_det_b : ∀ (b0 b1 b2 b3 b4 : Bool) (p : Fin 5), ![b0, b1, b2, b3, b4] p = true →
    Int.natAbs (matDet 6 (hyperplaneBasisMat ![b0, b1, b2, b3, b4] p)) = 64 := by
  intro b0 b1 b2 b3 b4 p hp
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> fin_cases p <;> simp at hp <;>
    decide +kernel

theorem p5_det (c : Fin 5 → Bool) (p : Fin 5) (hp : c p = true) :
    Int.natAbs (matDet 6 (hyperplaneBasisMat c p)) = 64 := by
  rw [c_decomp c] at hp ⊢; exact p5_det_b _ _ _ _ _ p hp

set_option maxHeartbeats 8000000 in
theorem p5_vec_b (b0 b1 b2 b3 b4 : Bool) (p : Fin 5) (hp : ![b0, b1, b2, b3, b4] p = true)
    (v : Fin 6 → Int) :
    inHyperplaneSubring ![b0, b1, b2, b3, b4] (matVec (hyperplaneBasisMat ![b0, b1, b2, b3, b4] p) v) := by
  refine ⟨fun i => ?_, ?_⟩ <;>
  fin_cases p <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at hp
  all_goals first
    | (fin_cases i <;> simp [matVec_eq, hyperplaneBasisMat, Fin.sum_univ_six] <;> omega)
    | (simp [matVec_eq, hyperplaneBasisMat, Fin.sum_univ_six, fs_eq, Fin.sum_univ_five]; omega)

set_option maxHeartbeats 8000000 in
theorem p5_bad (b0 b1 b2 b3 b4 : Bool)
    (h : ∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
      inHyperplaneSubring ![b0, b1, b2, b3, b4] x → inHyperplaneSubring ![b0, b1, b2, b3, b4] y →
      inHyperplaneSubring ![b0, b1, b2, b3, b4] z → 16 ∣ synthemeDet r x y z) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 1 ![0, 0, 0, 0, 2, 0] ![0, 0, 2, 0, 0, 0] ![0, 2, 0, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 0, 0] ![0, 2, 0, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 0] ![0, 2, 0, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 2] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 2, 0] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 2] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 2, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 1 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 2, 2, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 1 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 2] ![0, 0, 2, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 2, 0] ![0, 2, 0, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 2] ![0, 2, 0, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ![0, 2, 0, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 1 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 1 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 2] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 2, 0] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 2] ![0, 0, 2, 0, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 2, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 2] ![0, 0, 0, 2, 0, 0] ![0, 0, 2, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 0, 2] ![0, 0, 0, 0, 2, 0] ![0, 2, 0, 2, 0, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 0 ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 2, 0, 2] ![0, 2, 0, 0, 0, 2] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · refine absurd (h 1 ![0, 0, 0, 0, 0, 2] ![0, 0, 2, 0, 2, 0] ![0, 2, 0, 0, 2, 0] ?_ ?_ ?_) ?_ <;>
      first | decide | (unfold inHyperplaneSubring; decide)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sw_param (x : Fin 6 → Int) (hx : inHyperplaneSubring (fun _ => true) x) :
    ∃ v : Fin 6 → Int, matVec embedSWMat v = x := by
  obtain ⟨h1, h2⟩ := hx
  simp only [fs_eq, Fin.sum_univ_five, if_true] at h2
  have f1 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl
  have f2 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := rfl
  have f3 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := rfl
  have f4 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := rfl
  have f5 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := rfl
  rw [f1, f2, f3, f4, f5] at h2
  obtain ⟨u1, hu1, eu1⟩ := half _ _ (h1 1)
  obtain ⟨u2, hu2, eu2⟩ := half _ _ (h1 2)
  obtain ⟨u3, hu3, eu3⟩ := half _ _ (h1 3)
  obtain ⟨u4, hu4, eu4⟩ := half _ _ (h1 4)
  obtain ⟨u5, hu5, eu5⟩ := half _ _ (h1 5)
  rw [eu1, eu2, eu3, eu4, eu5] at h2
  refine ⟨![x 0, u2, u3, u4, u5, (u1 - u2 - u3 - u4 - u5) / 2], ?_⟩
  funext k
  fin_cases k <;> simp [matVec_eq, embedSWMat, Fin.sum_univ_six] <;> omega

theorem p5_iff (c : Fin 5 → Bool) :
    (∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
      inHyperplaneSubring c x → inHyperplaneSubring c y → inHyperplaneSubring c z →
      16 ∣ synthemeDet r x y z) ↔ (∀ i : Fin 5, c i = true) := by
  constructor
  · intro h
    rw [c_decomp c] at h
    obtain ⟨k0, k1, k2, k3, k4⟩ := p5_bad _ _ _ _ _ h
    intro i; fin_cases i
    exacts [k0, k1, k2, k3, k4]
  · intro hall r x y z hx hy hz
    have hc : c = fun _ => true := funext hall
    subst hc
    obtain ⟨vx, rfl⟩ := sw_param x hx
    obtain ⟨vy, rfl⟩ := sw_param y hy
    obtain ⟨vz, rfl⟩ := sw_param z hz
    rw [delta_eq]; exact dvd_mul_right 16 _

theorem p5_vec (c : Fin 5 → Bool) (p : Fin 5) (hp : c p = true) (v : Fin 6 → Int) :
    inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v) := by
  rw [c_decomp c] at hp ⊢; exact p5_vec_b _ _ _ _ _ p hp v

theorem unimod (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂)
    (h : matDet n e.mat = 1 ∨ matDet n e.mat = -1) : ringDisc R₁ = ringDisc R₂ := by
  rw [part1a n R₁ R₂ e]; rcases h with h | h <;> rw [h] <;> ring

end OMA.S_mo_283498.Pf

open OMA.S_mo_283498 OMA.S_mo_283498.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_283498.main := by
  refine ⟨part1a, unimod, fun n R hR k => ⟨RcRing R hR k, rfl, rfl, discc R hR k⟩, ?_, pf4, pfker,
    fun Q hQ => ⟨q2r_alt Q, hodge1 Q hQ⟩, fun f hf => ⟨r2q_skew f, hodge2 f hf⟩,
    ⟨disc5, disc6, discSW, by rw [discSW, disc5]; norm_num, ⟨embSW, rfl, detSW⟩⟩, edge_part,
    ⟨fun r x y z => by rw [delta_eq]; exact dvd_mul_right _ _,
      fun x y z r => ⟨phi_anti1 x y z r, phi_anti2 x y z r, phi_e0 y z r⟩, phi_sum, phi_surj⟩,
    ⟨trans6, fun σ hσ => ⟨fun x hx => sw_inv σ x hx, fun r => sw_int σ hσ r⟩⟩,
    part4a, part4b, part4c, fun c p hp => ⟨⟨p5_one c, fun x y hx hy => p5_closed c x y hx hy,
      p5_det c p hp, fun v => p5_vec c p hp v⟩, p5_iff c⟩⟩
  intro g4 h4 g5 h5 Q
  exact ⟨fun hQ => actGL4_skew g4 Q hQ, fun hQ => actSL5_skew g5 Q hQ, actGL4_id Q, actSL5_id Q,
    actGL4_comp g4 h4 Q, actSL5_comp g5 h5 Q, act_comm g4 g5 Q⟩
