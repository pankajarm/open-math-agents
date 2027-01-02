import OMAStatements.S_oeis_a071304_c2
import Mathlib

-- Edition of oeis-a071304. Lines up to the end of the copied helper namespace are the merged
-- parent proof proofs/oeis-a071304.lean, with its namespace renamed and its final theorem turned
-- into parent_main; the closing lemmas add Alekseyev's determinant-one description of the entry.

/-!
Proof of the recurrence a(n+1) = a(n) * b(n+1) of OEIS A071304 (orthogonal matrices over Z/5Z).

The argument works over any finite field K in which 2 is invertible. Write O(n) for the set of
n x n matrices M with M Mᵀ = 1 and S(n) for the unit vectors of Kⁿ.
* The first row of an orthogonal matrix is a unit vector.
* For every unit vector v there is an orthogonal R whose first row is v: the reflection along
  e - v when (e - v)·(e - v) is nonzero, and minus the reflection along e + v otherwise (the two
  norms add up to 4, which is nonzero). Right multiplication by R maps the orthogonal matrices with
  first row e bijectively onto those with first row v.
* The orthogonal matrices with first row e are exactly the block matrices diag(1, A) with A in
  O(n), since the first column is then forced to be e as well.
Hence |O(n+1)| = |S(n+1)| |O(n)|. Over Z/5Z, |S(1)| = 2, so |O(n)| is even for n >= 1, and
a(n+1) = |O(n+1)|/2 = (|O(n)|/2) b(n+1) = a(n) b(n+1).
-/
namespace OMA.Helpers71304c2

open Matrix

open Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Orthogonal `n x n` matrices. -/
def oG (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset (Matrix (Fin n) (Fin n) K) :=
  Finset.univ.filter (fun M => M * Mᵀ = 1)

/-- Unit vectors. -/
def sph (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset (Fin n → K) :=
  Finset.univ.filter (fun x => x ⬝ᵥ x = 1)

/-- The reflection along `w`. -/
def o_refl {m : ℕ} (w : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem o_refl_transpose {m : ℕ} (w : Fin m → K) : (o_refl w)ᵀ = o_refl w := by
  simp [o_refl, transpose_sub, transpose_smul]

theorem o_refl_orth {m : ℕ} (w : Fin m → K) (hw : w ⬝ᵥ w ≠ 0) : o_refl w * (o_refl w)ᵀ = 1 := by
  rw [o_refl_transpose]
  have hV : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  set c : K := 2 / (w ⬝ᵥ w) with hc
  have hcc : c * c * (w ⬝ᵥ w) = 2 * c := by rw [hc]; field_simp
  unfold o_refl
  rw [← hc, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hV, smul_smul,
    hcc]
  rw [two_mul, add_smul]
  abel

theorem o_refl_row0 {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1)
    (hw : (Pi.single 0 1 - v) ⬝ᵥ (Pi.single 0 1 - v) ≠ 0) :
    o_refl (Pi.single 0 1 - v) 0 = v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hww : (e - v) ⬝ᵥ (e - v) = 2 * (1 - v 0) := by
    simp only [sub_dotProduct, dotProduct_sub, hee, hev, hve, hv]; ring
  have h1 : (1 : K) - v 0 ≠ 0 := by
    intro h; apply hw; rw [hww, h, mul_zero]
  have hw0 : (e - v) 0 = 1 - v 0 := by simp [he]
  funext j
  simp only [o_refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hww, hw0]
  have key : 2 / (2 * (1 - v 0)) * ((1 - v 0) * (e - v) j) = (e - v) j := by
    field_simp
  rw [key]
  by_cases hj : j = 0
  · subst hj; simp [he]
  · simp [he, hj, Ne.symm hj]

theorem o_refl_row0' {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1)
    (hw : (Pi.single 0 1 + v) ⬝ᵥ (Pi.single 0 1 + v) ≠ 0) :
    o_refl (Pi.single 0 1 + v) 0 = -v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hww : (e + v) ⬝ᵥ (e + v) = 2 * (1 + v 0) := by
    simp only [add_dotProduct, dotProduct_add, hee, hev, hve, hv]; ring
  have h1 : (1 : K) + v 0 ≠ 0 := by
    intro h; apply hw; rw [hww, h, mul_zero]
  have hw0 : (e + v) 0 = 1 + v 0 := by simp [he]
  funext j
  simp only [o_refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hww, hw0]
  have key : 2 / (2 * (1 + v 0)) * ((1 + v 0) * (e + v) j) = (e + v) j := by
    field_simp
  rw [key]
  by_cases hj : j = 0
  · subst hj; simp [he]
  · simp [he, hj, Ne.symm hj]

theorem o_row_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) (i : Fin m) : (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, vecMul, dotProduct]

theorem o_one_row {m : ℕ} (i : Fin m) : (1 : Matrix (Fin m) (Fin m) K) i = Pi.single i 1 := by
  funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem o_trans_exists {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1) :
    ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) K, R * Rᵀ = 1 ∧ R 0 = v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hsum : (e - v) ⬝ᵥ (e - v) + (e + v) ⬝ᵥ (e + v) = 4 := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hee, hev, hve, hv]
    ring
  by_cases hw : (e - v) ⬝ᵥ (e - v) = 0
  · have hu : (e + v) ⬝ᵥ (e + v) ≠ 0 := by
      rw [hw, zero_add] at hsum; rw [hsum]
      intro h4; apply h2
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this] at h4
      exact (mul_self_eq_zero.1 h4)
    refine ⟨-o_refl (e + v), ?_, ?_⟩
    · rw [transpose_neg, neg_mul_neg]; exact o_refl_orth _ hu
    · rw [show (-o_refl (e + v)) 0 = -(o_refl (e + v) 0) from rfl, o_refl_row0' h2 v hv hu, neg_neg]
  · exact ⟨o_refl (e - v), o_refl_orth _ hw, o_refl_row0 h2 v hv hw⟩


theorem o_fiber_eq {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1) :
    ((oG K (n + 1)).filter (fun M => M 0 = v)).card =
      ((oG K (n + 1)).filter (fun M => M 0 = Pi.single 0 1)).card := by
  obtain ⟨R, hR, hR0⟩ := o_trans_exists h2 v hv
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
  apply Finset.card_nbij' (fun M => M * Rᵀ) (fun M => M * R)
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR',
        Matrix.one_mul, hM1]
    · rw [o_row_mul, hM2, ← hR0, ← o_row_mul, hR, o_one_row]
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul, hM1]
    · rw [o_row_mul, hM2, single_vecMul, one_smul, ← hR0]; rfl
  · intro M _
    simp only
    rw [Matrix.mul_assoc, hR', Matrix.mul_one]
  · intro M _
    simp only
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]


/-- The block matrix `diag(1, A)`. -/
def bext {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons (1 : K) (0 : Fin n → K)) (fun i => Fin.cons (0 : K) (A i)))

omit [Fintype K] [DecidableEq K] in
theorem bext_00 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : bext A 0 0 = 1 := by simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_0s {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : bext A 0 j.succ = 0 := by
  simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_s0 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : bext A i.succ 0 = 0 := by
  simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_ss {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : bext A i.succ j.succ = A i j := by
  simp [bext]

theorem o_block_card {n : ℕ} :
    ((oG K (n + 1)).filter (fun M => M 0 = Pi.single 0 1)).card = (oG K n).card := by
  have col0 : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K, M * Mᵀ = 1 → M 0 = Pi.single 0 1 →
      ∀ i : Fin n, M i.succ 0 = 0 := by
    intro M h1 h2 i
    have := congrFun (congrFun h1 i.succ) 0
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply, h2, Matrix.one_apply, Fin.succ_ne_zero, if_false] at this
    simpa [Pi.single_apply] using this
  apply Finset.card_nbij' (fun M => M.submatrix Fin.succ Fin.succ) bext
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨h1, h2⟩ := hM
    ext i j
    have := congrFun (congrFun h1 i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    simp only [transpose_apply, col0 M h1 h2, zero_mul, zero_add, Matrix.one_apply,
      Fin.succ_inj] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa using this
  · intro A hA
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bext_00, bext_0s]
      · simp [bext_00, bext_0s, bext_s0, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
      · simp [bext_00, bext_0s, bext_s0, Matrix.one_apply, Fin.succ_ne_zero i']
      · have := congrFun (congrFun hA i') j'
        rw [Matrix.mul_apply] at this
        simp only [transpose_apply] at this
        simp [bext_s0, bext_ss, this, Matrix.one_apply]
    · funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bext_00]
      · simp [bext_0s, Pi.single_apply, Fin.succ_ne_zero j']
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨h1, h2⟩ := hM
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [bext_00, h2]; simp
    · rw [bext_0s, h2]; simp [Pi.single_apply, Fin.succ_ne_zero j']
    · rw [bext_s0, col0 M h1 h2 i']
    · rw [bext_ss]; rfl
  · intro A _
    ext i j
    simp [bext_ss]

theorem oG_succ {n : ℕ} (h2 : (2 : K) ≠ 0) :
    (oG K (n + 1)).card = (sph K (n + 1)).card * (oG K n).card := by
  have H : ∀ M ∈ oG K (n + 1), M 0 ∈ sph K (n + 1) := by
    intro M hM
    simp only [oG, sph, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    have := congrFun (congrFun hM 0) 0
    rw [Matrix.mul_apply] at this
    simpa [dotProduct] using this
  rw [Finset.card_eq_sum_card_fiberwise H]
  have : ∀ v ∈ sph K (n + 1), ((oG K (n + 1)).filter (fun M => M 0 = v)).card = (oG K n).card := by
    intro v hv
    simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [o_fiber_eq h2 v hv, o_block_card]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]


theorem oG_even (h2 : (2 : K) ≠ 0) (hs : 2 ∣ (sph K 1).card) :
    ∀ n : ℕ, 1 ≤ n → 2 ∣ (oG K n).card := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [oG_succ h2]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact Dvd.dvd.mul_right hs _
    · exact Dvd.dvd.mul_left (ih h) _

theorem p5_ncard_a (n : ℕ) : {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard =
    (@oG (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩) _ _ n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [oG]

theorem p5_ncard_b (n : ℕ) : {x : Fin n → ZMod 5 | (∑ i : Fin n, (x i) ^ 2) = 1}.ncard =
    (@sph (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩) _ _ n).card := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  unfold sph
  congr 1
  apply Finset.filter_congr
  intro x _
  simp [dotProduct, sq]

theorem p5_sph1 : (@sph (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩) _ _ 1).card = 2 := by
  decide +kernel

end OMA.Helpers71304c2

namespace OMA.P71304c2
open Matrix OMA.S_oeis_a071304_c2

/-- Hadjicostas's recurrence, the parent main, proved here and not assumed. -/
lemma parent_main : ∀ n : ℕ, 1 ≤ n → a (n + 1) = a n * b (n + 1) := by
  intro n hn
  simp only [OMA.S_oeis_a071304_c2.a, OMA.S_oeis_a071304_c2.b, OMA.Helpers71304c2.p5_ncard_a,
    OMA.Helpers71304c2.p5_ncard_b]
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  rw [@OMA.Helpers71304c2.oG_succ (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩) _ _ n h2, mul_comm]
  have hev := @OMA.Helpers71304c2.oG_even (ZMod 5) (@ZMod.instField 5 ⟨by norm_num⟩) _ _ h2
    (by rw [OMA.Helpers71304c2.p5_sph1]) n hn
  exact Nat.mul_div_right_comm hev _

end OMA.P71304c2

namespace OMA.Q71304c2
open Matrix OMA.S_oeis_a071304_c2

/-- The orthogonal matrices over the field with five elements, as a finite set. -/
def oG5 (n : ℕ) : Finset (Matrix (Fin n) (Fin n) (ZMod 5)) :=
  Finset.univ.filter (fun M => M * Mᵀ = 1)

/-- The orthogonal matrices of determinant one, as a finite set. -/
def sG5 (n : ℕ) : Finset (Matrix (Fin n) (Fin n) (ZMod 5)) :=
  Finset.univ.filter (fun M => M * Mᵀ = 1 ∧ M.det = 1)

lemma ncard_oG5 (n : ℕ) :
    {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard = (oG5 n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [oG5]

lemma ncard_sG5 (n : ℕ) :
    {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1 ∧ M.det = 1}.ncard
      = (sG5 n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [sG5]

/-- The sign matrix with a single minus one in the corner. -/
def refl1 (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 5) :=
  Matrix.diagonal (fun i => if i = 0 then -1 else 1)

lemma refl1_transpose (m : ℕ) : (refl1 m)ᵀ = refl1 m := by
  simp [refl1, Matrix.diagonal_transpose]

lemma refl1_mul_self (m : ℕ) : refl1 m * refl1 m = 1 := by
  rw [refl1, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin (m + 1) => (if i = 0 then (-1 : ZMod 5) else 1) *
      (if i = 0 then (-1 : ZMod 5) else 1)) = fun _ => 1 from ?_]
  · exact Matrix.diagonal_one
  · funext i
    by_cases h : i = 0 <;> simp [h]

lemma refl1_det (m : ℕ) : (refl1 m).det = -1 := by
  rw [refl1, Matrix.det_diagonal]
  simp

/-- The determinant of an orthogonal matrix is a square root of one, so it is one or minus one. -/
lemma det_sq_one {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 5)} (h : M * Mᵀ = 1) :
    M.det = 1 ∨ M.det = -1 := by
  have h1 : M.det * M.det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  revert h1
  generalize M.det = x
  revert x
  decide

lemma mem_oG5 {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 5)} : M ∈ oG5 n ↔ M * Mᵀ = 1 := by
  simp [oG5]

/-- Multiplying by the sign matrix keeps a matrix orthogonal. -/
lemma refl1_mul_mem {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 5)}
    (hM : M * Mᵀ = 1) : (refl1 m * M) * (refl1 m * M)ᵀ = 1 := by
  rw [Matrix.transpose_mul, refl1_transpose]
  calc refl1 m * M * (Mᵀ * refl1 m)
      = refl1 m * (M * Mᵀ) * refl1 m := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hM, Matrix.mul_one, refl1_mul_self]

/-- Multiplication by the sign matrix pairs off the orthogonal matrices of determinant one with
those of determinant minus one, so the orthogonal group has twice as many members. -/
lemma card_oG5 (m : ℕ) : (oG5 (m + 1)).card = 2 * (sG5 (m + 1)).card := by
  classical
  have hS : sG5 (m + 1) = (oG5 (m + 1)).filter (fun M => M.det = 1) := by
    unfold sG5 oG5
    rw [Finset.filter_filter]
  have hbij : ((oG5 (m + 1)).filter (fun M => M.det = 1)).card
      = ((oG5 (m + 1)).filter (fun M => ¬ M.det = 1)).card := by
    refine Finset.card_bij' (fun M _ => refl1 m * M) (fun M _ => refl1 m * M) ?_ ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, mem_oG5] at hM ⊢
      refine ⟨refl1_mul_mem (hM.1), ?_⟩
      rw [Matrix.det_mul, refl1_det, (hM.2)]
      decide
    · intro M hM
      simp only [Finset.mem_filter, mem_oG5] at hM ⊢
      refine ⟨refl1_mul_mem (hM.1), ?_⟩
      rcases det_sq_one (hM.1) with h | h
      · exact absurd h (hM.2)
      · rw [Matrix.det_mul, refl1_det, h]
        decide
    · intro M hM
      rw [← Matrix.mul_assoc, refl1_mul_self, Matrix.one_mul]
    · intro M hM
      rw [← Matrix.mul_assoc, refl1_mul_self, Matrix.one_mul]
  have hsum := Finset.card_filter_add_card_filter_not (s := oG5 (m + 1))
    (p := fun M => M.det = 1)
  rw [hS, ← hbij] at *
  omega

/-- Half of the orthogonal matrices have determinant one, for every positive size. -/
lemma half : ∀ n : ℕ, 1 ≤ n →
    {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard = 2 * c n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [ncard_oG5, show c (m + 1) = (sG5 (m + 1)).card from ncard_sG5 (m + 1), card_oG5]

/-- Alekseyev's description: A071304 counts the orthogonal matrices of determinant one. -/
lemma detcount : ∀ n : ℕ, 1 ≤ n → c n = a n := by
  intro n hn
  have h := half n hn
  have ha : a n = {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard / 2 := rfl
  rw [ha, h]
  omega

end OMA.Q71304c2

open OMA.P71304c2 OMA.Q71304c2 OMA.S_oeis_a071304_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a071304_c2.main :=
  ⟨parent_main, half, detcount⟩
