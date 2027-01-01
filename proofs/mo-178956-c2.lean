import OMAStatements.S_mo_178956_c2
import Mathlib

namespace P178956
open OMA.S_mo_178956_c2 Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Q (A : Matrix ι ι ℚ) (x : ι → ℚ) : ℚ := x ⬝ᵥ A *ᵥ x

def Pos (A : Matrix ι ι ℚ) : Prop := Aᵀ = A ∧ ∀ x, x ≠ 0 → 0 < Q A x

/-- rational cast of an integer matrix -/
abbrev c (U : Matrix ι κ ℤ) : Matrix ι κ ℚ := U.map (Int.cast)

lemma c_mul (U V : Matrix ι ι ℤ) : c (U * V) = c U * c V := by
  ext i j; simp [Matrix.mul_apply]

lemma c_det (U : Matrix ι ι ℤ) : (c U).det = (U.det : ℚ) := by
  have := (Int.castRingHom ℚ).map_det U
  simpa using this.symm

lemma Q_conj (A : Matrix ι ι ℚ) (P : Matrix ι ι ℚ) (x : ι → ℚ) :
    Q (Pᵀ * A * P) x = Q A (P *ᵥ x) := by
  rw [Q, Q, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma Pos.conj {A : Matrix ι ι ℚ} (h : Pos A) {P : Matrix ι ι ℚ} (hP : IsUnit P.det) :
    Pos (Pᵀ * A * P) := by
  refine ⟨by simp [transpose_mul, h.1, Matrix.mul_assoc], fun x hx => ?_⟩
  rw [Q_conj]
  refine h.2 _ fun h0 => hx ?_
  have := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hP)
  exact this (by simp [h0])

lemma det_conj {A : Matrix ι ι ℚ} {U : Matrix ι ι ℤ} (hU : IsUnit U.det) :
    ((c U)ᵀ * A * c U).det = A.det := by
  rw [det_mul, det_mul, det_transpose, c_det]
  rcases Int.isUnit_iff.1 hU with h | h <;> simp [h]

lemma c_unit {U : Matrix ι ι ℤ} (hU : IsUnit U.det) : IsUnit (c U).det := by
  rw [c_det]; rcases Int.isUnit_iff.1 hU with h | h <;> simp [h]

/-- `x` is a column of a unimodular matrix -/
def Prim (x : ι → ℤ) : Prop := ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ ∃ i, x = fun j => U j i

def q (x : ι → ℤ) : ι → ℚ := fun i => (x i : ℚ)

/-- the minimum over primitive vectors exists -/
lemma exists_min (A : Matrix ι ι ℚ) (hA : Pos A) [Nonempty ι] :
    ∃ x : ι → ℤ, Prim x ∧ ∀ y : ι → ℤ, Prim y → Q A (q x) ≤ Q A (q y) := by
  classical
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (Finset.univ.image fun p : ι × ι => A p.1 p.2)
  have hN0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero N.2
  choose B hB using fun i j => hN (A i j) (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hB' : ∀ i j, (B i j : ℚ) = (N : ℤ) * A i j := fun i j => by
    have := hB i j; rw [zsmul_eq_mul] at this; simpa using this
  have val : ∀ y : ι → ℤ, ∃ k : ℤ, (k : ℚ) = (N : ℤ) * Q A (q y) := by
    intro y
    refine ⟨∑ i, y i * ∑ j, B i j * y j, ?_⟩
    simp only [Q, dotProduct, mulVec, q, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB']; ring
  have nonneg : ∀ y : ι → ℤ, 0 ≤ Q A (q y) := fun y => by
    by_cases h : q y = 0
    · rw [h]; simp [Q]
    · exact (hA.2 _ h).le
  have val2 : ∀ y : ι → ℤ, ∃ k : ℕ, (k : ℚ) = |((N : ℤ) : ℚ)| * Q A (q y) := fun y => by
    obtain ⟨k, hk⟩ := val y
    refine ⟨k.natAbs, ?_⟩
    rw [Nat.cast_natAbs, Int.cast_abs, hk, abs_mul, abs_of_nonneg (nonneg y)]
  choose k hk using val2
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hne : ({y : ι → ℤ | Prim y} : Set _).Nonempty := ⟨_, 1, by simp, i0, rfl⟩
  obtain ⟨x, hx, hmin⟩ := (measure k).wf.has_min _ hne
  refine ⟨x, hx, fun y hy => ?_⟩
  have h1 : k x ≤ k y := not_lt.1 (hmin y hy)
  have h2 : (k x : ℚ) ≤ k y := by exact_mod_cast h1
  rw [hk, hk] at h2
  exact le_of_mul_le_mul_left h2 (abs_pos.2 hN0)

/-- Hermite's inequality for the index type `ι` -/
def Herm (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : Prop :=
  ∀ A : Matrix ι ι ℚ, Pos A → ∃ x : ι → ℤ, Prim x ∧
    Q A (q x) ^ n ≤ (4 / 3) ^ (n * (n - 1) / 2) * A.det

lemma Herm.reindex {n : ℕ} (e : ι ≃ κ) (h : Herm ι n) : Herm κ n := by
  intro A hA
  have hQ : ∀ x : κ → ℚ, Q (A.submatrix e e) (x ∘ e) = Q A x := fun x => by
    simp only [Q, dotProduct, mulVec, submatrix_apply, Function.comp]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← e.sum_comp]
  obtain ⟨x, ⟨U, hU, i, rfl⟩, hx⟩ := h (A.submatrix e e)
    ⟨by rw [transpose_submatrix, hA.1], fun x hx => by
      have := hQ (x ∘ e.symm)
      rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id] at this
      rw [this]
      refine hA.2 _ fun h0 => hx ?_
      ext i; simpa using congrFun h0 (e i)⟩
  refine ⟨fun j => U (e.symm j) i, ⟨U.submatrix e.symm e.symm, by rwa [det_submatrix_equiv_self],
    e i, by simp⟩, ?_⟩
  rw [det_submatrix_equiv_self] at hx
  rw [← hQ]
  convert! hx using 3
  ext j; simp [q]

lemma Q_block (m : ℚ) (r : ι → ℚ) (D : Matrix ι ι ℚ) (t : ℚ) (v : ι → ℚ) (hm : m ≠ 0) :
    Q (fromBlocks (of fun _ _ : Unit => m) (of fun _ j => r j) (of fun i _ => r i) D)
      (Sum.elim (fun _ => t) v) =
      Q (D - of fun i j => r i * r j / m) v + (m * t + r ⬝ᵥ v) ^ 2 / m := by
  have h1 : v ⬝ᵥ (of fun i j => r i * r j / m) *ᵥ v = (r ⬝ᵥ v) ^ 2 / m := by
    have : (of fun i j => r i * r j / m) *ᵥ v = fun i => r i * ((r ⬝ᵥ v) / m) := by
      ext i
      simp only [mulVec, dotProduct, of_apply, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    simp only [dotProduct]
    rw [show (∑ i, v i * (r i * ((∑ i, r i * v i) / m))) = (∑ i, r i * v i) * ((∑ i, r i * v i) / m) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  have h2 : v ⬝ᵥ (of fun i (_ : Unit) => r i) *ᵥ (fun _ => t) = t * (r ⬝ᵥ v) := by
    simp only [mulVec, dotProduct, of_apply, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (fun _ : Unit => t) ⬝ᵥ (of fun _ _ : Unit => m) *ᵥ (fun _ : Unit => t) = m * t ^ 2 := by
    simp [mulVec, dotProduct]; ring
  have h4 : (fun _ : Unit => t) ⬝ᵥ (of fun (_ : Unit) j => r j) *ᵥ v = t * (r ⬝ᵥ v) := by
    simp [mulVec, dotProduct]
  rw [Q, Q, fromBlocks_mulVec, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add,
    sub_mulVec, dotProduct_sub, h1]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [h2, h3, h4]; field_simp; ring

lemma block_form {B : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℚ} (hB : Bᵀ = B) :
    B = fromBlocks (of fun _ _ : Unit => B (.inl ()) (.inl ())) (of fun _ j => B (.inl ()) (.inr j))
      (of fun i _ => B (.inl ()) (.inr i)) (of fun i j => B (.inr i) (.inr j)) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · exact (congrFun (congrFun hB _) _).symm
  · rfl

lemma Q_single (A : Matrix ι ι ℚ) (i : ι) : Q A (Pi.single i 1) = A i i := by
  simp [Q]

/-- a primitive vector is the `i0`-th column of a unimodular matrix, for any `i0` -/
lemma Prim.col {x : ι → ℤ} (h : Prim x) (i0 : ι) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ x = fun j => U j i0 := by
  obtain ⟨U, hU, i, rfl⟩ := h
  refine ⟨U.submatrix id (Equiv.swap i0 i), ?_, by ext j; simp⟩
  rw [det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i0 i)) with h | h <;> rw [h] <;> simpa using hU

lemma herm_step {n : ℕ} (hn : 1 ≤ n) (h : Herm ι n) : Herm (Unit ⊕ ι) (n + 1) := by
  intro A hA
  obtain ⟨x, hx, hmin⟩ := exists_min A hA
  refine ⟨x, hx, ?_⟩
  obtain ⟨U, hU, rfl⟩ := hx.col (.inl ())
  set B := (c U)ᵀ * A * c U with hBdef
  have hB : Pos B := hA.conj (c_unit hU)
  have hBd : B.det = A.det := det_conj hU
  set m := B (.inl ()) (.inl ()) with hm
  have hmA : Q A (q fun j => U j (.inl ())) = m := by
    rw [hm, ← Q_single B, Q_conj]; congr 1; ext j; simp [q]
  have hm0 : 0 < m := by
    rw [hm, ← Q_single B]; exact hB.2 _ (by simp)
  set r : ι → ℚ := fun j => B (.inl ()) (.inr j)
  set D : Matrix ι ι ℚ := of fun i j => B (.inr i) (.inr j)
  have hbl : B = fromBlocks (of fun _ _ : Unit => m) (of fun _ j => r j) (of fun i _ => r i) D :=
    block_form hB.1
  set S := D - of fun i j => r i * r j / m with hS
  have hSpos : Pos S := by
    constructor
    · ext i j
      have := congrFun (congrFun hB.1 (.inr i)) (.inr j)
      simp only [transpose_apply] at this
      simp only [hS, D, transpose_apply, Matrix.sub_apply, of_apply, this]; ring
    · intro v hv
      have := Q_block m r D (-(r ⬝ᵥ v) / m) v hm0.ne'
      rw [← hbl, ← hS, show m * (-(r ⬝ᵥ v) / m) + r ⬝ᵥ v = 0 by field_simp; ring] at this
      have h2 := hB.2 (Sum.elim (fun _ => -(r ⬝ᵥ v) / m) v) (fun h0 => hv (by
        ext i; simpa using congrFun h0 (.inr i)))
      rw [this] at h2; simpa using h2
  have hdet : B.det = m * S.det := by
    let inv : Invertible (of fun _ _ : Unit => m) :=
      ⟨of fun _ _ => m⁻¹, by ext; simp [Matrix.mul_apply, hm0.ne'], by ext; simp [Matrix.mul_apply, hm0.ne']⟩
    rw [hbl, det_fromBlocks₁₁]
    congr 1
    · simp
    · congr 1
      rw [hS]; congr 1
      ext i j
      have : ⅟(of fun _ _ : Unit => m) = of fun _ _ => m⁻¹ := rfl
      rw [this]; simp [Matrix.mul_apply]; ring
  obtain ⟨v, ⟨V, hV, i, hvi⟩, hv⟩ := h S hSpos
  set s := Q S (q v) with hs
  set k : ℤ := -round (r ⬝ᵥ q v / m) with hk
  let W : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := fromBlocks 1 (of fun _ _ => k) 0 V
  have hW : IsUnit W.det := by simpa [W, det_fromBlocks_zero₂₁] using hV
  have hmin' := hmin (fun j => (U * W) j (.inr i)) ⟨U * W, by rw [det_mul]; exact hU.mul hW, _, rfl⟩
  have e : Q A (q fun j => (U * W) j (.inr i)) = s + (m * k + r ⬝ᵥ q v) ^ 2 / m := by
    rw [hs, hS, ← Q_block m r D k (q v) hm0.ne', ← hbl, Q_conj]
    congr 1
    ext j
    simp [q, Matrix.mul_apply, mulVec, dotProduct, W, hvi]
  rw [hmA, e] at hmin'
  rw [hmA]
  have hr : (m * k + r ⬝ᵥ q v) ^ 2 / m ≤ m / 4 := by
    have h1 := abs_sub_round (r ⬝ᵥ q v / m)
    have h2 : m * k + r ⬝ᵥ q v = m * (r ⬝ᵥ q v / m - round (r ⬝ᵥ q v / m)) := by
      rw [hk]; push_cast; field_simp; ring
    rw [h2, mul_pow, pow_two m, mul_assoc, mul_div_cancel_left₀ _ hm0.ne']
    have h3 : (r ⬝ᵥ q v / m - round (r ⬝ᵥ q v / m)) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (r ⬝ᵥ q v / m - round (r ⬝ᵥ q v / m))]
    nlinarith
  have h34 : 3 / 4 * m ≤ s := by linarith
  have h5 : (3 / 4 * m) ^ n ≤ (4 / 3) ^ (n * (n - 1) / 2) * S.det :=
    (pow_le_pow_left₀ (by positivity) h34 n).trans hv
  have h6 : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show (l + 1 + 1) * (l + 1) = (l + 1) * l + (l + 1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
    ring
  rw [h6, ← hBd, hdet, pow_add (4 / 3 : ℚ), pow_succ m]
  have h7 : m ^ n = (4 / 3) ^ n * (3 / 4 * m) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [h7]
  have := mul_le_mul_of_nonneg_left h5 (show (0 : ℚ) ≤ (4 / 3) ^ n * m by positivity)
  generalize (4 / 3 : ℚ) ^ n = a at this ⊢
  generalize (3 / 4 * m) ^ n = b at this ⊢
  linarith

lemma herm_all (n : ℕ) (hn : 1 ≤ n) : Herm (Fin n) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro A _
    refine ⟨fun _ => 1, ⟨1, by simp, 0, by ext i; rw [Subsingleton.elim i 0]; simp⟩, ?_⟩
    simp [Q, q, dotProduct, mulVec]
  | succ n hn ih =>
    exact (herm_step hn ih).reindex ((Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv))

/-- diagonalisation of unimodular forms -/
def Std (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ A : Matrix ι ι ℤ, Pos (c A) → IsUnit A.det → ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ Uᵀ * A * U = 1

lemma Std.reindex (e : ι ≃ κ) (h : Std ι) : Std κ := by
  intro A hA hd
  have hQ : ∀ x : ι → ℚ, Q (c (A.submatrix e e)) x = Q (c A) (x ∘ e.symm) := fun x => by
    simp only [Q, dotProduct, mulVec, submatrix_apply, Function.comp, map_apply]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← e.sum_comp]; simp
  obtain ⟨U, hU, h1⟩ := h (A.submatrix e e)
    ⟨by ext i j; exact congrFun (congrFun hA.1 (e i)) (e j), fun x hx => by
      rw [hQ]
      refine hA.2 _ fun h0 => hx ?_
      ext i; simpa using congrFun h0 (e i)⟩ (by rwa [det_submatrix_equiv_self])
  refine ⟨U.submatrix e.symm e.symm, by rwa [det_submatrix_equiv_self], ?_⟩
  have h2 := congrArg (fun M => M.submatrix e.symm e.symm) h1
  simp only [submatrix_one_equiv] at h2
  rw [← h2, ← submatrix_mul_equiv _ _ _ e.symm, ← submatrix_mul_equiv _ _ _ e.symm]
  simp

lemma c_transpose (U : Matrix ι ι ℤ) : c Uᵀ = (c U)ᵀ := rfl

lemma std_step {n : ℕ} (hn : n + 1 ≤ 5) (hc : Herm (Unit ⊕ ι) (n + 1)) (h : Std ι) :
    Std (Unit ⊕ ι) := by
  intro A hA hd
  obtain ⟨x, hx, hxb⟩ := hc (c A) hA
  obtain ⟨U, hU, rfl⟩ := hx.col (.inl ())
  set B := Uᵀ * A * U with hBdef
  have hBc : c B = (c U)ᵀ * c A * c U := by rw [hBdef, c_mul, c_mul, c_transpose]
  have hB : Pos (c B) := by rw [hBc]; exact hA.conj (c_unit hU)
  have hBd : IsUnit B.det := by
    rw [hBdef, det_mul, det_mul, det_transpose]; exact (hU.mul hd).mul hU
  have hv : Q (c A) (q fun j => U j (.inl ())) = (B (.inl ()) (.inl ()) : ℚ) := by
    change _ = c B (.inl ()) (.inl ())
    rw [← Q_single (c B), hBc, Q_conj]; congr 1; ext j; simp [q]
  have hpos : 0 < B (.inl ()) (.inl ()) := by
    have := hB.2 (Pi.single (.inl ()) 1) (by simp)
    rw [Q_single] at this
    have this : (0 : ℚ) < (B (.inl ()) (.inl ()) : ℚ) := this
    exact_mod_cast this
  have hAd : (c A).det = 1 := by
    have h1 := hc (c A) hA
    rw [c_det]
    rcases Int.isUnit_iff.1 hd with h | h
    · simp [h]
    · exfalso
      rw [hv, c_det, h] at hxb
      have : (0 : ℚ) < (B (.inl ()) (.inl ()) : ℚ) ^ (n + 1) := by positivity
      have h2 : (0 : ℚ) < (4 / 3) ^ ((n + 1) * (n + 1 - 1) / 2) := by positivity
      generalize (4 / 3 : ℚ) ^ ((n + 1) * (n + 1 - 1) / 2) = X at h2 hxb
      rw [Int.cast_neg, Int.cast_one] at hxb; linarith
  rw [hv, hAd, mul_one] at hxb
  have hone : B (.inl ()) (.inl ()) = 1 := by
    by_contra hne
    have h2 : (2 : ℚ) ≤ B (.inl ()) (.inl ()) := by exact_mod_cast (by omega : (2 : ℤ) ≤ _)
    have h3 := (pow_le_pow_left₀ (by norm_num) h2 (n + 1)).trans hxb
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at h3
  have hsym : Bᵀ = B := by
    ext i j
    have := congrFun (congrFun hB.1 i) j
    simpa using this
  let r : Matrix Unit ι ℤ := of fun _ j => B (.inl ()) (.inr j)
  let D : Matrix ι ι ℤ := of fun i j => B (.inr i) (.inr j)
  have hbl : B = fromBlocks 1 r rᵀ D := by
    ext (i | i) (j | j)
    · simpa using hone
    · rfl
    · exact (congrFun (congrFun hsym _) _).symm
    · rfl
  let P : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := fromBlocks 1 (-r) 0 1
  have hP : IsUnit P.det := by simp [P, det_fromBlocks_zero₂₁]
  have hPB : Pᵀ * B * P = fromBlocks 1 0 0 (D - rᵀ * r) := by
    rw [hbl]; simp only [P, fromBlocks_transpose, fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul]
    abel
  have hE : Pos (c (Pᵀ * B * P)) := by
    rw [c_mul, c_mul, c_transpose]; exact hB.conj (c_unit hP)
  have hEd : IsUnit (Pᵀ * B * P).det := by
    rw [det_mul, det_mul, det_transpose]; exact (hP.mul hBd).mul hP
  rw [hPB] at hE hEd
  obtain ⟨V, hV, hV1⟩ := h (D - rᵀ * r) ⟨by
      ext i j; exact congrFun (congrFun hE.1 (.inr i)) (.inr j), fun v hv0 => by
        have := hE.2 (Sum.elim 0 v) (fun h0 => hv0 (by ext i; simpa using congrFun h0 (.inr i)))
        have e : c (fromBlocks (1 : Matrix Unit Unit ℤ) 0 0 (D - rᵀ * r)) =
            fromBlocks (c 1) (c 0) (c 0) (c (D - rᵀ * r)) := by rw [c, fromBlocks_map]
        rw [Q, e, fromBlocks_mulVec, sumElim_dotProduct_sumElim] at this
        simpa [Q] using this⟩
    (by simpa [det_fromBlocks_zero₂₁] using hEd)
  let W : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := fromBlocks 1 0 0 V
  have hW : IsUnit W.det := by simpa [W, det_fromBlocks_zero₂₁] using hV
  refine ⟨U * P * W, by rw [det_mul, det_mul]; exact (hU.mul hP).mul hW, ?_⟩
  have : (U * P * W)ᵀ * A * (U * P * W) = Wᵀ * (Pᵀ * B * P) * W := by
    rw [hBdef]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, hPB]
  simp only [W, fromBlocks_transpose, fromBlocks_multiply]
  simp [hV1]

def eqv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) := (Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv)

lemma std_all : ∀ n ≤ 5, Std (Fin n) := by
  intro n
  induction n with
  | zero => intro _ A _ _; exact ⟨1, by simp, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro hn
    exact (std_step hn ((herm_all (n + 1) (by omega)).reindex (eqv n).symm) (ih (by omega))).reindex (eqv n)

section forms
variable {n : ℕ} {b : LinearMap.BilinForm ℤ (Fin n → ℤ)}

lemma b_eq (b : LinearMap.BilinForm ℤ (Fin n → ℤ)) (x y : Fin n → ℤ) :
    b x y = x ⬝ᵥ (LinearMap.BilinForm.toMatrix' b) *ᵥ y := by
  conv_lhs => rw [← LinearMap.BilinForm.toMatrix'.symm_apply_apply b]
  rw [LinearMap.BilinForm.toMatrix'_symm, Matrix.toBilin'_apply']

lemma form_det (h : IsForm b) : IsUnit (LinearMap.BilinForm.toMatrix' b).det := by
  choose y hy _ using fun i => (h.2.2 (LinearMap.proj i)).1
  have : LinearMap.BilinForm.toMatrix' b * (of fun i j => y j i) = 1 := by
    ext i j
    have := hy j (Pi.single i 1)
    rw [b_eq, single_one_dotProduct] at this
    change (LinearMap.BilinForm.toMatrix' b *ᵥ y j) i = _
    rw [← this]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have h2 := congrArg Matrix.det this
  rw [det_mul, det_one] at h2
  exact IsUnit.of_mul_eq_one _ h2

lemma form_pos (h : IsForm b) : Pos (c (LinearMap.BilinForm.toMatrix' b)) := by
  have val : ∀ x : Fin n → ℤ, Q (c (LinearMap.BilinForm.toMatrix' b)) (q x) = (b x x : ℤ) := by
    intro x; rw [b_eq]; simp [Q, q, dotProduct, mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; simp [LinearMap.BilinForm.toMatrix'_apply, h.1 (Pi.single j 1)]
  · obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
      (Finset.univ.image x)
    have hN0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero N.2
    choose y hy using fun i => hN (x i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    have hy' : q y = ((N : ℤ) : ℚ) • x := by
      ext i; have := hy i; rw [zsmul_eq_mul] at this; simpa [q] using this
    have hy0 : y ≠ 0 := by
      rintro rfl
      have : ((N : ℤ) : ℚ) • x = 0 := by rw [← hy']; ext; simp [q]
      exact hx ((smul_eq_zero.1 this).resolve_left hN0)
    have h1 := h.2.1 y hy0
    have h2 := val y
    rw [hy'] at h2
    have h3 : Q (c (LinearMap.BilinForm.toMatrix' b)) (((N : ℤ) : ℚ) • x) =
        ((N : ℤ) : ℚ) ^ 2 * Q (c (LinearMap.BilinForm.toMatrix' b)) x := by
      simp only [Q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [h3] at h2
    have h4 : (0 : ℚ) < (b y y : ℤ) := by exact_mod_cast h1
    rw [← h2] at h4
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h4

lemma form_std (hn : n ≤ 5) (h : IsForm b) : Iso b (dotProductBilin ℤ ℤ) := by
  obtain ⟨U, hU, h1⟩ := std_all n hn _ (form_pos h) (form_det h)
  refine ⟨Matrix.toLinearEquiv' U ((Matrix.isUnit_iff_isUnit_det _).2 hU).invertible, fun x y => ?_⟩
  change b (U *ᵥ x) (U *ᵥ y) = x ⬝ᵥ y
  rw [b_eq, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, h1,
    one_mulVec]

lemma std_form : IsForm (dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin n → ℤ)) := by
  have key : ∀ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃! y : Fin n → ℤ, ∀ x, f x = x ⬝ᵥ y := by
    intro f
    refine ⟨fun i => f (Pi.single i 1), fun x => ?_, fun y hy => ?_⟩
    · conv_lhs => rw [← LinearMap.sum_single_apply (fun _ => ℤ) x]
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul]; congr 1; ext j; simp [Pi.single_apply]
    · ext i; rw [hy]; simp
  refine ⟨fun x y => dotProduct_comm x y, fun x hx => ?_, fun f => ⟨key f, ?_⟩⟩
  · change 0 < x ⬝ᵥ x
    have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne h0 fun h => hx (dotProduct_self_eq_zero.1 h.symm)
  · obtain ⟨y, h1, h2⟩ := key f
    exact ⟨y, fun x => (h1 x).trans (dotProduct_comm x y),
      fun z hz => h2 z fun x => (hz x).trans (dotProduct_comm z x)⟩

end forms

end P178956

open P178956 OMA.S_mo_178956_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_178956_c2.main := by
  refine ⟨fun n hn => ⟨?_, fun b h => form_std hn h⟩, fun n hn b h => ?_⟩
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨Quotient.mk _ ⟨_, std_form⟩⟩⟩
    rintro ⟨a⟩ ⟨b⟩
    have ha : (formSetoid n).r a ⟨_, std_form⟩ := form_std hn a.2
    have hb : (formSetoid n).r b ⟨_, std_form⟩ := form_std hn b.2
    exact Quotient.sound ((formSetoid n).iseqv.trans ha ((formSetoid n).iseqv.symm hb))
  · obtain ⟨x, ⟨U, hU, i, rfl⟩, hx⟩ := herm_all n hn _ (form_pos h)
    have hQ : Q (c (LinearMap.BilinForm.toMatrix' b)) (q fun j => U j i) =
        ((b (fun j => U j i) (fun j => U j i) : ℤ) : ℚ) := by
      rw [b_eq]; simp [Q, q, Matrix.mulVec, dotProduct]
    have hx0 : (fun j => U j i) ≠ 0 := by
      intro h0
      have : U.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i fun j => congrFun h0 j
      rw [this] at hU; simp at hU
    refine ⟨_, hx0, ?_⟩
    have hpos := h.2.1 _ hx0
    rw [hQ, c_det] at hx
    have hp : (0 : ℚ) < (4 / 3) ^ (n * (n - 1) / 2) := by positivity
    rcases Int.isUnit_iff.1 (form_det h) with hd | hd
    · rw [hd] at hx; simpa using hx
    · generalize (4 / 3 : ℚ) ^ (n * (n - 1) / 2) = X at hp hx ⊢
      rw [hd, Int.cast_neg, Int.cast_one] at hx
      have : (0 : ℚ) < ((b (fun j => U j i) (fun j => U j i) : ℤ) : ℚ) ^ n :=
        pow_pos (by exact_mod_cast hpos) n
      linarith
