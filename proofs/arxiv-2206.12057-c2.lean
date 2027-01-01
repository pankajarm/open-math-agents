import OMAStatements.S_arxiv_2206_12057_c2
import Mathlib

open OMA.S_arxiv_2206_12057_c2 Matrix

namespace AdoB

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- two-strand partial trace -/
def pt (h : ι → ℂ) (S : Matrix (ι × ι) (ι × ι) ℂ) : Matrix ι ι ℂ := fun a b => ∑ q, h q * S (a, q) (b, q)

def e1 (n : ℕ) : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by simp
  right_inv x := by simp

lemma gen_succ (R : Matrix (ι × ι) (ι × ι) ℂ) {n : ℕ} (i : Fin n) :
    gen R i.succ = reindexAlgEquiv ℂ ℂ (e1 (ι := ι) (n + 1)) (kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (gen R i)) := by
  ext x y
  simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, kroneckerMap_apply, gen, e1,
    Equiv.coe_fn_symm_mk, Fin.tail, one_apply, ite_mul, one_mul, zero_mul, Fin.castSucc_succ]
  have hiff : (∀ k : Fin (n + 2), k ≠ i.castSucc.succ → k ≠ i.succ.succ → x k = y k) ↔
      x 0 = y 0 ∧ ∀ k : Fin (n + 1), k ≠ i.castSucc → k ≠ i.succ → x k.succ = y k.succ := by
    constructor
    · intro h
      exact ⟨h 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm, fun k h1 h2 =>
        h k.succ (fun h => h1 (Fin.succ_injective _ h)) (fun h => h2 (Fin.succ_injective _ h))⟩
    · rintro ⟨h0, h⟩ k
      refine Fin.cases (fun _ _ => h0) (fun k h1 h2 => h k (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))) k
  simp only [hiff]
  by_cases h0 : x 0 = y 0
  · simp only [h0, true_and, if_true]
    exact if_congr Iff.rfl rfl rfl
  · simp [h0]

lemma gen_zero (S : Matrix (ι × ι) (ι × ι) ℂ) {n : ℕ} (x y : Fin (n + 2) → ι) :
    gen S (0 : Fin (n + 1)) x y = if Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) then
      S (x 0, x 1) (y 0, y 1) else 0 := by
  unfold gen
  have hiff : (∀ k : Fin (n + 2), k ≠ (0 : Fin (n + 1)).castSucc → k ≠ (0 : Fin (n + 1)).succ → x k = y k) ↔
      Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) := by
    constructor
    · intro h; funext k
      exact h k.succ.succ (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))
    · intro h k
      refine Fin.cases (fun h1 => absurd rfl h1) (fun k => ?_) k
      refine Fin.cases (fun _ h1 => absurd rfl h1) (fun k _ _ => congrFun h k) k
  simp only [hiff]; rfl

lemma sum2 {n : ℕ} (f : (Fin (n + 2) → ι) → ℂ) :
    ∑ x, f x = ∑ p, ∑ q, ∑ r : Fin n → ι, f (Fin.cons p (Fin.cons q r)) := by
  rw [← (e1 (ι := ι) (n + 1)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (e1 (ι := ι) n).sum_comp, Fintype.sum_prod_type]
  rfl

lemma gen_mul (S T : Matrix (ι × ι) (ι × ι) ℂ) {n : ℕ} :
    gen S (0 : Fin (n + 1)) * gen T 0 = gen (S * T) 0 := by
  ext x y
  rw [mul_apply, sum2]
  simp only [gen_zero, Fin.tail_cons, Fin.cons_zero, Fin.cons_one]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  by_cases h : Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y)
  · simp [h, mul_apply, Fintype.sum_prod_type, Finset.sum_ite_eq']
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) h
    · rfl
    · rfl

lemma gen_one {n : ℕ} : gen (1 : Matrix (ι × ι) (ι × ι) ℂ) (0 : Fin (n + 1)) = 1 := by
  ext x y
  rw [gen_zero, one_apply, one_apply]
  have : x = y ↔ Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) ∧ (x 0, x 1) = (y 0, y 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      rw [Prod.mk.injEq] at h2
      funext k
      refine Fin.cases h2.1 (fun k => ?_) k
      exact Fin.cases h2.2 (fun k => congrFun h1 k) k
  simp only [this]
  split_ifs <;> tauto

lemma gen_pow (S : Matrix (ι × ι) (ι × ι) ℂ) {n : ℕ} (k : ℕ) :
    gen S (0 : Fin (n + 1)) ^ k = gen (S ^ k) 0 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, gen_one]
  | succ k ih => rw [pow_succ, ih, gen_mul, ← pow_succ]

lemma rep_shift (R : Matrix (ι × ι) (ι × ι) ℂ) {n : ℕ} (w : List (Fin n × Bool)) :
    rep R (w.map fun l => (l.1.succ, l.2)) =
      reindexAlgEquiv ℂ ℂ (e1 (ι := ι) (n + 1)) (kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (rep R w)) := by
  induction w with
  | nil =>
    have : kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (1 : Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) ℂ) = 1 :=
      one_kronecker_one
    simp only [rep, List.map_nil, List.prod_nil]
    rw [this, map_one]
  | cons l w ih =>
    unfold rep at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, gen_succ, ← map_mul]
    congr 1
    have := mul_kronecker_mul (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ) (gen (if l.2 then R else R⁻¹) l.1)
      ((w.map fun l => gen (if l.2 then R else R⁻¹) l.1).prod)
    rw [one_mul] at this
    exact this.symm


/-- closing a chain: the first block contributes its two-strand scalar -/
lemma opInv_cons (R : Matrix (ι × ι) (ι × ι) ℂ) (h : ι → ℂ) {n : ℕ} (k : ℕ) (s : Bool)
    (w : List (Fin n × Bool)) {c d : ℂ} (hc : pt h ((if s then R else R⁻¹) ^ k) = c • (1 : Matrix ι ι ℂ))
    (hd : opInv h (rep R w) = d • (1 : Matrix ι ι ℂ)) :
    opInv h (rep R (List.replicate k (0, s) ++ w.map fun l => (l.1.succ, l.2))) = (c * d) • (1 : Matrix ι ι ℂ) := by
  set S := (if s then R else R⁻¹) ^ k with hS
  have h1 : rep R (List.replicate k ((0 : Fin (n + 1)), s) ++ w.map fun l => (l.1.succ, l.2)) =
      gen S (0 : Fin (n + 1)) * reindexAlgEquiv ℂ ℂ (e1 (ι := ι) (n + 1))
        (kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (rep R w)) := by
    rw [← rep_shift]
    unfold rep
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, gen_pow]
  have h2 : ∀ a b q (r : Fin n → ι), (gen S (0 : Fin (n + 1)) * reindexAlgEquiv ℂ ℂ (e1 (ι := ι) (n + 1))
        (kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (rep R w))) (Fin.cons a (Fin.cons q r)) (Fin.cons b (Fin.cons q r)) =
      ∑ q', S (a, q) (b, q') * rep R w (Fin.cons q' r) (Fin.cons q r) := by
    intro a b q r
    rw [mul_apply, sum2]
    simp only [gen_zero, Fin.tail_cons, Fin.cons_zero, Fin.cons_one, coe_reindexAlgEquiv, reindex_apply,
      submatrix_apply, kroneckerMap_apply, e1, Equiv.coe_fn_symm_mk, one_apply]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single b]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  rw [h1]
  ext a b
  have h3 : ∀ q' q, ∑ r : Fin n → ι, (∏ k, h (r k)) * rep R w (Fin.cons q' r) (Fin.cons q r) =
      if q' = q then d else 0 := by
    intro q' q
    have := congrFun (congrFun hd q') q
    simpa [opInv, one_apply] using this
  have h4 := congrFun (congrFun hc a) b
  simp only [pt, Matrix.smul_apply, smul_eq_mul, one_apply] at h4
  unfold opInv
  rw [← (e1 (ι := ι) n).sum_comp, Fintype.sum_prod_type]
  have h5 : ∀ q (r : Fin n → ι), (∏ k, h ((e1 (ι := ι) n) (q, r) k)) * (gen S (0 : Fin (n + 1)) * reindexAlgEquiv ℂ ℂ (e1 (ι := ι) (n + 1))
        (kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) (rep R w))) (Fin.cons a ((e1 (ι := ι) n) (q, r)))
          (Fin.cons b ((e1 (ι := ι) n) (q, r))) =
      ∑ q', h q * S (a, q) (b, q') * ((∏ k, h (r k)) * rep R w (Fin.cons q' r) (Fin.cons q r)) := by
    intro q r
    have e0 : (e1 (ι := ι) n) (q, r) = (Fin.cons q r : Fin (n + 1) → ι) := rfl
    rw [e0, h2, Fin.prod_univ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    simp only [Fin.cons_zero, Fin.cons_succ]; ring
  simp only [h5]
  have h6 : ∀ q, ∑ r : Fin n → ι, ∑ q', h q * S (a, q) (b, q') * ((∏ k, h (r k)) * rep R w (Fin.cons q' r) (Fin.cons q r)) =
      h q * S (a, q) (b, q) * d := by
    intro q
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h3]
    simp
  simp only [h6]
  rw [← Finset.sum_mul, h4, Matrix.smul_apply, one_apply, smul_eq_mul]
  ring

lemma opInv_nil (R : Matrix (ι × ι) (ι × ι) ℂ) (h : ι → ℂ) :
    opInv h (rep R ([] : List (Fin 0 × Bool))) = (1 : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext a b
  simp only [opInv, rep, List.map_nil, List.prod_nil, one_smul]
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, one_apply]
  congr 1
  simp [Fin.cons_inj]

def mk (n : ℕ) (f : ℕ → ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => f i j

def toPair (m : ℕ) (M : Matrix (Fin (m * m)) (Fin (m * m)) ℂ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := m) (n := m)).symm M

lemma pt_apply3 (h : Fin 3 → ℂ) (S : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (a b) :
    pt h S a b = h 0 * S (a, 0) (b, 0) + h 1 * S (a, 1) (b, 1) + h 2 * S (a, 2) (b, 2) := by
  rw [pt, Fin.sum_univ_three]

lemma pt_apply4 (h : Fin 4 → ℂ) (S : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (a b) :
    pt h S a b = h 0 * S (a, 0) (b, 0) + h 1 * S (a, 1) (b, 1) + h 2 * S (a, 2) (b, 2) +
      h 3 * S (a, 3) (b, 3) := by
  rw [pt, Fin.sum_univ_four]

set_option maxHeartbeats 2000000 in
lemma rowA (t u w : ℂ) (N : Matrix (Fin 9) (Fin 9) ℂ) (j : Fin 9) :
    (mk 9 (adoTable t u w) * N) 0 j = (t^2) * N 0 j ∧
    (mk 9 (adoTable t u w) * N) 1 j = (t^2 - 1) * N 1 j + (t) * N 3 j ∧
    (mk 9 (adoTable t u w) * N) 2 j = ((t^2 - 1)*(-u^2*w^2 + 1)) * N 2 j + (t - u) * N 4 j + (1) * N 6 j ∧
    (mk 9 (adoTable t u w) * N) 3 j = (t) * N 1 j ∧
    (mk 9 (adoTable t u w) * N) 4 j = (t*w + u) * N 2 j + (w^2) * N 4 j ∧
    (mk 9 (adoTable t u w) * N) 5 j = (u^2*w^2 - 1) * N 5 j + (-u*w) * N 7 j ∧
    (mk 9 (adoTable t u w) * N) 6 j = (1) * N 2 j ∧
    (mk 9 (adoTable t u w) * N) 7 j = (-u*w) * N 5 j ∧
    (mk 9 (adoTable t u w) * N) 8 j = (u^2*w^2) * N 8 j := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_succ, adoTable] <;> ring

set_option maxHeartbeats 2000000 in
lemma cubA (t u w : ℂ) (h1 : t * u = 1) (h2 : w ^ 2 = w - 1) : mk 9 (adoTable t u w) ^ 3 =
    (t^2 + u^2*w^2 - 1) • mk 9 (adoTable t u w) ^ 2 + (t^2 + u^2*w^2 - w^2) • mk 9 (adoTable t u w) + (-w^2) • 1 := by
  generalize hR : mk 9 (adoTable t u w) = R
  have key : ∀ N, R * (R * (R * N)) = (t^2 + u^2*w^2 - 1) • (R * (R * N)) + (t^2 + u^2*w^2 - w^2) • (R * N) + (-w^2) • N := by
    intro N
    ext i j
    have r1 := rowA t u w N j
    have r2 := rowA t u w (R * N) j
    have r3 := rowA t u w (R * (R * N)) j
    rw [hR] at r1 r2 r3
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8⟩ := r1
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8⟩ := r2
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8⟩ := r3
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i
    · change (R * (R * (R * N))) 0 j = _ * (R * (R * N)) 0 j + _ * (R * N) 0 j + _ * N 0 j
      simp only [z0, y0, x0]
      linear_combination (-N 0 j*t^3*u*w^2 - N 0 j*t^2*w^2 - N 0 j*t*u*w^2 - N 0 j*w^2) * h1
    · change (R * (R * (R * N))) 1 j = _ * (R * (R * N)) 1 j + _ * (R * N) 1 j + _ * N 1 j
      simp only [z1, y1, y3, x1, x3]
      linear_combination (-N 1 j*t^3*u*w^2 - N 1 j*t^2*w^2 - N 3 j*t^2*u*w^2 - N 3 j*t*w^2) * h1
    · change (R * (R * (R * N))) 2 j = _ * (R * (R * N)) 2 j + _ * (R * N) 2 j + _ * N 2 j
      simp only [z2, y2, y4, y6, x2, x4, x6]
      linear_combination (-N 2 j*t^5*u^5*w^6 + 2*N 2 j*t^5*u^3*w^4 - N 2 j*t^5*u*w^2 - N 2 j*t^4*u^4*w^6 + 2*N 2 j*t^4*u^2*w^4 - N 2 j*t^4*w^2 + 2*N 2 j*t^3*u^5*w^6 - N 2 j*t^3*u^3*w^6 - 4*N 2 j*t^3*u^3*w^4 + 2*N 2 j*t^3*u*w^4 - 2*N 2 j*t^3*u*w^3 + 3*N 2 j*t^3*u*w^2 + 2*N 2 j*t^2*u^4*w^6 - N 2 j*t^2*u^2*w^6 - 4*N 2 j*t^2*u^2*w^4 + 2*N 2 j*t^2*u^2*w^3 - 2*N 2 j*t^2*u^2*w^2 + 2*N 2 j*t^2*w^4 - 2*N 2 j*t^2*w^3 + 3*N 2 j*t^2*w^2 - N 2 j*t^2*w + N 2 j*t^2 - N 2 j*t*u^5*w^6 + 2*N 2 j*t*u^3*w^6 + 3*N 2 j*t*u^3*w^4 + 2*N 2 j*t*u^3*w^2 - N 2 j*t*u*w^6 - 5*N 2 j*t*u*w^4 + 3*N 2 j*t*u*w^3 - 7*N 2 j*t*u*w^2 - N 2 j*t*u - N 2 j*u^4*w^6 + 2*N 2 j*u^2*w^6 + 3*N 2 j*u^2*w^4 - N 2 j*u^2*w^3 + 3*N 2 j*u^2*w^2 - N 2 j*w^6 - 5*N 2 j*w^4 + 2*N 2 j*w^3 - 6*N 2 j*w^2 + N 2 j*w - 2*N 2 j + N 4 j*t^4*u^3*w^4 - N 4 j*t^4*u*w^2 - N 4 j*t^3*u^4*w^4 + N 4 j*t^3*u^2*w^4 + N 4 j*t^3*u^2*w^2 - N 4 j*t^3*w^2 - 2*N 4 j*t^2*u^3*w^4 + 2*N 4 j*t^2*u*w^2 + N 4 j*t*u^4*w^4 - N 4 j*t*u^2*w^4 - N 4 j*t*u^2*w^2 + 2*N 4 j*t*w^2 - 2*N 4 j*t*w + 2*N 4 j*t + N 4 j*u^3*w^4 - N 4 j*u*w^4 - 2*N 4 j*u*w^2 + N 4 j*u*w - 2*N 4 j*u + N 6 j*t^3*u^3*w^4 - N 6 j*t^3*u*w^2 + N 6 j*t^2*u^2*w^4 - N 6 j*t^2*w^2 - N 6 j*t*u^3*w^4 + N 6 j*t*u*w^4 + N 6 j*t*u*w^2 - N 6 j*u^2*w^4 + N 6 j*w^4 + N 6 j*w^2 - N 6 j*w + N 6 j) * h1 + (-N 2 j*t^4 + 2*N 2 j*t^2*w^2 + N 2 j*t^2*w + 3*N 2 j*t^2 - N 2 j*u^4*w^4 - N 2 j*u^4*w^3 - N 2 j*u^4*w^2 + 2*N 2 j*u^2*w^4 + 2*N 2 j*u^2*w^3 + 4*N 2 j*u^2*w^2 + N 2 j*u^2*w + N 2 j*u^2 - N 2 j*w^4 - N 2 j*w^3 - 5*N 2 j*w^2 - 2*N 2 j*w - 3*N 2 j - N 4 j*t^3 + N 4 j*t*w^2 + N 4 j*t*w + 3*N 4 j*t + N 4 j*u^3*w^2 + N 4 j*u^3*w + N 4 j*u^3 - 2*N 4 j*u*w^2 - 2*N 4 j*u*w - 3*N 4 j*u - N 6 j*t^2 - N 6 j*u^2*w^2 - N 6 j*u^2*w - N 6 j*u^2 + N 6 j*w^2 + N 6 j*w + 2*N 6 j) * h2
    · change (R * (R * (R * N))) 3 j = _ * (R * (R * N)) 3 j + _ * (R * N) 3 j + _ * N 3 j
      simp only [z3, y3, y1, x1, x3]
      linear_combination (-N 1 j*t^2*u*w^2 - N 1 j*t*w^2 - N 3 j*t*u*w^2 - N 3 j*w^2) * h1
    · change (R * (R * (R * N))) 4 j = _ * (R * (R * N)) 4 j + _ * (R * N) 4 j + _ * N 4 j
      simp only [z4, y4, y2, x2, x4, x6]
      linear_combination (N 2 j*t^4*u^3*w^5 - N 2 j*t^4*u*w^3 + N 2 j*t^3*u^4*w^4 + N 2 j*t^3*u^2*w^5 - N 2 j*t^3*u^2*w^2 - N 2 j*t^3*w^3 - N 2 j*t^2*u^3*w^5 + N 2 j*t^2*u^3*w^4 + N 2 j*t^2*u*w^3 - N 2 j*t^2*u*w^2 - N 2 j*t*u^4*w^4 - N 2 j*t*u^2*w^5 + N 2 j*t*u^2*w^2 + N 2 j*t*w^3 - 2*N 2 j*t*w^2 + 2*N 2 j*t*w - N 2 j*t - N 2 j*u^3*w^4 - N 2 j*u*w^5 - N 2 j*u*w^3 + N 2 j*u*w^2 - 2*N 2 j*u*w + N 2 j*u - N 4 j*t^3*u*w^3 + N 4 j*t^2*u^2*w^3 - N 4 j*t^2*u^2*w^2 - N 4 j*t^2*w^3 + N 4 j*t*u^3*w^2 + N 4 j*t*u*w^3 - N 4 j*t*u*w^2 + N 4 j*u^2*w^2 - N 4 j*w^3 + N 4 j*w^2 - N 6 j*t^2*u*w^3 - N 6 j*t*u^2*w^2 - N 6 j*t*w^3 - N 6 j*u*w^2) * h1 + (-N 2 j*t^3*w + N 2 j*t*w^3 + N 2 j*t*w^2 + 2*N 2 j*t*w - N 2 j*t - N 2 j*u^3*w^2 - N 2 j*u^3*w - N 2 j*u^3 - N 2 j*u*w^3 + 2*N 2 j*u - N 4 j*t^2*w^2 - N 4 j*u^2*w^4 - N 4 j*u^2*w^3 - N 4 j*u^2*w^2 + N 4 j*w^4 + N 4 j*w^3 + 2*N 4 j*w^2) * h2
    · change (R * (R * (R * N))) 5 j = _ * (R * (R * N)) 5 j + _ * (R * N) 5 j + _ * N 5 j
      simp only [z5, y5, y7, x5, x7]
      linear_combination (-N 5 j*t*u^3*w^4 - N 5 j*u^2*w^4 + N 7 j*t*u^2*w^3 + N 7 j*u*w^3) * h1
    · change (R * (R * (R * N))) 6 j = _ * (R * (R * N)) 6 j + _ * (R * N) 6 j + _ * N 6 j
      simp only [z6, y6, y2, x2, x4, x6]
      linear_combination (N 2 j*t^3*u^3*w^4 - N 2 j*t^3*u*w^2 + N 2 j*t^2*u^2*w^4 - N 2 j*t^2*w^2 - N 2 j*t*u^3*w^4 + N 2 j*t*u*w^4 + N 2 j*t*u*w^2 - N 2 j*u^2*w^4 + N 2 j*w^4 + N 2 j*w^2 - N 2 j*w + N 2 j - N 4 j*t^2*u*w^2 + N 4 j*t*u^2*w^2 - N 4 j*t*w^2 + N 4 j*u*w^2 - N 6 j*t*u*w^2 - N 6 j*w^2) * h1 + (-N 2 j*t^2 - N 2 j*u^2*w^2 - N 2 j*u^2*w - N 2 j*u^2 + N 2 j*w^2 + N 2 j*w + 2*N 2 j) * h2
    · change (R * (R * (R * N))) 7 j = _ * (R * (R * N)) 7 j + _ * (R * N) 7 j + _ * N 7 j
      simp only [z7, y7, y5, x5, x7]
      linear_combination (N 5 j*t*u^2*w^3 + N 5 j*u*w^3 - N 7 j*t*u*w^2 - N 7 j*w^2) * h1
    · change (R * (R * (R * N))) 8 j = _ * (R * (R * N)) 8 j + _ * (R * N) 8 j + _ * N 8 j
      simp only [z8, y8, x8]
      linear_combination (-N 8 j*t*u^3*w^4 - N 8 j*t*u*w^2 - N 8 j*u^2*w^4 - N 8 j*w^2) * h1
  have := key 1
  simpa [pow_succ, mul_assoc] using this

set_option maxHeartbeats 2000000 in
lemma pt1A (t u w : ℂ) (h1 : t * u = 1) (h2 : w ^ 2 = w - 1) : pt ![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] (toPair 3 (mk 9 (adoTable t u w))) = (1 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 0 0 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 1 1 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 2 2 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0
    simp [mk, adoTable]
    try linear_combination (-t^3*u*w^6 - t^2*w^6 + t*u*w^6 + w^6) * h1 + (t^4*w^2 + t^4*w + t^4 - t^2*w^4 - t^2*w^3 - t^2*w^2 + w^4 + w^3 - w - 1) * h2
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 0 3 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 1 4 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 2 5 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 1
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 0 6 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 1 7 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 2 8 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 2
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 3 0 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 4 1 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 5 2 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 0
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 3 3 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 4 4 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 5 5 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1
    simp [mk, adoTable]
    try linear_combination (t*u*w^6 + w^6) * h1 + (w^4 + w^3 - w - 1) * h2
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 3 6 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 4 7 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 5 8 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 2
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 6 0 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 7 1 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 8 2 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 0
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 6 3 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 7 4 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 8 5 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 1
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * mk 9 (adoTable t u w) 6 6 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * mk 9 (adoTable t u w) 7 7 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * mk 9 (adoTable t u w) 8 8 = (1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 2
    simp [mk, adoTable]
    try linear_combination (t*u*w^6 + w^6) * h1 + (w^4 + w^3 - w - 1) * h2

set_option maxHeartbeats 2000000 in
lemma pt2A (t u w : ℂ) (h1 : t * u = 1) (h2 : w ^ 2 = w - 1) : pt ![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] (toPair 3 ((mk 9 (adoTable t u w) * mk 9 (adoTable t u w)))) = (t^2 + u^2*w^2 - w^2 - 1 : ℂ) • 1 := by
  ext i j
  have r0 := rowA t u w (mk 9 (adoTable t u w)) 0
  have r1 := rowA t u w (mk 9 (adoTable t u w)) 1
  have r2 := rowA t u w (mk 9 (adoTable t u w)) 2
  have r3 := rowA t u w (mk 9 (adoTable t u w)) 3
  have r4 := rowA t u w (mk 9 (adoTable t u w)) 4
  have r5 := rowA t u w (mk 9 (adoTable t u w)) 5
  have r6 := rowA t u w (mk 9 (adoTable t u w)) 6
  have r7 := rowA t u w (mk 9 (adoTable t u w)) 7
  have r8 := rowA t u w (mk 9 (adoTable t u w)) 8
  fin_cases i <;> fin_cases j
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 0 0 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 1 1 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 2 2 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0
    obtain ⟨s0_0, _, _, _, _, _, _, _, _⟩ := r0
    obtain ⟨_, s1_1, _, _, _, _, _, _, _⟩ := r1
    obtain ⟨_, _, s2_2, _, _, _, _, _, _⟩ := r2
    rw [s0_0, s1_1, s2_2]
    simp [mk, adoTable]
    try linear_combination (t^5*u^3*w^8 - 2*t^5*u*w^6 + t^4*u^2*w^8 - 2*t^4*w^6 - 2*t^3*u^3*w^8 + t^3*u*w^8 + 4*t^3*u*w^6 - 2*t^2*u^2*w^8 + t^2*w^8 + 4*t^2*w^6 - t^2*w^5 + t^2*w^4 + t*u^3*w^8 - 2*t*u*w^8 - 2*t*u*w^6 - t*u*w^4 + u^2*w^8 - 2*w^8 - 2*w^6 - w^4) * h1 + (t^6*w^2 + t^6*w + t^6 - 2*t^4*w^4 - t^4*w^3 - t^4*w^2 + t^2*w^6 + t^2*w^5 + 4*t^2*w^4 + 2*t^2*w^3 + t^2*w^2 - t^2*w - t^2 + u^2*w^6 + u^2*w^5 - u^2*w^3 - u^2*w^2 - 2*w^6 - 2*w^5 - 2*w^4 + w^2 + w + 1) * h2
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 0 3 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 1 4 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 2 5 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 1
    obtain ⟨s0_0, _, _, _, _, _, _, _, _⟩ := r3
    obtain ⟨_, s1_1, _, _, _, _, _, _, _⟩ := r4
    obtain ⟨_, _, s2_2, _, _, _, _, _, _⟩ := r5
    rw [s0_0, s1_1, s2_2]
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 0 6 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 1 7 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 2 8 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 2
    obtain ⟨s0_0, _, _, _, _, _, _, _, _⟩ := r6
    obtain ⟨_, s1_1, _, _, _, _, _, _, _⟩ := r7
    obtain ⟨_, _, s2_2, _, _, _, _, _, _⟩ := r8
    rw [s0_0, s1_1, s2_2]
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 3 0 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 4 1 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 5 2 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 0
    obtain ⟨_, _, _, s0_3, _, _, _, _, _⟩ := r0
    obtain ⟨_, _, _, _, s1_4, _, _, _, _⟩ := r1
    obtain ⟨_, _, _, _, _, s2_5, _, _, _⟩ := r2
    rw [s0_3, s1_4, s2_5]
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 3 3 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 4 4 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 5 5 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1
    obtain ⟨_, _, _, s0_3, _, _, _, _, _⟩ := r3
    obtain ⟨_, _, _, _, s1_4, _, _, _, _⟩ := r4
    obtain ⟨_, _, _, _, _, s2_5, _, _, _⟩ := r5
    rw [s0_3, s1_4, s2_5]
    simp [mk, adoTable]
    try linear_combination (-t^2*w^3 + t^2*w^2 + t*u^3*w^8 - t*u*w^6 - t*u*w^2 + u^2*w^8 - w^6 - w^2) * h1 + (t^4*w + t^4 + t^2*w^4 + t^2*w^3 + t^2*w^2 - t^2*w - t^2 + u^2*w^6 + u^2*w^5 - u^2*w^3 - u^2*w^2 - w^4 - w^3 + w + 1) * h2
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 3 6 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 4 7 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 5 8 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 2
    obtain ⟨_, _, _, s0_3, _, _, _, _, _⟩ := r6
    obtain ⟨_, _, _, _, s1_4, _, _, _, _⟩ := r7
    obtain ⟨_, _, _, _, _, s2_5, _, _, _⟩ := r8
    rw [s0_3, s1_4, s2_5]
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 6 0 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 7 1 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 8 2 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 0
    obtain ⟨_, _, _, _, _, _, s0_6, _, _⟩ := r0
    obtain ⟨_, _, _, _, _, _, _, s1_7, _⟩ := r1
    obtain ⟨_, _, _, _, _, _, _, _, s2_8⟩ := r2
    rw [s0_6, s1_7, s2_8]
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 6 3 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 7 4 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 8 5 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 1
    obtain ⟨_, _, _, _, _, _, s0_6, _, _⟩ := r3
    obtain ⟨_, _, _, _, _, _, _, s1_7, _⟩ := r4
    obtain ⟨_, _, _, _, _, _, _, _, s2_8⟩ := r5
    rw [s0_6, s1_7, s2_8]
    simp [mk, adoTable]
    try ring
  · rw [pt_apply3]
    change (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 0 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 6 6 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 1 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 7 7 + (![t ^ 2, t ^ 2 * w ^ 2, t ^ 2 * w ^ 4] : Fin 3 → ℂ) 2 * (mk 9 (adoTable t u w) * mk 9 (adoTable t u w)) 8 8 = (t^2 + u^2*w^2 - w^2 - 1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 2
    obtain ⟨_, _, _, _, _, _, s0_6, _, _⟩ := r6
    obtain ⟨_, _, _, _, _, _, _, s1_7, _⟩ := r7
    obtain ⟨_, _, _, _, _, _, _, _, s2_8⟩ := r8
    rw [s0_6, s1_7, s2_8]
    simp [mk, adoTable]
    try linear_combination (t*u^3*w^8 + t*u*w^4 + u^2*w^8 + w^4) * h1 + (u^2*w^6 + u^2*w^5 - u^2*w^3 - u^2*w^2 + w^2 + w + 1) * h2

set_option maxHeartbeats 2000000 in
lemma rowL (a b Y : ℂ) (N : Matrix (Fin 16) (Fin 16) ℂ) (j : Fin 16) :
    (mk 16 (lgTable a b Y) * N) 0 j = (a^2) * N 0 j ∧
    (mk 16 (lgTable a b Y) * N) 1 j = (a) * N 4 j ∧
    (mk 16 (lgTable a b Y) * N) 2 j = (a) * N 8 j ∧
    (mk 16 (lgTable a b Y) * N) 3 j = (1) * N 12 j ∧
    (mk 16 (lgTable a b Y) * N) 4 j = (a) * N 1 j + (a^2 - 1) * N 4 j ∧
    (mk 16 (lgTable a b Y) * N) 5 j = (-1) * N 5 j ∧
    (mk 16 (lgTable a b Y) * N) 6 j = (a^2*b^2 - 1) * N 6 j + (-a*b) * N 9 j + (-Y*a*b) * N 12 j ∧
    (mk 16 (lgTable a b Y) * N) 7 j = (b) * N 13 j ∧
    (mk 16 (lgTable a b Y) * N) 8 j = (a) * N 2 j + (a^2 - 1) * N 8 j ∧
    (mk 16 (lgTable a b Y) * N) 9 j = (-a*b) * N 6 j + (Y) * N 12 j ∧
    (mk 16 (lgTable a b Y) * N) 10 j = (-1) * N 10 j ∧
    (mk 16 (lgTable a b Y) * N) 11 j = (b) * N 14 j ∧
    (mk 16 (lgTable a b Y) * N) 12 j = (1) * N 3 j + (-Y*a*b) * N 6 j + (Y) * N 9 j + (Y^2) * N 12 j ∧
    (mk 16 (lgTable a b Y) * N) 13 j = (b) * N 7 j + (b^2 - 1) * N 13 j ∧
    (mk 16 (lgTable a b Y) * N) 14 j = (b) * N 11 j + (b^2 - 1) * N 14 j ∧
    (mk 16 (lgTable a b Y) * N) 15 j = (b^2) * N 15 j := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_succ, lgTable] <;> ring

set_option maxHeartbeats 2000000 in
lemma cubL (a b Y : ℂ) (h : Y ^ 2 = (a ^ 2 - 1) * (1 - b ^ 2)) : mk 16 (lgTable a b Y) ^ 3 =
    (a^2 + b^2 - 1) • mk 16 (lgTable a b Y) ^ 2 + (-a^2*b^2 + a^2 + b^2) • mk 16 (lgTable a b Y) + (-a^2*b^2) • 1 := by
  generalize hR : mk 16 (lgTable a b Y) = R
  have key : ∀ N, R * (R * (R * N)) = (a^2 + b^2 - 1) • (R * (R * N)) + (-a^2*b^2 + a^2 + b^2) • (R * N) + (-a^2*b^2) • N := by
    intro N
    ext i j
    have r1 := rowL a b Y N j
    have r2 := rowL a b Y (R * N) j
    have r3 := rowL a b Y (R * (R * N)) j
    rw [hR] at r1 r2 r3
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩ := r1
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩ := r2
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩ := r3
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i
    · change (R * (R * (R * N))) 0 j = _ * (R * (R * N)) 0 j + _ * (R * N) 0 j + _ * N 0 j
      simp only [z0, y0, x0]
      ring
    · change (R * (R * (R * N))) 1 j = _ * (R * (R * N)) 1 j + _ * (R * N) 1 j + _ * N 1 j
      simp only [z1, y1, y4, x1, x4]
      ring
    · change (R * (R * (R * N))) 2 j = _ * (R * (R * N)) 2 j + _ * (R * N) 2 j + _ * N 2 j
      simp only [z2, y2, y8, x2, x8]
      ring
    · change (R * (R * (R * N))) 3 j = _ * (R * (R * N)) 3 j + _ * (R * N) 3 j + _ * N 3 j
      simp only [z3, y3, y12, x3, x6, x9, x12]
      linear_combination (N 12 j*Y^2 + N 12 j + N 3 j - N 6 j*Y*a*b + N 9 j*Y) * h
    · change (R * (R * (R * N))) 4 j = _ * (R * (R * N)) 4 j + _ * (R * N) 4 j + _ * N 4 j
      simp only [z4, y4, y1, x1, x4]
      ring
    · change (R * (R * (R * N))) 5 j = _ * (R * (R * N)) 5 j + _ * (R * N) 5 j + _ * N 5 j
      simp only [z5, y5, x5]
      ring
    · change (R * (R * (R * N))) 6 j = _ * (R * (R * N)) 6 j + _ * (R * N) 6 j + _ * N 6 j
      simp only [z6, y6, y9, y12, x3, x6, x9, x12]
      linear_combination (-N 12 j*Y^3*a*b - N 12 j*Y*a^3*b^3 - N 12 j*Y*a*b - N 3 j*Y*a*b + N 6 j*Y^2*a^2*b^2 + N 6 j*a^4*b^4 - N 9 j*Y^2*a*b - N 9 j*a^3*b^3) * h
    · change (R * (R * (R * N))) 7 j = _ * (R * (R * N)) 7 j + _ * (R * N) 7 j + _ * N 7 j
      simp only [z7, y7, y13, x7, x13]
      ring
    · change (R * (R * (R * N))) 8 j = _ * (R * (R * N)) 8 j + _ * (R * N) 8 j + _ * N 8 j
      simp only [z8, y8, y2, x2, x8]
      ring
    · change (R * (R * (R * N))) 9 j = _ * (R * (R * N)) 9 j + _ * (R * N) 9 j + _ * N 9 j
      simp only [z9, y9, y6, y12, x3, x6, x9, x12]
      linear_combination (N 12 j*Y^3 + N 12 j*Y*a^2*b^2 + N 12 j*Y + N 3 j*Y - N 6 j*Y^2*a*b - N 6 j*a^3*b^3 + N 9 j*Y^2 + N 9 j*a^2*b^2) * h
    · change (R * (R * (R * N))) 10 j = _ * (R * (R * N)) 10 j + _ * (R * N) 10 j + _ * N 10 j
      simp only [z10, y10, x10]
      ring
    · change (R * (R * (R * N))) 11 j = _ * (R * (R * N)) 11 j + _ * (R * N) 11 j + _ * N 11 j
      simp only [z11, y11, y14, x11, x14]
      ring
    · change (R * (R * (R * N))) 12 j = _ * (R * (R * N)) 12 j + _ * (R * N) 12 j + _ * N 12 j
      simp only [z12, y12, y3, y6, y9, x3, x6, x9, x12]
      linear_combination (N 12 j*Y^4 + N 12 j*Y^2*a^2*b^2 + 2*N 12 j*Y^2 + N 12 j + N 3 j*Y^2 + N 3 j - N 6 j*Y^3*a*b - N 6 j*Y*a^3*b^3 - N 6 j*Y*a*b + N 9 j*Y^3 + N 9 j*Y*a^2*b^2 + N 9 j*Y) * h
    · change (R * (R * (R * N))) 13 j = _ * (R * (R * N)) 13 j + _ * (R * N) 13 j + _ * N 13 j
      simp only [z13, y13, y7, x7, x13]
      ring
    · change (R * (R * (R * N))) 14 j = _ * (R * (R * N)) 14 j + _ * (R * N) 14 j + _ * N 14 j
      simp only [z14, y14, y11, x11, x14]
      ring
    · change (R * (R * (R * N))) 15 j = _ * (R * (R * N)) 15 j + _ * (R * N) 15 j + _ * N 15 j
      simp only [z15, y15, x15]
      ring
  have := key 1
  simpa [pow_succ, mul_assoc] using this

set_option maxHeartbeats 2000000 in
lemma pt1L (a b Y : ℂ) (h : Y ^ 2 = (a ^ 2 - 1) * (1 - b ^ 2)) (p : ℂ) (hp : p * a ^ 2 = 1) : pt ![p, -b ^ 2, -p, b ^ 2] (toPair 4 (mk 16 (lgTable a b Y))) = (1 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 0 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 1 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 2 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 3 3 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0
    simp [mk, lgTable]
    try linear_combination (1) * hp
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 0 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 1 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 2 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 3 7 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 1
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 0 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 1 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 2 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 3 11 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 2
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 0 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 1 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 2 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 3 15 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 3
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 4 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 5 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 6 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 7 3 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 0
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 4 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 5 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 6 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 7 7 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 1
    simp [mk, lgTable]
    try linear_combination (1 - b^2) * hp
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 4 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 5 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 6 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 7 11 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 2
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 4 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 5 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 6 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 7 15 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 3
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 8 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 9 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 10 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 11 3 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 0
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 8 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 9 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 10 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 11 7 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 1
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 8 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 9 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 10 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 11 11 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 2
    simp [mk, lgTable]
    try linear_combination (1) * hp
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 8 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 9 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 10 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 11 15 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 3
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 12 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 13 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 14 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 15 3 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 0
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 12 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 13 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 14 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 15 7 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 1
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 12 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 13 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 14 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 15 11 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 2
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * mk 16 (lgTable a b Y) 12 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * mk 16 (lgTable a b Y) 13 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * mk 16 (lgTable a b Y) 14 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * mk 16 (lgTable a b Y) 15 15 = (1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 3
    simp [mk, lgTable]
    try linear_combination (p) * h + (1 - b^2) * hp

set_option maxHeartbeats 2000000 in
lemma pt2L (a b Y : ℂ) (h : Y ^ 2 = (a ^ 2 - 1) * (1 - b ^ 2)) (p : ℂ) (hp : p * a ^ 2 = 1) : pt ![p, -b ^ 2, -p, b ^ 2] (toPair 4 ((mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)))) = (-a^2*b^2 + a^2 + b^2 - 1 : ℂ) • 1 := by
  ext i j
  have r0 := rowL a b Y (mk 16 (lgTable a b Y)) 0
  have r1 := rowL a b Y (mk 16 (lgTable a b Y)) 1
  have r2 := rowL a b Y (mk 16 (lgTable a b Y)) 2
  have r3 := rowL a b Y (mk 16 (lgTable a b Y)) 3
  have r4 := rowL a b Y (mk 16 (lgTable a b Y)) 4
  have r5 := rowL a b Y (mk 16 (lgTable a b Y)) 5
  have r6 := rowL a b Y (mk 16 (lgTable a b Y)) 6
  have r7 := rowL a b Y (mk 16 (lgTable a b Y)) 7
  have r8 := rowL a b Y (mk 16 (lgTable a b Y)) 8
  have r9 := rowL a b Y (mk 16 (lgTable a b Y)) 9
  have r10 := rowL a b Y (mk 16 (lgTable a b Y)) 10
  have r11 := rowL a b Y (mk 16 (lgTable a b Y)) 11
  have r12 := rowL a b Y (mk 16 (lgTable a b Y)) 12
  have r13 := rowL a b Y (mk 16 (lgTable a b Y)) 13
  have r14 := rowL a b Y (mk 16 (lgTable a b Y)) 14
  have r15 := rowL a b Y (mk 16 (lgTable a b Y)) 15
  fin_cases i <;> fin_cases j
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 0 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 1 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 2 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 3 3 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0
    obtain ⟨s0_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r0
    obtain ⟨_, s1_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r1
    obtain ⟨_, _, s2_2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r2
    obtain ⟨_, _, _, s3_3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r3
    rw [s0_0, s1_1, s2_2, s3_3]
    simp [mk, lgTable]
    try linear_combination (a^2 - 1) * hp
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 0 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 1 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 2 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 3 7 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 1
    obtain ⟨s0_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r4
    obtain ⟨_, s1_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r5
    obtain ⟨_, _, s2_2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r6
    obtain ⟨_, _, _, s3_3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r7
    rw [s0_0, s1_1, s2_2, s3_3]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 0 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 1 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 2 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 3 11 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 2
    obtain ⟨s0_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r8
    obtain ⟨_, s1_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r9
    obtain ⟨_, _, s2_2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r10
    obtain ⟨_, _, _, s3_3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r11
    rw [s0_0, s1_1, s2_2, s3_3]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 0 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 1 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 2 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 3 15 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 3
    obtain ⟨s0_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r12
    obtain ⟨_, s1_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r13
    obtain ⟨_, _, s2_2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r14
    obtain ⟨_, _, _, s3_3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := r15
    rw [s0_0, s1_1, s2_2, s3_3]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 4 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 5 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 6 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 7 3 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 0
    obtain ⟨_, _, _, _, s0_4, _, _, _, _, _, _, _, _, _, _, _⟩ := r0
    obtain ⟨_, _, _, _, _, s1_5, _, _, _, _, _, _, _, _, _, _⟩ := r1
    obtain ⟨_, _, _, _, _, _, s2_6, _, _, _, _, _, _, _, _, _⟩ := r2
    obtain ⟨_, _, _, _, _, _, _, s3_7, _, _, _, _, _, _, _, _⟩ := r3
    rw [s0_4, s1_5, s2_6, s3_7]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 4 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 5 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 6 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 7 7 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 1
    obtain ⟨_, _, _, _, s0_4, _, _, _, _, _, _, _, _, _, _, _⟩ := r4
    obtain ⟨_, _, _, _, _, s1_5, _, _, _, _, _, _, _, _, _, _⟩ := r5
    obtain ⟨_, _, _, _, _, _, s2_6, _, _, _, _, _, _, _, _, _⟩ := r6
    obtain ⟨_, _, _, _, _, _, _, s3_7, _, _, _, _, _, _, _, _⟩ := r7
    rw [s0_4, s1_5, s2_6, s3_7]
    simp [mk, lgTable]
    try linear_combination (-a^2*b^2*p) * h + (-a^2*b^2 + a^2 - b^4 + 2*b^2 - 1) * hp
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 4 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 5 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 6 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 7 11 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 2
    obtain ⟨_, _, _, _, s0_4, _, _, _, _, _, _, _, _, _, _, _⟩ := r8
    obtain ⟨_, _, _, _, _, s1_5, _, _, _, _, _, _, _, _, _, _⟩ := r9
    obtain ⟨_, _, _, _, _, _, s2_6, _, _, _, _, _, _, _, _, _⟩ := r10
    obtain ⟨_, _, _, _, _, _, _, s3_7, _, _, _, _, _, _, _, _⟩ := r11
    rw [s0_4, s1_5, s2_6, s3_7]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 4 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 5 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 6 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 7 15 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 3
    obtain ⟨_, _, _, _, s0_4, _, _, _, _, _, _, _, _, _, _, _⟩ := r12
    obtain ⟨_, _, _, _, _, s1_5, _, _, _, _, _, _, _, _, _, _⟩ := r13
    obtain ⟨_, _, _, _, _, _, s2_6, _, _, _, _, _, _, _, _, _⟩ := r14
    obtain ⟨_, _, _, _, _, _, _, s3_7, _, _, _, _, _, _, _, _⟩ := r15
    rw [s0_4, s1_5, s2_6, s3_7]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 8 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 9 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 10 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 11 3 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 0
    obtain ⟨_, _, _, _, _, _, _, _, s0_8, _, _, _, _, _, _, _⟩ := r0
    obtain ⟨_, _, _, _, _, _, _, _, _, s1_9, _, _, _, _, _, _⟩ := r1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, s2_10, _, _, _, _, _⟩ := r2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, s3_11, _, _, _, _⟩ := r3
    rw [s0_8, s1_9, s2_10, s3_11]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 8 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 9 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 10 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 11 7 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 1
    obtain ⟨_, _, _, _, _, _, _, _, s0_8, _, _, _, _, _, _, _⟩ := r4
    obtain ⟨_, _, _, _, _, _, _, _, _, s1_9, _, _, _, _, _, _⟩ := r5
    obtain ⟨_, _, _, _, _, _, _, _, _, _, s2_10, _, _, _, _, _⟩ := r6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, s3_11, _, _, _, _⟩ := r7
    rw [s0_8, s1_9, s2_10, s3_11]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 8 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 9 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 10 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 11 11 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 2
    obtain ⟨_, _, _, _, _, _, _, _, s0_8, _, _, _, _, _, _, _⟩ := r8
    obtain ⟨_, _, _, _, _, _, _, _, _, s1_9, _, _, _, _, _, _⟩ := r9
    obtain ⟨_, _, _, _, _, _, _, _, _, _, s2_10, _, _, _, _, _⟩ := r10
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, s3_11, _, _, _, _⟩ := r11
    rw [s0_8, s1_9, s2_10, s3_11]
    simp [mk, lgTable]
    try linear_combination (-b^2) * h + (a^2 - 1) * hp
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 8 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 9 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 10 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 11 15 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 2 3
    obtain ⟨_, _, _, _, _, _, _, _, s0_8, _, _, _, _, _, _, _⟩ := r12
    obtain ⟨_, _, _, _, _, _, _, _, _, s1_9, _, _, _, _, _, _⟩ := r13
    obtain ⟨_, _, _, _, _, _, _, _, _, _, s2_10, _, _, _, _, _⟩ := r14
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, s3_11, _, _, _, _⟩ := r15
    rw [s0_8, s1_9, s2_10, s3_11]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 12 0 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 13 1 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 14 2 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 15 3 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, s0_12, _, _, _⟩ := r0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, s1_13, _, _⟩ := r1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s2_14, _⟩ := r2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s3_15⟩ := r3
    rw [s0_12, s1_13, s2_14, s3_15]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 12 4 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 13 5 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 14 6 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 15 7 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, s0_12, _, _, _⟩ := r4
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, s1_13, _, _⟩ := r5
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s2_14, _⟩ := r6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s3_15⟩ := r7
    rw [s0_12, s1_13, s2_14, s3_15]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 12 8 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 13 9 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 14 10 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 15 11 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, s0_12, _, _, _⟩ := r8
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, s1_13, _, _⟩ := r9
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s2_14, _⟩ := r10
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s3_15⟩ := r11
    rw [s0_12, s1_13, s2_14, s3_15]
    simp [mk, lgTable]
    try ring
  · rw [pt_apply4]
    change (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 0 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 12 12 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 1 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 13 13 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 2 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 14 14 + (![p, -b ^ 2, -p, b ^ 2] : Fin 4 → ℂ) 3 * (mk 16 (lgTable a b Y) * mk 16 (lgTable a b Y)) 15 15 = (-a^2*b^2 + a^2 + b^2 - 1) * (1 : Matrix (Fin 4) (Fin 4) ℂ) 3 3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, s0_12, _, _, _⟩ := r12
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, s1_13, _, _⟩ := r13
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s2_14, _⟩ := r14
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s3_15⟩ := r15
    rw [s0_12, s1_13, s2_14, s3_15]
    simp [mk, lgTable]
    try linear_combination (Y^2*p + a^2*p + b^2*p) * h + (-a^2*b^2 + a^2 - b^4 + 2*b^2 - 1) * hp


lemma pt_lin (h : ι → ℂ) (x y z : ℂ) (A B C : Matrix (ι × ι) (ι × ι) ℂ) :
    pt h (x • A + y • B + z • C) = x • pt h A + y • pt h B + z • pt h C := by
  ext a b
  simp only [pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

section two
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- both two-strand traces are the same scalar -/
def Same (h : ι → ℂ) (g : κ → ℂ) (A : Matrix (ι × ι) (ι × ι) ℂ) (B : Matrix (κ × κ) (κ × κ) ℂ) : Prop :=
  ∃ c : ℂ, pt h A = c • (1 : Matrix ι ι ℂ) ∧ pt g B = c • (1 : Matrix κ κ ℂ)

lemma same_lin {h : ι → ℂ} {g : κ → ℂ} {A A' A'' : Matrix (ι × ι) (ι × ι) ℂ}
    {B B' B'' : Matrix (κ × κ) (κ × κ) ℂ} (x y z : ℂ)
    (h1 : Same h g A B) (h2 : Same h g A' B') (h3 : Same h g A'' B'') :
    Same h g (x • A + y • A' + z • A'') (x • B + y • B' + z • B'') := by
  obtain ⟨c, c1, c2⟩ := h1
  obtain ⟨d, d1, d2⟩ := h2
  obtain ⟨e, e3, e4⟩ := h3
  refine ⟨x * c + y * d + z * e, ?_, ?_⟩
  · rw [pt_lin, c1, d1, e3]; simp only [smul_smul, ← add_smul]
  · rw [pt_lin, c2, d2, e4]; simp only [smul_smul, ← add_smul]

lemma inv_rec {R : Matrix (ι × ι) (ι × ι) ℂ} {x y z : ℂ} (hz : z ≠ 0)
    (hR : R ^ 3 = x • R ^ 2 + y • R + z • 1) :
    R⁻¹ = z⁻¹ • R ^ 2 + (-(z⁻¹ * x)) • R + (-(z⁻¹ * y)) • 1 ∧
    R⁻¹ ^ 2 = z⁻¹ • R + (-(z⁻¹ * x)) • 1 + (-(z⁻¹ * y)) • R⁻¹ ∧
    ∀ k, R⁻¹ ^ (k + 3) = z⁻¹ • R⁻¹ ^ k + (-(z⁻¹ * x)) • R⁻¹ ^ (k + 1) + (-(z⁻¹ * y)) • R⁻¹ ^ (k + 2) := by
  have h1 : R * (z⁻¹ • R ^ 2 + (-(z⁻¹ * x)) • R + (-(z⁻¹ * y)) • 1) = 1 := by
    have e : R * (z⁻¹ • R ^ 2 + (-(z⁻¹ * x)) • R + (-(z⁻¹ * y)) • 1) =
        z⁻¹ • (R ^ 3 - x • R ^ 2 - y • R) := by
      rw [neg_smul, neg_smul, mul_add, mul_add, mul_neg, mul_neg, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_one, ← pow_succ', ← pow_two, smul_sub, smul_sub, smul_smul, smul_smul]
      abel
    rw [e, hR]
    have : x • R ^ 2 + y • R + z • (1 : Matrix (ι × ι) (ι × ι) ℂ) - x • R ^ 2 - y • R = z • 1 := by abel
    rw [this, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have h2 : R⁻¹ = z⁻¹ • R ^ 2 + (-(z⁻¹ * x)) • R + (-(z⁻¹ * y)) • 1 := Matrix.inv_eq_right_inv h1
  have h3 : R⁻¹ * R = 1 := by rw [h2]; exact mul_eq_one_comm.mp h1
  have h4 : R⁻¹ ^ 2 = z⁻¹ • R + (-(z⁻¹ * x)) • 1 + (-(z⁻¹ * y)) • R⁻¹ := by
    rw [pow_two]
    nth_rewrite 2 [h2]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, h3, pow_two, ← mul_assoc, h3,
      one_mul]
  refine ⟨h2, h4, fun k => ?_⟩
  have h5 : R⁻¹ ^ 3 = z⁻¹ • 1 + (-(z⁻¹ * x)) • R⁻¹ + (-(z⁻¹ * y)) • R⁻¹ ^ 2 := by
    have h6 : R⁻¹ ^ 3 = R⁻¹ * R⁻¹ ^ 2 := pow_succ' _ 2
    rw [h6]
    conv_lhs => rw [h4]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, h3, ← pow_two]
  rw [pow_add _ k 3, h5, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ,
    ← pow_add]

lemma three {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hs : ∀ k, P k → P (k + 1) → P (k + 2) → P (k + 3)) (k : ℕ) : P k := by
  have : ∀ k, P k ∧ P (k + 1) ∧ P (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1, h2⟩
    | succ k ih => exact ⟨ih.2.1, ih.2.2, hs k ih.1 ih.2.1 ih.2.2⟩
  exact (this k).1

lemma same_pow {h : ι → ℂ} {g : κ → ℂ} {R : Matrix (ι × ι) (ι × ι) ℂ} {L : Matrix (κ × κ) (κ × κ) ℂ}
    {x y z : ℂ} (hz : z ≠ 0) (hR : R ^ 3 = x • R ^ 2 + y • R + z • 1) (hL : L ^ 3 = x • L ^ 2 + y • L + z • 1)
    (h0 : Same h g 1 1) (h1 : Same h g R L) (h2 : Same h g (R ^ 2) (L ^ 2)) (s : Bool) (k : ℕ) :
    Same h g ((if s then R else R⁻¹) ^ k) ((if s then L else L⁻¹) ^ k) := by
  obtain ⟨r1, r2, r3⟩ := inv_rec hz hR
  obtain ⟨l1, l2, l3⟩ := inv_rec hz hL
  cases s
  · simp only [Bool.false_eq_true, if_false]
    have i1 : Same h g R⁻¹ L⁻¹ := by rw [r1, l1]; exact same_lin _ _ _ h2 h1 h0
    refine three (P := fun k => Same h g (R⁻¹ ^ k) (L⁻¹ ^ k)) ?_ ?_ ?_ ?_ k
    · simpa using h0
    · simpa using i1
    · show Same h g (R⁻¹ ^ 2) (L⁻¹ ^ 2)
      rw [r2, l2]; exact same_lin _ _ _ h1 h0 i1
    · intro k a b c
      show Same h g (R⁻¹ ^ (k + 3)) (L⁻¹ ^ (k + 3))
      rw [r3, l3]; exact same_lin _ _ _ a b c
  · simp only [if_true]
    refine three (P := fun k => Same h g (R ^ k) (L ^ k)) ?_ ?_ h2 ?_ k
    · simpa using h0
    · simpa using h1
    · intro k a b c
      have e1 : R ^ (k + 3) = x • R ^ (k + 2) + y • R ^ (k + 1) + z • R ^ k := by
        rw [pow_add _ k 3, hR, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
          ← pow_succ, ← pow_add]
      have e2 : L ^ (k + 3) = x • L ^ (k + 2) + y • L ^ (k + 1) + z • L ^ k := by
        rw [pow_add _ k 3, hL, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
          ← pow_succ, ← pow_add]
      show Same h g (R ^ (k + 3)) (L ^ (k + 3))
      rw [e1, e2]; exact same_lin _ _ _ c b a

lemma same_chain {h : ι → ℂ} {g : κ → ℂ} {R : Matrix (ι × ι) (ι × ι) ℂ} {L : Matrix (κ × κ) (κ × κ) ℂ}
    (H : ∀ (s : Bool) (k : ℕ), Same h g ((if s then R else R⁻¹) ^ k) ((if s then L else L⁻¹) ^ k))
    (a : List (ℕ × Bool)) : ∃ c : ℂ, opInv h (rep R (chain a)) = c • (1 : Matrix ι ι ℂ) ∧
      opInv g (rep L (chain a)) = c • (1 : Matrix κ κ ℂ) := by
  induction a with
  | nil => exact ⟨1, opInv_nil R h, opInv_nil L g⟩
  | cons p a ih =>
    obtain ⟨k, s⟩ := p
    obtain ⟨d, d1, d2⟩ := ih
    obtain ⟨c, c1, c2⟩ := H s k
    exact ⟨c * d, opInv_cons R h k s (chain a) c1 d1, opInv_cons L g k s (chain a) c2 d2⟩

end two

lemma pair_eq (m : ℕ) (f : ℕ → ℕ → ℂ) : pairMatrix m f = toPair m (mk (m * m) f) := by
  ext p q
  simp [pairMatrix, toPair, mk, finProdFinEquiv, add_comm]

lemma toPair_cub {m : ℕ} {M : Matrix (Fin (m * m)) (Fin (m * m)) ℂ} {x y z : ℂ}
    (h : M ^ 3 = x • M ^ 2 + y • M + z • 1) :
    toPair m M ^ 3 = x • toPair m M ^ 2 + y • toPair m M + z • 1 := by
  unfold toPair
  rw [← map_pow, h, map_add, map_add, map_smul, map_smul, map_smul, map_one, map_pow]

lemma toPair_sq {m : ℕ} (M : Matrix (Fin (m * m)) (Fin (m * m)) ℂ) : toPair m M ^ 2 = toPair m (M * M) := by
  unfold toPair; rw [← map_pow, pow_two]

lemma pt_one (h : ι → ℂ) (hs : ∑ q, h q = 0) : pt h 1 = (0 : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext a b
  simp only [pt, one_apply, Prod.mk.injEq, and_true, zero_smul, Matrix.zero_apply]
  by_cases hab : a = b <;> simp [hab, hs]

lemma om : ω ^ 2 = ω - 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have : ω = 1 / 2 + (Real.sqrt 3 : ℝ) / 2 * Complex.I := by
    unfold ω
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast; ring
  rw [this]
  linear_combination (-1 / 4 : ℂ) * h3 + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq

end AdoB

open AdoB in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057_c2.main := by
  intro t Y ht hY a
  have hw := om
  have hw0 : ω ≠ 0 := Complex.exp_ne_zero _
  have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  have hp : (t ^ 2)⁻¹ * t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ht)
  have cA := toPair_cub (m := 3) (cubA t t⁻¹ ω h1 hw)
  have cL := toPair_cub (m := 4) (cubL t (ω * t⁻¹) Y hY)
  have q1 : t ^ 2 * (ω * t⁻¹) ^ 2 = ω ^ 2 := by
    linear_combination (ω ^ 2 * (t * t⁻¹ + 1)) * h1
  have x1 := pt1A t t⁻¹ ω h1 hw
  have x2 := pt2A t t⁻¹ ω h1 hw
  have y1 := pt1L t (ω * t⁻¹) Y hY _ hp
  have y2 := pt2L t (ω * t⁻¹) Y hY _ hp
  rw [pair_eq, pair_eq]
  apply same_chain
  refine same_pow (x := t ^ 2 + (ω * t⁻¹) ^ 2 - 1) (y := t ^ 2 + (ω * t⁻¹) ^ 2 - ω ^ 2) (z := -ω ^ 2)
    (neg_ne_zero.mpr (pow_ne_zero 2 hw0)) ?_ ?_ ?_ ?_ ?_
  · rw [cA]; congr 3 <;> ring
  · rw [cL, show -t ^ 2 * (ω * t⁻¹) ^ 2 + t ^ 2 + (ω * t⁻¹) ^ 2 = t ^ 2 + (ω * t⁻¹) ^ 2 - ω ^ 2 by
      linear_combination -q1, show -t ^ 2 * (ω * t⁻¹) ^ 2 = -ω ^ 2 by linear_combination -q1]
  · refine ⟨0, pt_one _ ?_, pt_one _ ?_⟩
    · simp [Fin.sum_univ_three]
      linear_combination (t ^ 2 * (ω ^ 2 + ω + 1)) * hw
    · simp [Fin.sum_univ_four]
  · exact ⟨1, x1, y1⟩
  · refine ⟨t ^ 2 + (ω * t⁻¹) ^ 2 - 1 - ω ^ 2, ?_, ?_⟩
    · rw [toPair_sq, x2]; congr 1; ring
    · rw [toPair_sq, y2]; congr 1; linear_combination -q1
