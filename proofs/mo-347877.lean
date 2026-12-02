import OMAStatements.S_mo_347877
import Mathlib

namespace OMA.W223h
open OMA.S_mo_347877 Matrix

def IsHad (N : ℕ) : Prop := ∃ H : Matrix (Fin N) (Fin N) ℝ,
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ Hᵀ * H = (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem had2 : IsHad 2 := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem had_mul {a b : ℕ} (ha : IsHad a) (hb : IsHad b) : IsHad (a * b) := by
  obtain ⟨A, hA1, hA2⟩ := ha
  obtain ⟨B, hB1, hB2⟩ := hb
  refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B), ?_, ?_⟩
  · intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rcases hA1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 with h | h <;>
      rcases hB1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 with h' | h' <;>
      rw [h, h'] <;> norm_num
  · rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA2, hB2]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Nat.cast_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => hij (finProdFinEquiv.symm.injective h)
      rw [if_neg hij]
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 => this (Prod.ext h1 h2)
        rw [if_neg h2]; simp
      · rw [if_neg h1]; simp

theorem had4 : ∀ k : ℕ, IsHad (4 ^ k) := by
  intro k
  induction k with
  | zero =>
    show IsHad 1
    refine ⟨1, ?_, ?_⟩
    · intro i j
      have : i = j := Subsingleton.elim _ _
      subst this; simp
    · simp
  | succ k ih =>
    rw [pow_succ]
    have h4 : IsHad (2 * 2) := had_mul had2 had2
    exact had_mul ih h4

theorem cs {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : Hᵀ * H = (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))
    (A B : Finset (Fin N)) : (∑ a ∈ A, ∑ b ∈ B, H a b) ^ 2 ≤ N * A.card * B.card := by
  classical
  let y : Fin N → ℝ := fun b => if b ∈ B then 1 else 0
  have hg : ∀ a, ∑ b ∈ B, H a b = (H *ᵥ y) a := by
    intro a
    simp only [Matrix.mulVec, dotProduct, y, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hyy : y ⬝ᵥ y = B.card := by
    simp only [dotProduct, y, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have htot : ∑ a, (H *ᵥ y) a ^ 2 = N * B.card := by
    have e1 : ∑ a, (H *ᵥ y) a ^ 2 = (H *ᵥ y) ⬝ᵥ (H *ᵥ y) := by
      simp only [dotProduct, sq]
    rw [e1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hH,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, hyy, smul_eq_mul]
  simp only [hg]
  calc (∑ a ∈ A, (H *ᵥ y) a) ^ 2 ≤ A.card * ∑ a ∈ A, (H *ᵥ y) a ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A.card * ∑ a, (H *ᵥ y) a ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = N * A.card * B.card := by rw [htot]; ring

noncomputable def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

noncomputable def Bm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  fun i j => J (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    H (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

noncomputable def P {N : ℕ} (S : Finset (Fin (2 * N))) (s : Fin 2) : Finset (Fin N) :=
  Finset.univ.filter (fun a => finProdFinEquiv (s, a) ∈ S)

theorem sumS {N : ℕ} (S : Finset (Fin (2 * N))) (g : Fin 2 × Fin N → ℝ) :
    ∑ i ∈ S, g (finProdFinEquiv.symm i) = ∑ a ∈ P S 0, g (0, a) + ∑ a ∈ P S 1, g (1, a) := by
  classical
  have h1 : ∑ i ∈ S, g (finProdFinEquiv.symm i) =
      ∑ i, if i ∈ S then g (finProdFinEquiv.symm i) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Equiv.symm_apply_apply, P, Finset.sum_filter]

theorem cutsum {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (S T : Finset (Fin (2 * N))) :
    ∑ i ∈ S, ∑ j ∈ T, Bm H i j =
      (∑ a ∈ P S 0, ∑ b ∈ P T 1, H a b) - ∑ a ∈ P S 1, ∑ b ∈ P T 0, H a b := by
  unfold Bm
  rw [sumS S (fun p => ∑ j ∈ T, J p.1 (finProdFinEquiv.symm j).1 * H p.2 (finProdFinEquiv.symm j).2)]
  have h2 : ∀ (s : Fin 2) (a : Fin N),
      ∑ j ∈ T, J s (finProdFinEquiv.symm j).1 * H a (finProdFinEquiv.symm j).2
      = ∑ b ∈ P T 0, J s 0 * H a b + ∑ b ∈ P T 1, J s 1 * H a b :=
    fun s a => sumS T (fun q => J s q.1 * H a q.2)
  simp only [h2]
  simp [J, sub_eq_add_neg]

theorem pcard {N : ℕ} (S T : Finset (Fin (2 * N))) (hST : Disjoint S T) (s : Fin 2) :
    ((P S s).card : ℝ) + (P T s).card ≤ N := by
  have hd : Disjoint (P S s) (P T s) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hST h1 h2
  have := Finset.card_le_univ (P S s ∪ P T s)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at this
  exact_mod_cast this

theorem half {k : ℕ} (X s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : X ^ 2 ≤ ((4 ^ k : ℕ) : ℝ) * s * t) : |X| ≤ 2 ^ k * ((s + t) / 2) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have e : ((4 ^ k : ℕ) : ℝ) = (2 ^ k) ^ 2 := by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e] at h
  have h2 : s * t ≤ ((s + t) / 2) ^ 2 := by nlinarith [sq_nonneg (s - t)]
  have h3 : (0:ℝ) ≤ (2 ^ k) ^ 2 := by positivity
  calc X ^ 2 ≤ (2 ^ k) ^ 2 * s * t := h
    _ = (2 ^ k) ^ 2 * (s * t) := by ring
    _ ≤ (2 ^ k) ^ 2 * ((s + t) / 2) ^ 2 := mul_le_mul_of_nonneg_left h2 h3
    _ = (2 ^ k * ((s + t) / 2)) ^ 2 := by ring

theorem cutbound {k : ℕ} (H : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ)
    (hH : Hᵀ * H = ((4 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ))
    (S T : Finset (Fin (2 * 4 ^ k))) (hST : Disjoint S T) :
    |∑ i ∈ S, ∑ j ∈ T, Bm H i j| ≤ 2 ^ k * 4 ^ k := by
  rw [cutsum]
  have h1 := half (k := k) _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (cs H hH (P S 0) (P T 1))
  have h2 := half (k := k) _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (cs H hH (P S 1) (P T 0))
  have c0 := pcard S T hST 0
  have c1 := pcard S T hST 1
  push_cast at c0 c1
  have hk : (0:ℝ) < 2 ^ k := by positivity
  calc |(∑ a ∈ P S 0, ∑ b ∈ P T 1, H a b) - ∑ a ∈ P S 1, ∑ b ∈ P T 0, H a b|
      ≤ |∑ a ∈ P S 0, ∑ b ∈ P T 1, H a b| + |∑ a ∈ P S 1, ∑ b ∈ P T 0, H a b| := abs_sub _ _
    _ ≤ 2 ^ k * ((((P S 0).card : ℝ) + (P T 1).card) / 2) +
        2 ^ k * ((((P S 1).card : ℝ) + (P T 0).card) / 2) := add_le_add h1 h2
    _ = 2 ^ k * (((((P S 0).card : ℝ) + (P T 0).card) + (((P S 1).card : ℝ) + (P T 1).card)) / 2) := by ring
    _ ≤ 2 ^ k * 4 ^ k := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        linarith

theorem bdd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r | ∃ S T : Finset (Fin n), Disjoint S T ∧ r = |∑ i ∈ S, ∑ j ∈ T, M i j|} := by
  have hfin : Set.Finite {r | ∃ S T : Finset (Fin n), Disjoint S T ∧ r = |∑ i ∈ S, ∑ j ∈ T, M i j|} := by
    apply Set.Finite.subset (Set.finite_range
      (fun p : Finset (Fin n) × Finset (Fin n) => |∑ i ∈ p.1, ∑ j ∈ p.2, M i j|))
    rintro r ⟨S, T, -, rfl⟩
    exact ⟨(S, T), rfl⟩
  exact hfin.bddAbove

theorem cut_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c) :
    cutNorm (c • M) = c * cutNorm M := by
  unfold cutNorm
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Matrix.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨S, T, hST, rfl⟩
    refine ⟨_, ⟨S, T, hST, rfl⟩, ?_⟩
    simp only [← Finset.mul_sum]
    rw [abs_mul, abs_of_nonneg hc]
  · rintro ⟨_, ⟨S, T, hST, rfl⟩, rfl⟩
    refine ⟨S, T, hST, ?_⟩
    simp only [← Finset.mul_sum]
    rw [abs_mul, abs_of_nonneg hc]

theorem aux : ∀ k : ℕ, ∃ M : Matrix (Fin (2 * 4 ^ k)) (Fin (2 * 4 ^ k)) ℝ,
    InK M ∧ cutNorm M = 1 ∧ (2 : ℝ) ^ k ≤ ∑ i, ∑ j, |M i j| := by
  intro k
  obtain ⟨H, hH1, hH2⟩ := had4 k
  have hNpos : 0 < 4 ^ k := by positivity
  have habs : ∀ a b, |H a b| = 1 := by
    intro a b; rcases hH1 a b with h | h <;> rw [h] <;> norm_num
  have full : ∀ g : Fin 2 × Fin (4 ^ k) → Fin 2 × Fin (4 ^ k) → ℝ,
      ∑ i : Fin (2 * 4 ^ k), ∑ j : Fin (2 * 4 ^ k), g (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) =
      ∑ p, ∑ q, g p q := by
    intro g
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 4 ^ k))]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 4 ^ k))]
    simp
  have hsum : ∑ i, ∑ j, Bm H i j = 0 := by
    unfold Bm
    rw [full (fun p q => J p.1 q.1 * H p.2 q.2)]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, J, Finset.sum_add_distrib]
  have hl1 : ∑ i, ∑ j, |Bm H i j| = 2 * 4 ^ k * 4 ^ k := by
    unfold Bm
    rw [full (fun p q => |J p.1 q.1 * H p.2 q.2|)]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, J, Finset.sum_add_distrib, abs_mul, habs]
    ring
  have hdiag : ∀ i, Bm H i i = 0 := by
    intro i
    unfold Bm
    have : ∀ s : Fin 2, J s s = 0 := by intro s; fin_cases s <;> simp [J]
    rw [this]; ring
  have hup : cutNorm (Bm H) ≤ 2 ^ k * 4 ^ k := by
    apply csSup_le
    · exact ⟨0, ∅, ∅, by simp, by simp⟩
    · rintro r ⟨S, T, hST, rfl⟩
      exact cutbound H hH2 S T hST
  have hlow : 1 ≤ cutNorm (Bm H) := by
    apply le_csSup (bdd _)
    refine ⟨{finProdFinEquiv (0, ⟨0, hNpos⟩)}, {finProdFinEquiv (1, ⟨0, hNpos⟩)}, ?_, ?_⟩
    · rw [Finset.disjoint_singleton]
      intro h
      have := finProdFinEquiv.injective h
      simp at this
    · simp only [Finset.sum_singleton, Bm, Equiv.symm_apply_apply]
      simp [J, habs]
  have hcpos : 0 < cutNorm (Bm H) := by linarith
  refine ⟨(cutNorm (Bm H))⁻¹ • Bm H, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i; simp [hdiag i]
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hsum, mul_zero]
  · rw [cut_smul _ _ (by positivity)]
    exact inv_mul_cancel₀ hcpos.ne'
  · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    rw [hl1, abs_of_pos (by positivity), ← div_eq_inv_mul, le_div_iff₀ hcpos]
    have hk : (0:ℝ) < 2 ^ k := by positivity
    have h4 : (0:ℝ) < 4 ^ k := by positivity
    have e : (2:ℝ) ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
    calc (2:ℝ) ^ k * cutNorm (Bm H) ≤ 2 ^ k * (2 ^ k * 4 ^ k) := mul_le_mul_of_nonneg_left hup hk.le
      _ = 4 ^ k * 4 ^ k := by rw [← mul_assoc, e]
      _ ≤ 2 * 4 ^ k * 4 ^ k := by nlinarith [mul_pos h4 h4]

end OMA.W223h

theorem OMA.solution : type_of% @OMA.S_mo_347877.main := OMA.W223h.aux
