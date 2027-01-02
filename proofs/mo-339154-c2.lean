import OMAStatements.S_mo_339154_c2
import Mathlib

namespace P4O
open OMA.S_mo_339154_c2 Matrix

variable {n : ℕ}

abbrev E (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := single a b 1

def s (i k : Fin n) : ℝ := if k = i then -1 else 1

def Dm (i : Fin n) : Matrix (Fin n) (Fin n) ℝ := diagonal (s i)

theorem Dm_orth (i : Fin n) : Dm i * (Dm i).transpose = 1 := by
  ext k l
  simp [Dm, s, diagonal_transpose, one_apply, diagonal_apply]
  split_ifs <;> simp_all

theorem Dm_apply (i : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    (Dm i * A * (Dm i).transpose) k l = s i k * A k l * s i l := by
  simp [Dm, diagonal_transpose, diagonal_mul, mul_diagonal]

theorem dtrick (U : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (hU : OInvariant U) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ U) {i j : Fin n} (hij : i ≠ j) : (4 : ℝ) • (A i j • E i j + A j i • E j i) ∈ U := by
  have h1 := U.sub_mem hA (hU _ (Dm_orth i) A hA)
  have h2 := U.sub_mem h1 (hU _ (Dm_orth j) _ h1)
  convert h2 using 1
  ext k l
  simp only [Matrix.sub_apply, Dm_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, s, smul_eq_mul]
  have hji : j ≠ i := Ne.symm hij
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
    simp_all [eq_comm (b := k), eq_comm (b := l)] <;> ring

def P (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := of fun k l => if σ l = k then 1 else 0

theorem P_apply (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    (P σ * A * (P σ).transpose) k l = A (σ.symm k) (σ.symm l) := by
  simp [P, mul_apply, ← Equiv.eq_symm_apply, Finset.sum_ite_eq', ite_mul]

theorem P_orth (σ : Equiv.Perm (Fin n)) : P σ * (P σ).transpose = 1 := by
  have h : ∀ k l, (P σ * (1 : Matrix (Fin n) (Fin n) ℝ) * (P σ).transpose) k l = (1 : Matrix (Fin n) (Fin n) ℝ) k l := by
    intro k l; rw [P_apply]; simp [one_apply]
  ext k l; rw [← h, Matrix.mul_one]

theorem P_single (σ : Equiv.Perm (Fin n)) (a b : Fin n) : P σ * E a b * (P σ).transpose = E (σ a) (σ b) := by
  ext k l; rw [P_apply]; simp only [single_apply, Equiv.eq_symm_apply]

theorem perm_exists {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) : ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j := by
  let t1 := Equiv.swap a i
  have h1 : t1 b ≠ i := by
    intro h; apply hab; apply t1.injective; rw [h]; simp [t1]
  refine ⟨Equiv.swap (t1 b) j * t1, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    have : t1 a = i := by simp [t1]
    rw [this, Equiv.swap_apply_of_ne_of_ne h1.symm hij]
  · simp [Equiv.Perm.mul_apply]

def v (i j k : Fin n) : ℝ := if k = i then 1 else if k = j then -2 else 0

noncomputable def H (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := 1 - (2 / 5 : ℝ) • vecMulVec (v i j) (v i j)

theorem H_orth {i j : Fin n} (hij : i ≠ j) : H i j * (H i j).transpose = 1 := by
  have hv : v i j ⬝ᵥ v i j = 5 := by
    rw [dotProduct, Fintype.sum_eq_add i j hij]
    · simp [v, hij.symm]; norm_num
    · intro k hk; simp [v, hk.1, hk.2]
  have hM : vecMulVec (v i j) (v i j) * vecMulVec (v i j) (v i j) = (5 : ℝ) • vecMulVec (v i j) (v i j) := by
    rw [vecMulVec_mul_vecMulVec, ← hv]
    ext k l; simp [vecMulVec_apply, smul_eq_mul]; ring
  simp only [H, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hM, smul_smul]
  module

theorem conj_single (Q : Matrix (Fin n) (Fin n) ℝ) (a b k l : Fin n) :
    (Q * E a b * Q.transpose) k l = Q k a * Q l b := by
  simp [mul_apply, single_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm]

theorem H_apply (i j k l : Fin n) : H i j k l = (if k = l then 1 else 0) - 2 / 5 * (v i j k * v i j l) := by
  simp [H, one_apply, vecMulVec_apply]

theorem H_S {i j : Fin n} (hij : i ≠ j) :
    H i j * (E i j + E j i) * (H i j).transpose = (7 / 25 : ℝ) • (E i j + E j i) + (24 / 25 : ℝ) • (E i i - E j j) := by
  ext k l
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, conj_single, conj_single]
  simp only [H_apply, v, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
  have hji : j ≠ i := Ne.symm hij
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
    simp_all [eq_comm (b := k), eq_comm (b := l)] <;> norm_num

theorem H_D {i j : Fin n} (hij : i ≠ j) :
    H i j * (E i i - E j j) * (H i j).transpose = (-7 / 25 : ℝ) • (E i i - E j j) + (24 / 25 : ℝ) • (E i j + E j i) := by
  ext k l
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, conj_single, conj_single]
  simp only [H_apply, v, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
  have hji : j ≠ i := Ne.symm hij
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
    simp_all [eq_comm (b := k), eq_comm (b := l)] <;> norm_num

theorem sym_all (U : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (hU : OInvariant U) {i j : Fin n} (hij : i ≠ j)
    (h : E i j + E j i ∈ U) : ∀ a b : Fin n, (a ≠ b → E a b + E b a ∈ U) ∧ E a a - E b b ∈ U := by
  have hS : ∀ a b : Fin n, a ≠ b → E a b + E b a ∈ U := by
    intro a b hab
    obtain ⟨σ, h1, h2⟩ := perm_exists hij hab
    have := hU _ (P_orth σ) _ h
    rwa [Matrix.mul_add, Matrix.add_mul, P_single, P_single, h1, h2] at this
  intro a b
  refine ⟨hS a b, ?_⟩
  by_cases hab : a = b
  · subst hab; simp
  have h1 := hU _ (H_orth hab) _ (hS a b hab)
  rw [H_S hab] at h1
  have h2 := U.sub_mem h1 (U.smul_mem (7 / 25 : ℝ) (hS a b hab))
  rw [add_sub_cancel_left] at h2
  have := U.smul_mem (25 / 24 : ℝ) h2
  rwa [smul_smul, show (25 / 24 : ℝ) * (24 / 25) = 1 by norm_num, one_smul] at this

theorem inv_ts : OInvariant (tracelessSym n) := by
  intro Q hQ A hA
  refine ⟨?_, ?_⟩
  · have := hA.1
    change (Q * A * Q.transpose).transpose = _
    rw [transpose_mul, transpose_mul, transpose_transpose, this, Matrix.mul_assoc]
  · change (Q * A * Q.transpose).trace = 0
    have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hQ', Matrix.mul_one]
    exact hA.2

theorem inv_sk : OInvariant (skewMat n) := by
  intro Q hQ A hA
  have : A.transpose = -A := hA
  change (Q * A * Q.transpose).transpose = -(Q * A * Q.transpose)
  rw [transpose_mul, transpose_mul, transpose_transpose, this, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem irr_ts (hn : 2 ≤ n) (U : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (hle : U ≤ tracelessSym n) (hne : U ≠ ⊥)
    (hU : OInvariant U) : U = tracelessSym n := by
  classical
  refine le_antisymm hle ?_
  obtain ⟨A, hA, hA0⟩ := U.ne_bot_iff.1 hne
  have hAs : A.transpose = A := (hle hA).1
  have hAt : A.trace = 0 := (hle hA).2
  have hsym : ∀ k l, A l k = A k l := fun k l => by
    have := congrFun (congrFun hAs k) l; simpa using this
  obtain ⟨i, j, hij, hU1⟩ : ∃ i j : Fin n, i ≠ j ∧ E i j + E j i ∈ U := by
    by_cases hoff : ∃ i j, i ≠ j ∧ A i j ≠ 0
    · obtain ⟨i, j, hij, hAij⟩ := hoff
      refine ⟨i, j, hij, ?_⟩
      have h := dtrick U hU hA hij
      rw [hsym i j, ← smul_add, smul_smul] at h
      have := U.smul_mem (4 * A i j)⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
    · push Not at hoff
      have hdiag : ∃ i j, A i i ≠ A j j := by
        by_contra hc
        push Not at hc
        apply hA0
        have h0 : ∀ k, A k k = A ⟨0, by omega⟩ ⟨0, by omega⟩ := fun k => hc k _
        have htr : A.trace = n * A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          simp [trace, diag, h0]
        rw [hAt] at htr
        have hz : A ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
          have : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                   linarith
          rcases mul_eq_zero.1 htr.symm with h | h
          · exact absurd h this
          · exact h
        ext k l
        by_cases hkl : k = l
        · subst hkl; rw [h0, hz]; rfl
        · exact hoff k l hkl
      obtain ⟨i, j, hd⟩ := hdiag
      have hij : i ≠ j := by rintro rfl; exact hd rfl
      refine ⟨i, j, hij, ?_⟩
      have h1 := U.sub_mem hA (hU _ (P_orth (Equiv.swap i j)) A hA)
      have h2 : A - P (Equiv.swap i j) * A * (P (Equiv.swap i j)).transpose = (A i i - A j j) • (E i i - E j j) := by
        ext k l
        rw [Matrix.sub_apply, P_apply]
        simp only [Equiv.symm_swap, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
        by_cases hkl : k = l
        · subst hkl
          by_cases hki : k = i
          · subst hki; simp [hij, hij.symm] <;> ring
          · by_cases hkj : k = j
            · subst hkj; simp [hij, hij.symm] <;> ring
            · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj, Ne.symm hki, Ne.symm hkj]
        · have : Equiv.swap i j k ≠ Equiv.swap i j l := fun h => hkl ((Equiv.swap i j).injective h)
          rw [hoff k l hkl, hoff _ _ this, if_neg (fun h => hkl (h.1.symm.trans h.2)),
            if_neg (fun h => hkl (h.1.symm.trans h.2))]
          simp
      rw [h2] at h1
      have h3 := U.smul_mem (A i i - A j j)⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hd), one_smul] at h3
      have h4 := hU _ (H_orth hij) _ h3
      rw [H_D hij] at h4
      have h5 := U.add_mem h4 (U.smul_mem (7 / 25 : ℝ) h3)
      rw [neg_div, neg_smul, neg_add_cancel_comm] at h5
      have := U.smul_mem (25 / 24 : ℝ) h5
      rwa [smul_smul, show (25 / 24 : ℝ) * (24 / 25) = 1 by norm_num, one_smul] at this
  have hall := sym_all U hU hij hU1
  intro B hB
  have hBs : ∀ k l, B l k = B k l := fun k l => by
    have := congrFun (congrFun hB.1 k) l; simpa using this
  have hBt : ∑ k, B k k = 0 := hB.2
  let o : Fin n := ⟨0, by omega⟩
  have hdec : B = ∑ k, ∑ l, (if k = l then 0 else (1 / 2 : ℝ) * B k l) • (E k l + E l k) +
      ∑ k, B k k • (E k k - E o o) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hab : a = b
    · subst hab
      by_cases hao : a = o
      · subst hao; simp [hBt]
      · simp [hao, hBt]
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba, hBs a b]
      split_ifs <;> simp_all <;> ring
  rw [hdec]
  refine U.add_mem (U.sum_mem fun k _ => U.sum_mem fun l _ => ?_) (U.sum_mem fun k _ => U.smul_mem _ (hall k o).2)
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, if_false]; exact U.smul_mem _ ((hall k l).1 hkl)

theorem irr_sk (U : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (hle : U ≤ skewMat n) (hne : U ≠ ⊥)
    (hU : OInvariant U) : U = skewMat n := by
  classical
  refine le_antisymm hle ?_
  obtain ⟨A, hA, hA0⟩ := U.ne_bot_iff.1 hne
  have hAs : A.transpose = -A := hle hA
  have hsk : ∀ k l, A l k = -A k l := fun k l => by
    have := congrFun (congrFun hAs k) l; simpa using this
  obtain ⟨i, j, hAij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h; push Not at h; exact hA0 (Matrix.ext h)
  have hij : i ≠ j := by
    rintro rfl; have := hsk i i; apply hAij; linarith
  have hK : ∀ a b : Fin n, a ≠ b → E a b - E b a ∈ U := by
    have h := dtrick U hU hA hij
    rw [hsk i j, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul] at h
    have h1 := U.smul_mem (4 * A i j)⁻¹ h
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h1
    intro a b hab
    obtain ⟨σ, h2, h3⟩ := perm_exists hij hab
    have := hU _ (P_orth σ) _ h1
    rwa [Matrix.mul_sub, Matrix.sub_mul, P_single, P_single, h2, h3] at this
  intro B hB
  have hBs : ∀ k l, B l k = -B k l := fun k l => by
    have := congrFun (congrFun (show B.transpose = -B from hB) k) l; simpa using this
  have hdec : B = ∑ k, ∑ l, (if k = l then 0 else (1 / 2 : ℝ) * B k l) • (E k l - E l k) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hab : a = b
    · subst hab; have := hBs a a; simp; linarith
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba, hBs a b]; ring
  rw [hdec]
  refine U.sum_mem fun k _ => U.sum_mem fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, if_false]; exact U.smul_mem _ (hK k l hkl)

end P4O

theorem OMA.solution : type_of% @OMA.S_mo_339154_c2.main :=
  fun _ hn => ⟨P4O.inv_ts, P4O.inv_sk, P4O.irr_ts hn, fun U => P4O.irr_sk U⟩
