import OMAStatements.S_mo_278622
import Mathlib

namespace OMA.S_mo_278622.Pf
open Polynomial OMA.S_mo_278622

theorem success_pos (b₀ b₁ : ℝ) (u : ℕ) : 0 < success b₀ b₁ u := by
  unfold success; positivity

theorem success_lt (b₀ b₁ : ℝ) (u : ℕ) : success b₀ b₁ u < 1 := by
  unfold success
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(b₀+b₁*u))]

theorem tr_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  have h1 := success_pos b₀ b₁ u
  have h2 := success_lt b₀ b₁ u
  split_ifs
  · have : 0 ≤ 1 - success b₀ b₁ u := by linarith
    positivity
  · exact le_refl _

theorem tr_zero (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) (h : v < u) : transition M b₀ b₁ u v = 0 := by
  unfold transition
  rw [if_neg (by omega)]

theorem mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) : ∀ t v, 0 ≤ mass M b₀ b₁ t v
  | 0, v => by simp only [mass]; split_ifs <;> norm_num
  | t+1, v => by
    simp only [mass]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (mass_nonneg M b₀ b₁ t u) (tr_nonneg _ _ _ _ _)

theorem mass_succ_ext (M : ℕ) (b₀ b₁ : ℝ) (t v N : ℕ) (hv : v < N) :
    mass M b₀ b₁ (t+1) v = ∑ u ∈ Finset.range N, mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
  simp only [mass]
  apply Finset.sum_subset
  · intro x hx; simp only [Finset.mem_range] at *; omega
  · intro x hx hx'
    simp only [Finset.mem_range] at *
    rw [tr_zero _ _ _ _ _ (by omega), mul_zero]

theorem rowsum (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M+1), transition M b₀ b₁ u v = 1 := by
  have h1 : ∑ v ∈ Finset.range (M+1), transition M b₀ b₁ u v
      = ∑ v ∈ Finset.Ico u (M+1), transition M b₀ b₁ u v := by
    symm
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_range, Finset.mem_Ico] at *; omega
    · intro x hx hx'
      simp only [Finset.mem_range, Finset.mem_Ico] at *
      exact tr_zero _ _ _ _ _ (by omega)
  rw [h1, Finset.sum_Ico_eq_sum_range]
  have h2 : (success b₀ b₁ u + (1 - success b₀ b₁ u)) ^ (M - u) = 1 := by simp
  rw [← h2, add_pow]
  have h3 : M + 1 - u = M - u + 1 := by omega
  rw [h3]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  unfold transition
  rw [if_pos (by omega)]
  have e1 : u + k - u = k := by omega
  have e2 : M - (u + k) = M - u - k := by omega
  rw [e1, e2]; ring

theorem mass_sum (M : ℕ) (b₀ b₁ : ℝ) : ∀ t,
    ∑ v ∈ Finset.range (M+1), mass M b₀ b₁ t v = 1
  | 0 => by
    simp only [mass]
    rw [Finset.sum_ite_eq' (Finset.range (M+1)) 0 (fun _ => (1:ℝ))]
    simp
  | t+1 => by
    rw [Finset.sum_congr rfl (fun v hv => mass_succ_ext M b₀ b₁ t v (M+1) (Finset.mem_range.mp hv))]
    rw [Finset.sum_comm]
    rw [← mass_sum M b₀ b₁ t]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← Finset.mul_sum, rowsum M b₀ b₁ u (by simp at hu; omega), mul_one]

noncomputable def A (M m : ℕ) (b₀ b₁ : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun u v => transition M b₀ b₁ u v

theorem mass_eq_pow (M m : ℕ) (b₀ b₁ : ℝ) : ∀ t (v : Fin (m+1)),
    mass M b₀ b₁ t v = ((A M m b₀ b₁)^t) 0 v
  | 0, v => by
    simp only [mass, pow_zero, Matrix.one_apply]
    by_cases h : v = 0
    · subst h; simp
    · have h1 : (v:ℕ) ≠ 0 := by intro h'; apply h; ext; simp [h']
      rw [if_neg h1, if_neg (fun h' => h h'.symm)]
  | t+1, v => by
    rw [mass_succ_ext M b₀ b₁ t v (m+1) v.isLt, pow_succ, Matrix.mul_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun u => mass M b₀ b₁ t u * transition M b₀ b₁ u v)]
    apply Finset.sum_congr rfl
    intro u _
    rw [mass_eq_pow M m b₀ b₁ t u]
    rfl

theorem A_upper (M m : ℕ) (b₀ b₁ : ℝ) : (A M m b₀ b₁).IsUpperTriangular := by
  intro i j h
  exact tr_zero _ _ _ _ _ h

theorem charpoly_eq (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) :
    (A M m b₀ b₁).charpoly = characteristic M m b₀ b₁ := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (A_upper M m b₀ b₁)]
  unfold characteristic
  apply Finset.prod_congr rfl
  intro u _
  congr 2
  show transition M b₀ b₁ u u = _
  unfold transition
  rw [if_pos (by have := u.isLt; omega)]
  simp

theorem run_aeval (M m : ℕ) (hm : m ≤ M) (b₀ b₁ : ℝ) : ∀ t,
    aeval (A M m b₀ b₁) (binaryRun (characteristic M m b₀ b₁) t).1 = (A M m b₀ b₁)^t ∧
    (binaryRun (characteristic M m b₀ b₁) t).1.natDegree ≤ m
  | 0 => by simp [binaryRun]
  | t+1 => by
    have ih := (run_aeval M m hm b₀ b₁ ((t+1)/2))
    have hmon : (characteristic M m b₀ b₁).Monic := by
      rw [← charpoly_eq M m hm]; exact Matrix.charpoly_monic _
    have hdeg : (characteristic M m b₀ b₁).natDegree = m + 1 := by
      rw [← charpoly_eq M m hm, Matrix.charpoly_natDegree_eq_dim]; simp
    have h0 : aeval (A M m b₀ b₁) (characteristic M m b₀ b₁) = 0 := by
      rw [← charpoly_eq M m hm]; exact Matrix.aeval_self_charpoly _
    rw [binaryRun]
    refine ⟨?_, ?_⟩
    · set P := characteristic M m b₀ b₁
      set q := (binaryRun P ((t + 1) / 2)).1 ^ 2 * X ^ ((t + 1) % 2)
      have hq := modByMonic_add_div q P
      have : aeval (A M m b₀ b₁) (q %ₘ P) = aeval (A M m b₀ b₁) q := by
        conv_rhs => rw [← hq]
        rw [map_add, map_mul, h0, zero_mul, add_zero]
      show aeval (A M m b₀ b₁) (q %ₘ P) = _
      rw [this]
      simp only [q, map_mul, map_pow, ih.1, aeval_X, ← pow_mul, ← pow_add]
      congr 1; omega
    · have hne : characteristic M m b₀ b₁ ≠ 1 := by
        intro h; rw [h] at hdeg; simp at hdeg
      show (((binaryRun (characteristic M m b₀ b₁) ((t + 1) / 2)).1 ^ 2 * X ^ ((t + 1) % 2)) %ₘ characteristic M m b₀ b₁).natDegree ≤ m
      have := natDegree_modByMonic_lt ((binaryRun (characteristic M m b₀ b₁) ((t + 1) / 2)).1 ^ 2 * X ^ ((t + 1) % 2)) hmon hne
      omega

theorem run_count (P : Polynomial ℝ) : ∀ t,
    (binaryRun P t).2 = (if t=0 then 0 else t.log2+1)
  | 0 => by simp [binaryRun]
  | t+1 => by
    rw [binaryRun]
    show (binaryRun P ((t + 1) / 2)).2 + 1 = _
    rw [run_count P ((t+1)/2), Nat.log2_def (t+1)]
    simp only [Nat.add_one_ne_zero, if_false]
    split_ifs with h1 h2 <;> first | rfl | omega

end OMA.S_mo_278622.Pf

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  refine ⟨OMA.S_mo_278622.Pf.mass_nonneg M b₀ b₁ t, OMA.S_mo_278622.Pf.mass_sum M b₀ b₁ t, ?_⟩
  intro P R
  have h := OMA.S_mo_278622.Pf.run_aeval M m hm b₀ b₁ t
  refine ⟨h.2, ?_, OMA.S_mo_278622.Pf.run_count P t⟩
  have e1 := OMA.S_mo_278622.Pf.mass_eq_pow M m b₀ b₁ t (Fin.last m)
  simp only [Fin.val_last] at e1
  rw [e1, ← h.1, aeval_eq_sum_range' (n := m+1) (by have := h.2; omega)]
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have e2 := OMA.S_mo_278622.Pf.mass_eq_pow M m b₀ b₁ j (Fin.last m)
  simp only [Fin.val_last] at e2
  rw [e2, Matrix.smul_apply, smul_eq_mul]
  rfl
