import OMAStatements.S_arxiv_2108_13566_c2
import Mathlib

namespace GridDet

open OMA.S_arxiv_2108_13566_c2

variable {R : Type} [CommRing R] (t : Rˣ) {n : ℕ}

def M (G : Grid n) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ((t ^ wind G i j : Rˣ) : R)

lemma M_apply (G : Grid n) (i j : Fin n) : M t G i j = ((t ^ wind G i j : Rˣ) : R) := rfl

lemma chi_det (G : Grid n) : χ t G = (M t G).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- contribution of a column -/
def h (G : Grid n) (k j : Fin n) : ℤ := (if G.X k < j then 1 else 0) - (if G.O k < j then 1 else 0)

lemma wind_eq (G : Grid n) (i j : Fin n) : wind G i j = ∑ k, if k < i then h G k j else 0 := rfl

lemma h_sum (G : Grid n) (j : Fin n) : ∑ k, h G k j = 0 := by
  unfold h
  rw [Finset.sum_sub_distrib, Equiv.sum_comp G.X (fun r => if r < j then (1:ℤ) else 0),
    Equiv.sum_comp G.O (fun r => if r < j then (1:ℤ) else 0), sub_self]

lemma wind_zero (G : Grid (n + 1)) (j : Fin (n + 1)) : wind G 0 j = 0 := by simp [wind_eq]

/-- one step to the right, cyclically -/
lemma wind_rot (G : Grid (n + 1)) (i j : Fin (n + 1)) : wind G (finRotate (n + 1) i) j = wind G i j + h G i j := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · have e : finRotate (n + 1) i.castSucc = i.succ := by simp
    rw [e, wind_eq, wind_eq]
    have : ∀ k, (if k < i.succ then h G k j else 0) = (if k < i.castSucc then h G k j else 0)
        + (if k = i.castSucc then h G k j else 0) := by
      intro k
      by_cases h1 : k < i.castSucc
      · have h2 : k < i.succ := h1.trans (Fin.castSucc_lt_succ)
        rw [if_pos h1, if_pos h2, if_neg h1.ne, add_zero]
      · by_cases h3 : k = i.castSucc
        · subst h3; rw [if_neg h1, if_pos rfl, if_pos (Fin.castSucc_lt_succ), zero_add]
        · have h2 : ¬ k < i.succ := by
            simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h3 ⊢; omega
          rw [if_neg h1, if_neg h2, if_neg h3, add_zero]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [finRotate_last, wind_zero, ← h_sum G j, wind_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last]

lemma h_columns (π : Equiv.Perm (Fin n)) (G : Grid n) (k j : Fin n) : h (columns π G) k j = h G (π k) j := rfl

lemma wind_translate (G : Grid (n + 1)) (j : Fin (n + 1)) : ∀ i : Fin (n + 1),
    wind (columns (finRotate (n + 1)) G) i j = wind G (finRotate (n + 1) i) j - h G 0 j := by
  intro i
  induction i using Fin.induction with
  | zero =>
    have := wind_rot G 0 j
    rw [wind_zero] at this ⊢; rw [this]; ring
  | succ i ih =>
    have e : finRotate (n + 1) i.castSucc = i.succ := by simp
    have h1 := wind_rot (columns (finRotate (n + 1)) G) i.castSucc j
    have h2 := wind_rot G i.succ j
    rw [h_columns, e] at h1
    rw [e] at ih
    rw [h1, h2, ih]; ring

lemma sign_cases (σ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign σ : ℤ) : R) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : R) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma prod_zpow (f : Fin n → ℤ) : ∏ i, ((t ^ f i : Rˣ) : R) = ((t ^ (∑ i, f i) : Rˣ) : R) := by
  rw [← Units.coe_prod]; congr 1
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

theorem translate (G : Grid (n + 1)) : UpToUnit t (χ t (columns (finRotate (n + 1)) G)) (χ t G) := by
  have e : M t (columns (finRotate (n + 1)) G) =
      ((M t G).submatrix (finRotate (n + 1)) id) * Matrix.diagonal (fun j => ((t ^ (-h G 0 j) : Rˣ) : R)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, M_apply, M_apply, wind_translate, sub_eq_add_neg, zpow_add]
    simp
  refine ⟨∑ j, -h G 0 j, ?_⟩
  rw [chi_det, chi_det, e, Matrix.det_mul, Matrix.det_permute, Matrix.det_diagonal, prod_zpow]
  rcases sign_cases (R := R) (finRotate (n + 1)) with s | s
  · left; rw [s]; ring
  · right; rw [s]; ring

theorem flip_inv (G : Grid n) : χ t (flip G) = χ t G := by
  rw [chi_det, chi_det, ← Matrix.det_transpose (M t G)]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, M_apply, M_apply]
  congr 2
  have k : ∀ π : Equiv.Perm (Fin n), ∑ k, (if k < i then (if π.symm k < j then (1:ℤ) else 0) else 0) =
      ∑ k, (if k < j then (if π k < i then (1:ℤ) else 0) else 0) := by
    intro π
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Equiv.symm_apply_apply]
    by_cases h1 : π k < i <;> by_cases h2 : k < j <;> simp [h1, h2]
  have s : ∀ (G : Grid n) (i j : Fin n), wind G i j = ∑ k, (if k < i then (if G.X k < j then (1:ℤ) else 0) else 0)
      - ∑ k, (if k < i then (if G.O k < j then (1:ℤ) else 0) else 0) := by
    intro G i j
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [s, s]
  exact congrArg₂ _ (k G.X) (k G.O)

/-- orientation of a column -/
def sg (G : Grid n) (k : Fin n) : ℤ := if G.X k < G.O k then 1 else -1

lemma h_val (G : Grid n) (k j : Fin n) : h G k j = if j ∈ colSeg G k then sg G k else 0 := by
  have hne : (G.X k).val ≠ (G.O k).val := fun e => G.ne k (Fin.ext e)
  unfold h colSeg sg
  simp only [Finset.mem_Ioc, min_lt_iff, le_max_iff, Fin.lt_def, Fin.le_def]
  split_ifs <;> omega

/-- the linear relation between the rows -/
lemma relation (G : Grid n) (k l : Fin n) (hU : Unlinked G k l) : ∃ (m : ℤ) (α β : R), ∀ j,
    ((t ^ h G k j : Rˣ) : R) + ((t ^ m : Rˣ) : R) * ((t ^ h G l j : Rˣ) : R) =
      α + β * ((t ^ (h G k j + h G l j) : Rˣ) : R) := by
  rcases hU with hU | hU | hU
  · refine ⟨0, 1, 1, fun j => ?_⟩
    rw [h_val, h_val]
    by_cases a : j ∈ colSeg G k
    · rw [if_neg (Finset.disjoint_left.1 hU a)]; simp [add_comm]
    · rw [if_neg a]; simp
  · refine ⟨-sg G l, 1, ((t ^ (-sg G l) : Rˣ) : R), fun j => ?_⟩
    rw [h_val, h_val]
    by_cases a : j ∈ colSeg G k
    · rw [if_pos (hU a), if_pos a, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      rw [show -sg G l + sg G l = 0 by ring, show -sg G l + (sg G k + sg G l) = sg G k by ring]; simp [add_comm]
    · rw [if_neg a]; simp
  · refine ⟨sg G k, ((t ^ (sg G k) : Rˣ) : R), 1, fun j => ?_⟩
    rw [h_val, h_val]
    by_cases a : j ∈ colSeg G l
    · rw [if_pos (hU a), if_pos a, zpow_add]; simp
    · rw [if_neg a]; simp [add_comm]

theorem commute (G : Grid (n + 1)) (i : Fin n) (hU : Unlinked G i.castSucc i.succ) :
    UpToUnit t (χ t (columns (Equiv.swap i.castSucc i.succ) G)) (χ t G) := by
  have e : finRotate (n + 1) i.castSucc = i.succ := by simp
  have hk : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  set G' := columns (Equiv.swap i.castSucc i.succ) G with hG'
  have w0 : ∀ a j, a ≠ i.succ → wind G' a j = wind G a j := by
    intro a j ha
    rw [wind_eq, wind_eq, ← Equiv.sum_comp (Equiv.swap i.castSucc i.succ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : h G' (Equiv.swap i.castSucc i.succ k) j = h G k j := by rw [hG', h_columns, Equiv.swap_apply_self]
    rw [h1]
    have h2 : (Equiv.swap i.castSucc i.succ k < a) ↔ k < a := by
      have ha' : a.val ≠ i.val + 1 := fun h => ha (Fin.ext (by simpa using h))
      rcases eq_or_ne k i.castSucc with rfl | k1
      · rw [Equiv.swap_apply_left]; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      rcases eq_or_ne k i.succ with rfl | k2
      · rw [Equiv.swap_apply_right]; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [Equiv.swap_apply_of_ne_of_ne k1 k2]
    simp only [h2]
  have w1 : ∀ j, wind G i.succ j = wind G i.castSucc j + h G i.castSucc j := fun j => by rw [← e, wind_rot]
  have w1' : ∀ j, wind G' i.succ j = wind G i.castSucc j + h G i.succ j := fun j => by
    rw [← e, wind_rot, w0 _ _ hk, hG', h_columns, e, Equiv.swap_apply_left]
  set a2 := finRotate (n + 1) i.succ with ha2
  have w2 : ∀ j, wind G a2 j = wind G i.castSucc j + (h G i.castSucc j + h G i.succ j) := fun j => by
    rw [ha2, wind_rot, w1]; ring
  have hk2 : a2 ≠ i.succ := by
    rw [ha2, ← e]
    intro h3
    exact hk (((finRotate (n + 1)).injective h3).symm.trans e)
  obtain ⟨m, α, β, hrel⟩ := relation (R := R) t G i.castSucc i.succ hU
  have hM' : M t G' = (M t G).updateRow i.succ (M t G' i.succ) := by
    ext a j
    by_cases ha : a = i.succ
    · subst ha; rw [Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne ha, M_apply, M_apply, w0 _ _ ha]
  have hM : M t G = (M t G).updateRow i.succ (M t G i.succ) := (Matrix.updateRow_eq_self _ _).symm
  have hrow : M t G i.succ + ((t ^ m : Rˣ) : R) • M t G' i.succ = α • M t G i.castSucc + β • M t G a2 := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M_apply, w1, w1', w2, zpow_add, Units.val_mul]
    have := hrel j
    rw [zpow_add, Units.val_mul] at this
    linear_combination ((t ^ wind G i.castSucc j : Rˣ) : R) * this
  have hdet : (M t G).det + ((t ^ m : Rˣ) : R) * (M t G').det = 0 := by
    rw [hM']
    nth_rewrite 1 [hM]
    rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add, hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero hk, Matrix.det_updateRow_eq_zero hk2]
    simp
  refine ⟨-m, Or.inr ?_⟩
  rw [chi_det, chi_det]
  have hinv : ((t ^ (-m) : Rˣ) : R) * ((t ^ m : Rˣ) : R) = 1 := by rw [← Units.val_mul, ← zpow_add]; simp
  linear_combination ((t ^ (-m) : Rˣ) : R) * hdet - (M t G').det * hinv

theorem stab (G : Grid (n + 1)) (G' : Grid (n + 2)) (hS : IsStabilization G G') :
    χ t G' = (((t⁻¹ : Rˣ) : R) - 1) * χ t G := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hS
  rw [chi_det, chi_det]
  have r0 : ∀ j, M t G' 0 j = 1 := fun j => by rw [M_apply, wind_zero]; simp
  have r1 : ∀ j, M t G' 1 j = if j = 1 then ((t⁻¹ : Rˣ) : R) else 1 := by
    intro j
    have e : (1 : Fin (n + 2)) = finRotate (n + 2) 0 := by simp
    rw [M_apply]
    nth_rewrite 1 [e]
    rw [wind_rot, wind_zero, zero_add]
    unfold h
    rw [g2, g4]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp
    · have h1 : (1 : Fin (n + 2)) < j.succ.succ := by simp [Fin.lt_def]
      have h2 : j.succ.succ ≠ 1 := h1.ne'
      rw [if_pos h1, if_neg h2]; simp
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have step : (M t G').det = ((M t G').updateRow 1 (M t G' 1 + (-1 : R) • M t G' 0)).det :=
    (Matrix.det_updateRow_add_smul_self _ h10 _).symm
  have sub : ((M t G').updateRow 1 (M t G' 1 + (-1 : R) • M t G' 0)).submatrix (Fin.succAbove 1) (Fin.succAbove 1) = M t G := by
    rw [Matrix.submatrix_updateRow_succAbove]
    ext i j
    rw [Matrix.submatrix_apply, M_apply, M_apply]
    congr 2
    have sa : ∀ i : Fin (n + 1), ((Fin.succAbove 1 i : Fin (n + 2)) : ℕ) = if (i : ℕ) = 0 then 0 else (i : ℕ) + 1 := by
      intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp
      · have : (Fin.succAbove 1 i.succ : Fin (n + 2)) = i.succ.succ := by
          rw [Fin.succAbove_of_le_castSucc]; simp [Fin.le_def]
        rw [this]; simp
    have lt1 : ∀ k i : Fin (n + 1), k.succ < Fin.succAbove 1 i ↔ k < i := by
      intro k i
      rw [Fin.lt_def, Fin.lt_def, sa, Fin.val_succ]; split_ifs <;> omega
    rw [wind_eq, wind_eq, Fin.sum_univ_succ]
    have z : (if (0 : Fin (n + 2)) < Fin.succAbove 1 i then h G' 0 (Fin.succAbove 1 j) else 0) = 0 := by
      have : h G' 0 (Fin.succAbove 1 j) = 0 := by
        unfold h
        rw [g2, g4]
        have : ((1 : Fin (n + 2)) < Fin.succAbove 1 j) ↔ (0 : Fin (n + 2)) < Fin.succAbove 1 j := by
          rw [Fin.lt_def, Fin.lt_def, sa]; simp only [Fin.val_one, Fin.val_zero]; split_ifs <;> omega
        simp only [this]; simp
      rw [this]; simp
    rw [z, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [lt1]
    have : h G' k.succ (Fin.succAbove 1 j) = h G k j := by
      unfold h
      rw [g6]
      simp only [lt1]
      congr 1
      by_cases hk : k = 0
      · subst hk
        have e : (Fin.succ 0 : Fin (n + 2)) = 1 := rfl
        rw [e, g3, g1]
        have : ((0 : Fin (n + 2)) < Fin.succAbove 1 j) ↔ (0 : Fin (n + 1)) < j := by
          rw [Fin.lt_def, Fin.lt_def, sa]; simp only [Fin.val_zero]; split_ifs <;> omega
        simp only [this]
      · rw [g5 k hk]; simp only [lt1]
    rw [this]
  rw [step, Matrix.det_succ_row _ 1, Finset.sum_eq_single 1]
  · rw [sub, Matrix.updateRow_self]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r0, r1, if_true]
    have : ((-1 : R) ^ (((1 : Fin (n + 2)) : ℕ) + ((1 : Fin (n + 2)) : ℕ))) = 1 := by simp
    rw [this]; ring
  · intro j _ hj
    rw [Matrix.updateRow_self]
    simp [r0, r1, hj]
  · simp

end GridDet

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13566_c2.main := by
  intro R _ t n
  exact ⟨GridDet.translate t, GridDet.flip_inv t, GridDet.commute t, GridDet.stab t⟩
