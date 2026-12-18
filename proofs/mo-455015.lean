import OMAStatements.S_mo_455015
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MO455015Proof

open OMA.S_mo_455015
open scoped BigOperators

-- Part 1: Falling factorials, Vandermonde positivity, vanishing, and diagonal positivity.

private lemma fall_nat_eq_zero_of_lt : ∀ (k m : ℕ), m < k → fall (m : ℚ) k = 0
  | 0, _, h => by omega
  | k + 1, m, h => by
    unfold fall
    by_cases hlt : m < k
    · rw [fall_nat_eq_zero_of_lt k m hlt, zero_mul]
    · have heq : m = k := by omega
      subst heq
      simp

private lemma fall_nat_pos_of_le : ∀ (k m : ℕ), k ≤ m → 0 < fall (m : ℚ) k
  | 0, _, _ => by unfold fall; norm_num
  | k + 1, m, h => by
    unfold fall
    have h1 : 0 < fall (m : ℚ) k := fall_nat_pos_of_le k m (by omega)
    have h2 : (0 : ℚ) < (m : ℚ) - (k : ℚ) := by
      have : (k : ℚ) < (m : ℚ) := by exact_mod_cast (show k < m by omega)
      linarith
    exact mul_pos h1 h2

private lemma shifted_coord_strict_anti {n : ℕ} {μ : Fin n → ℕ} (hμ : IsPartition n μ)
    {i j : Fin n} (hij : i < j) :
    μ j + (n - 1 - j.1) < μ i + (n - 1 - i.1) := by
  have hle : μ j ≤ μ i := hμ i j (le_of_lt hij)
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  have hij' : i.1 < j.1 := hij
  omega

private lemma vandProd_partEval_pos {n : ℕ} {lam : Fin n → ℕ} (hlam : IsPartition n lam) :
    0 < vandProd n (partEval lam) := by
  unfold vandProd partEval
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split_ifs with hij
  · have hlt := shifted_coord_strict_anti hlam hij
    have hltQ : ((lam j + (n - 1 - j.1) : ℕ) : ℚ) < ((lam i + (n - 1 - i.1) : ℕ) : ℚ) := by
      exact_mod_cast hlt
    push_cast at hltQ
    linarith
  · norm_num

private lemma altMat_diag_det_pos {n : ℕ} {μ : Fin n → ℕ} (hμ : IsPartition n μ) :
    0 < (altMat n μ (partEval μ)).det := by
  rw [Matrix.det_apply]
  have hsingle : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, altMat n μ (partEval μ) (σ i) i = 0 := by
    intro σ hσ
    -- Every non-identity permutation on Fin n has some j with σ j > j.
    have hex : ∃ j : Fin n, j < σ j := by
      by_contra hall
      push Not at hall
      -- If σ j ≤ j for all j, then σ = 1 (by strong induction on j.1, or sum of values).
      have heq : ∀ j : Fin n, σ j = j := by
        intro j
        have hsum : ∑ i : Fin n, (σ i).1 = ∑ i : Fin n, i.1 :=
          Equiv.sum_comp σ (fun i : Fin n => i.1)
        by_contra hne
        have hlt : (σ j).1 < j.1 := lt_of_le_of_ne (hall j) (fun h => hne (Fin.ext h))
        have hstrict : ∑ i : Fin n, (σ i).1 < ∑ i : Fin n, i.1 :=
          Finset.sum_lt_sum (fun i _ => hall i) ⟨j, Finset.mem_univ j, hlt⟩
        omega
      exact hσ (Equiv.ext heq)
    rcases hex with ⟨j, hj⟩
    have hzero : altMat n μ (partEval μ) (σ j) j = 0 := by
      unfold altMat partEval
      simp only [Matrix.of_apply]
      have hcast : (μ (σ j) : ℚ) + ((n - 1 - (σ j).1 : ℕ) : ℚ) =
          ((μ (σ j) + (n - 1 - (σ j).1) : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast]
      exact fall_nat_eq_zero_of_lt _ _ (shifted_coord_strict_anti hμ hj)
    have hprod : ∏ i : Fin n, altMat n μ (partEval μ) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod, smul_zero]
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_pos fun i _ => ?_
    unfold altMat partEval
    simp only [Matrix.of_apply]
    have hcast : (μ i : ℚ) + ((n - 1 - i.1 : ℕ) : ℚ) =
        ((μ i + (n - 1 - i.1) : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact fall_nat_pos_of_le _ _ (le_refl _)
  · intro σ _ hσ
    exact hsingle σ hσ
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma altMat_vanish_of_not_le {n : ℕ} {μ lam : Fin n → ℕ}
    (hμ : IsPartition n μ) (hlam : IsPartition n lam) (hnot : ¬ PartLe μ lam) :
    (altMat n μ (partEval lam)).det = 0 := by
  unfold PartLe at hnot
  push Not at hnot
  rcases hnot with ⟨r, hr⟩
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  -- By pigeonhole, there is j ≤ r with r ≤ σ j.
  have hex : ∃ j : Fin n, j ≤ r ∧ r ≤ σ j := by
    by_contra hall
    push Not at hall
    let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≤ r)
    let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i < r)
    have hsub : A.image σ ⊆ B := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hjA, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hjA
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall j hjA
    have hcard_le : (A.image σ).card ≤ B.card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective A σ.injective] at hcard_le
    have hA_card : A.card = r.1 + 1 := by
      have hbij : A.card = (Finset.range (r.1 + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]
          have : j.1 ≤ r.1 := hj
          omega
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_of_lt_succ hk
      rw [hbij, Finset.card_range]
    have hB_card : B.card = r.1 := by
      have hbij : B.card = (Finset.range r.1).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]
          exact hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk
      rw [hbij, Finset.card_range]
    omega
  rcases hex with ⟨j, hjr, hrσ⟩
  have hlt : lam (σ j) + (n - 1 - (σ j).1) < μ j + (n - 1 - j.1) := by
    have h1 : lam (σ j) ≤ lam r := hlam r (σ j) hrσ
    have h2 : μ r ≤ μ j := hμ j r hjr
    have h3 : (σ j).1 ≥ r.1 := hrσ
    have h4 : j.1 ≤ r.1 := hjr
    have h5 : (σ j).1 < n := (σ j).2
    have h6 : r.1 < n := r.2
    omega
  have hzero : altMat n μ (partEval lam) (σ j) j = 0 := by
    unfold altMat partEval
    simp only [Matrix.of_apply]
    have hcast : (lam (σ j) : ℚ) + ((n - 1 - (σ j).1 : ℕ) : ℚ) =
        ((lam (σ j) + (n - 1 - (σ j).1) : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact fall_nat_eq_zero_of_lt _ _ hlt
  have hprod : ∏ i : Fin n, altMat n μ (partEval lam) (σ i) i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  rw [hprod, smul_zero]

private theorem part1 (n : ℕ) (μ lam : Fin n → ℕ)
    (hμ : IsPartition n μ) (hlam : IsPartition n lam) :
    (¬ PartLe μ lam → shiftedSchur n μ (partEval lam) = 0) ∧
    0 < shiftedSchur n μ (partEval μ) := by
  constructor
  · intro hnot
    unfold shiftedSchur
    rw [altMat_vanish_of_not_le hμ hlam hnot, zero_div]
  · unfold shiftedSchur
    exact div_pos (altMat_diag_det_pos hμ) (vandProd_partEval_pos hμ)

-- Part 2: General n-variable shifted LR containment and uniqueness.

private lemma partSize_lt_of_partLe_ne {n : ℕ} {ρ' ρ : Fin n → ℕ}
    (hle : PartLe ρ' ρ) (hne : ρ' ≠ ρ) : partSize ρ' < partSize ρ := by
  have hex : ∃ i : Fin n, ρ' i < ρ i := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    exact le_antisymm (hle i) (hall i)
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

private lemma partSize_le_of_partLe {n : ℕ} {μ ρ : Fin n → ℕ} (hle : PartLe μ ρ) :
    partSize μ ≤ partSize ρ :=
  Finset.sum_le_sum fun i _ => hle i

private theorem part2 (n : ℕ) (μ ν : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℚ)
    (hμ : IsPartition n μ) (hν : IsPartition n ν)
    (hS : ∀ ρ ∈ S, IsPartition n ρ)
    (hexp : ∀ lam : Fin n → ℕ, IsPartition n lam →
      shiftedSchur n μ (partEval lam) * shiftedSchur n ν (partEval lam) =
        ∑ ρ ∈ S, c ρ * shiftedSchur n ρ (partEval lam)) :
    (∀ ρ ∈ S, c ρ ≠ 0 →
      PartLe μ ρ ∧ PartLe ν ρ ∧ max (partSize μ) (partSize ν) ≤ partSize ρ) ∧
    (∀ c' : (Fin n → ℕ) → ℚ,
      (∀ lam : Fin n → ℕ, IsPartition n lam →
        shiftedSchur n μ (partEval lam) * shiftedSchur n ν (partEval lam) =
          ∑ ρ ∈ S, c' ρ * shiftedSchur n ρ (partEval lam)) →
      ∀ ρ ∈ S, c' ρ = c ρ) := by
  constructor
  · -- Containment by strong induction on partSize ρ
    have hcont : ∀ k : ℕ, ∀ ρ ∈ S, partSize ρ = k → c ρ ≠ 0 → PartLe μ ρ ∧ PartLe ν ρ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro ρ hρS hρk hcρ
        by_contra hnot
        have hLHS : shiftedSchur n μ (partEval ρ) * shiftedSchur n ν (partEval ρ) = 0 := by
          by_cases h1 : PartLe μ ρ
          · have h2 : ¬ PartLe ν ρ := fun h2 => hnot ⟨h1, h2⟩
            rw [(part1 n ν ρ hν (hS ρ hρS)).1 h2, mul_zero]
          · rw [(part1 n μ ρ hμ (hS ρ hρS)).1 h1, zero_mul]
        have hEq := hexp ρ (hS ρ hρS)
        rw [hLHS] at hEq
        have hsum : ∑ ρ' ∈ S, c ρ' * shiftedSchur n ρ' (partEval ρ) =
            c ρ * shiftedSchur n ρ (partEval ρ) := by
          rw [Finset.sum_eq_single ρ]
          · intro ρ' hρ'S hne
            by_cases hle : PartLe ρ' ρ
            · by_cases hc' : c ρ' = 0
              · rw [hc', zero_mul]
              · have hlt : partSize ρ' < k := hρk ▸ partSize_lt_of_partLe_ne hle hne
                obtain ⟨hμρ', hνρ'⟩ := ih (partSize ρ') hlt ρ' hρ'S rfl hc'
                exact absurd ⟨fun i => le_trans (hμρ' i) (hle i),
                  fun i => le_trans (hνρ' i) (hle i)⟩ hnot
            · rw [(part1 n ρ' ρ (hS ρ' hρ'S) (hS ρ hρS)).1 hle, mul_zero]
          · intro h; exact absurd hρS h
        rw [hsum] at hEq
        have hpos : 0 < shiftedSchur n ρ (partEval ρ) := (part1 n ρ ρ (hS ρ hρS) (hS ρ hρS)).2
        have hzero : c ρ = 0 := (mul_eq_zero.mp hEq.symm).resolve_right hpos.ne'
        exact hcρ hzero
    intro ρ hρS hcρ
    obtain ⟨h1, h2⟩ := hcont (partSize ρ) ρ hρS rfl hcρ
    exact ⟨h1, h2, max_le (partSize_le_of_partLe h1) (partSize_le_of_partLe h2)⟩
  · -- Uniqueness by strong induction on partSize ρ
    intro c' hexp'
    have huniq : ∀ k : ℕ, ∀ ρ ∈ S, partSize ρ = k → c' ρ = c ρ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro ρ hρS hρk
        have h1 := hexp ρ (hS ρ hρS)
        have h2 := hexp' ρ (hS ρ hρS)
        have hdiff : ∑ ρ' ∈ S, (c' ρ' - c ρ') * shiftedSchur n ρ' (partEval ρ) = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          rw [← h2, ← h1, sub_self]
        have hsum : ∑ ρ' ∈ S, (c' ρ' - c ρ') * shiftedSchur n ρ' (partEval ρ) =
            (c' ρ - c ρ) * shiftedSchur n ρ (partEval ρ) := by
          rw [Finset.sum_eq_single ρ]
          · intro ρ' hρ'S hne
            by_cases hle : PartLe ρ' ρ
            · have hlt : partSize ρ' < k := hρk ▸ partSize_lt_of_partLe_ne hle hne
              rw [ih (partSize ρ') hlt ρ' hρ'S rfl, sub_self, zero_mul]
            · rw [(part1 n ρ' ρ (hS ρ' hρ'S) (hS ρ hρS)).1 hle, mul_zero]
          · intro h; exact absurd hρS h
        rw [hsum] at hdiff
        have hpos : 0 < shiftedSchur n ρ (partEval ρ) := (part1 n ρ ρ (hS ρ hρS) (hS ρ hρS)).2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
    intro ρ hρS
    exact huniq (partSize ρ) ρ hρS rfl

-- Part 3 & Part 4: n = 2 formulas.

private lemma shiftedSchur_two (a b : ℕ) (x : Fin 2 → ℚ) :
    shiftedSchur 2 (pairPart a b) x =
      (fall (x 0 + 1) (a + 1) * fall (x 1) b - fall (x 0 + 1) b * fall (x 1) (a + 1)) /
        (x 0 + 1 - x 1) := by
  unfold shiftedSchur altMat vandProd pairPart
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one]
  norm_num

private lemma shiftedSchur_10 (x : Fin 2 → ℚ) (hx : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 0) x = x 0 + x 1 := by
  rw [shiftedSchur_two]
  have hne : x 0 + 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx
  unfold fall fall fall
  field_simp [hne]
  ring

private lemma shiftedPieri_two (a b : ℕ) (hba : b ≤ a) (x : Fin 2 → ℚ) (hx : x 0 + 1 ≠ x 1) :
    shiftedSchur 2 (pairPart 1 0) x * shiftedSchur 2 (pairPart a b) x =
      ((a + b : ℕ) : ℚ) * shiftedSchur 2 (pairPart a b) x +
      shiftedSchur 2 (pairPart (a + 1) b) x +
      (if b < a then shiftedSchur 2 (pairPart a (b + 1)) x else 0) := by
  rw [shiftedSchur_10 x hx]
  have hne : x 0 + 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx
  have hfa : ∀ u : ℚ, fall u (a + 1 + 1) = fall u (a + 1) * (u - ((a + 1 : ℕ) : ℚ)) :=
    fun _ => rfl
  have hfb : ∀ u : ℚ, fall u (b + 1) = fall u b * (u - (b : ℚ)) :=
    fun _ => rfl
  by_cases hlt : b < a
  · simp only [hlt, ↓reduceIte, shiftedSchur_two, hfa, hfb]
    push_cast
    field_simp [hne]
    ring
  · have heq : b = a := by omega
    subst heq
    simp only [lt_irrefl, ↓reduceIte, add_zero, shiftedSchur_two, hfa, hfb]
    push_cast
    field_simp [hne]
    ring

theorem main_proof : type_of% @OMA.S_mo_455015.main := by
  refine ⟨part1, part2, ⟨shiftedSchur_10, ?_⟩, ?_⟩
  · intro a b hba
    refine ⟨shiftedPieri_two a b hba, ?_, ?_, ?_⟩
    · unfold IsKlyachkoShifted2; omega
    · intro hlt; unfold IsKlyachkoShifted2; omega
    · intro hge; unfold IsKlyachkoShifted2; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hne : x 0 + 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx
      simp only [shiftedSchur_two, fall]
      field_simp [hne]
      ring
    · intro l₁ l₂ hle
      unfold IsKlyachkoShifted2
      simp only [Prod.mk.injEq]
      omega
    · intro x hx
      have hne : x 0 + 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx
      simp only [shiftedSchur_two, fall]
      field_simp [hne]
      ring
    · intro l₁ l₂ hle
      unfold IsKlyachkoShifted2
      simp only [Prod.mk.injEq]
      omega
    · intro x hx
      have hne : x 0 + 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx
      simp only [shiftedSchur_two, fall]
      field_simp [hne]
      ring
    · intro l₁ l₂ hle
      unfold IsKlyachkoShifted2
      simp only [Prod.mk.injEq]
      omega

end MO455015Proof

theorem OMA.solution : type_of% @OMA.S_mo_455015.main := MO455015Proof.main_proof
