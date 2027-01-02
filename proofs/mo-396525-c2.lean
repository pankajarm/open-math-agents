import OMAStatements.S_mo_396525_c2
import Mathlib

/-!
# Proof for mo-396525-c2

Contributed under `@pankajarm`.
Conjunct 1 adapts the proof of `mo-396525` by `@zarnab222-dev` (PR #154051).
Conjuncts 2 to 5 formalize Will Sawin's universal construction, the exact characterization
of `gammaUnif`, the exact non-uniform separation `gamma 3 2 = 2 - √3` and `gamma 4 3 = 0`,
and Joseph Van Name's five structural inequalities for `gamma`.
-/

namespace OMA.P_mo_396525_c2

open OMA.S_mo_396525_c2
open Polynomial

/-! ## Section 1 - Conjunct 1 (Birkhoff-von Neumann with Caratheodory bound) -/

private theorem finrank_le (m : ℕ)
    (V : Submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    (hV : ∀ A ∈ V, (∀ i, ∑ j, A i j = 0) ∧ ∀ j, ∑ i, A i j = 0) :
    Module.finrank ℝ V ≤ m * m := by
  let f : V →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun A =>
        (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix Fin.castSucc Fin.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have hA' :
        ∀ i j : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc j.castSucc = 0 :=
      fun i j => congrFun (congrFun hA i) j
    obtain ⟨hr, hc⟩ := hV A A.2
    have hcol :
        ∀ i : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc (Fin.last m) = 0 := by
      intro i
      have := hr i.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [hA'] using this
    have hrow :
        ∀ j : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) j.castSucc = 0 := by
      intro j
      have := hc j.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [hA'] using this
    have hll : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) (Fin.last m) = 0 := by
      have := hr (Fin.last m)
      rw [Fin.sum_univ_castSucc] at this
      simpa [hrow] using this
    apply Subtype.ext
    funext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [hA', hcol, hrow, hll]
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_matrix] using this

private theorem part1 :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
      ∃ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin n)),
        (k : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 1 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • (σ i).permMatrix ℝ = M := by
  intro n M h0 hr hc
  have hM : M ∈ doublyStochastic ℝ (Fin n) := mem_doublyStochastic_iff_sum.mpr ⟨h0, hr, hc⟩
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hM
  have hσ : ∀ i, ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = z i := fun i => hz ⟨i, rfl⟩
  choose σ hσ using hσ
  have hcard := hai.card_le_finrank_succ
  have hds : ∀ i, z i ∈ doublyStochastic ℝ (Fin n) :=
    fun i => hσ i ▸ permMatrix_mem_doublyStochastic
  have hV : ∀ A ∈ vectorSpan ℝ (Set.range z),
      (∀ i, ∑ j, A i j = 0) ∧ ∀ j, ∑ i, A i j = 0 := by
    intro A hA
    rw [vectorSpan_def] at hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩ := hx
      refine ⟨fun r => ?_, fun c => ?_⟩
      · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
          sum_row_of_mem_doublyStochastic (hds i),
          sum_row_of_mem_doublyStochastic (hds j), sub_self]
      · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib,
          sum_col_of_mem_doublyStochastic (hds i),
          sum_col_of_mem_doublyStochastic (hds j), sub_self]
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨fun r => by simp [Finset.sum_add_distrib, hx.1 r, hy.1 r],
        fun c => by simp [Finset.sum_add_distrib, hx.2 c, hy.2 c]⟩
    | smul a x _ hx =>
      exact ⟨fun r => by simp [← Finset.mul_sum, hx.1 r],
        fun c => by simp [← Finset.mul_sum, hx.2 c]⟩
  have hdim : (Fintype.card ι : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 1 := by
    rcases n with _ | m
    · have h1 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 0 :=
        (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
      have h2 : Fintype.card ι ≤ 1 := by omega
      have h3 : (Fintype.card ι : ℤ) ≤ 1 := by exact_mod_cast h2
      norm_num
      linarith
    · have h1 := finrank_le m _ hV
      have h2 : Fintype.card ι ≤ m * m + 1 := by omega
      have h3 : (Fintype.card ι : ℤ) ≤ (m : ℤ) * m + 1 := by exact_mod_cast h2
      push_cast
      nlinarith
  refine ⟨Fintype.card ι, fun k => w ((Fintype.equivFin ι).symm k),
    fun k => σ ((Fintype.equivFin ι).symm k), hdim, fun k => (hw _).le, ?_, ?_⟩
  · exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => w i)).trans hw1
  · refine (Equiv.sum_comp (Fintype.equivFin ι).symm
      (fun i => w i • (σ i).permMatrix ℝ)).trans ?_
    simp only [hσ]
    exact hwz

/-! ## Section 2 - Doubly stochastic matrices, quotient eigenvalues, and reduced matrix -/

private lemma permMatrix_apply_eq {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (σ : Equiv.Perm α) (i j : α) :
    (σ.permMatrix R) i j = if j = σ i then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma permMatrix_row_sum {α R : Type*} [DecidableEq α] [Fintype α] [Semiring R]
    (σ : Equiv.Perm α) (i : α) :
    ∑ j : α, (σ.permMatrix R) i j = 1 := by
  simp only [permMatrix_apply_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma permMatrix_col_sum {α R : Type*} [DecidableEq α] [Fintype α] [Semiring R]
    (σ : Equiv.Perm α) (j : α) :
    ∑ i : α, (σ.permMatrix R) i j = 1 := by
  have h1 : ∀ i : α, (σ.permMatrix R) i j = if i = σ.symm j then 1 else 0 := by
    intro i
    rw [permMatrix_apply_eq]
    by_cases h : j = σ i
    · have hi : i = σ.symm j := by rw [h, Equiv.symm_apply_apply]
      rw [if_pos h, if_pos hi]
    · have hi : i ≠ σ.symm j := by
        intro heq
        exact h (by rw [heq, Equiv.apply_symm_apply])
      rw [if_neg h, if_neg hi]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma permMatrix_nonneg {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (i j : α) :
    0 ≤ (σ.permMatrix ℝ) i j := by
  rw [permMatrix_apply_eq]
  split_ifs <;> norm_num

private lemma isConvexPermComb_doublyStochastic {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsConvexPermComb r A) :
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) := by
  obtain ⟨w, σ, hw, hw1, rfl⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (permMatrix_nonneg (σ t) i j)
  · intro i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, permMatrix_row_sum, mul_one]
    exact hw1
  · intro j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, permMatrix_col_sum, mul_one]
    exact hw1

private lemma isUnifPermAvg_isConvexPermComb {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnifPermAvg r A) :
    IsConvexPermComb r A := by
  obtain ⟨σ, rfl⟩ := hA
  refine ⟨fun _ => (1 : ℝ) / (r : ℝ), σ, fun _ => by positivity, ?_, rfl⟩
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  simp [hr0]

private lemma row_sum_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} {cA cB : R}
    (hA : ∀ i, ∑ j, A i j = cA) (hB : ∀ i, ∑ j, B i j = cB) :
    ∀ i, ∑ j, (A * B) i j = cA * cB := by
  intro i
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB, ← Finset.sum_mul, hA]

private lemma col_sum_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} {cA cB : R}
    (hA : ∀ j, ∑ i, A i j = cA) (hB : ∀ j, ∑ i, B i j = cB) :
    ∀ j, ∑ i, (A * B) i j = cA * cB := by
  intro j
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA, ← Finset.mul_sum, hB]

private lemma row_sum_pow {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {c : R} (hA : ∀ i, ∑ j, A i j = c) (k : ℕ) :
    ∀ i, ∑ j, (A ^ k) i j = c ^ k := by
  induction k with
  | zero =>
    intro i
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simpa [pow_succ] using row_sum_mul ih hA

private lemma col_sum_pow {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {c : R} (hA : ∀ j, ∑ i, A i j = c) (k : ℕ) :
    ∀ j, ∑ i, (A ^ k) i j = c ^ k := by
  induction k with
  | zero =>
    intro j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simpa [pow_succ] using col_sum_mul ih hA

private lemma nonneg_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (A * B) i j := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

private lemma nonneg_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact nonneg_mul ih hA

private lemma isQuotEigenvalue_iff_zero_sum {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) (μ : ℂ) :
    IsQuotEigenvalue A μ ↔
      ∃ u : Fin n → ℂ, u ≠ 0 ∧ (∑ i, u i = 0) ∧
        (A.map Complex.ofReal).mulVec u = μ • u := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · rintro ⟨v, hvnc, c, hv⟩
    let avg : ℂ := (∑ i, v i) / (n : ℂ)
    let u : Fin n → ℂ := fun i => v i - avg
    have hsum_u : ∑ i, u i = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, avg]
      field_simp [hnC]
      ring
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hvnc avg
      funext i
      have hi := congrFun h0 i
      simp only [u, Pi.zero_apply, sub_eq_zero] at hi
      exact hi
    have hA_one : (A.map Complex.ofReal).mulVec (fun _ => avg) = fun _ => avg := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← Finset.sum_mul]
      have hri : (∑ j : Fin n, (A i j : ℂ)) = 1 := by exact_mod_cast hrow i
      rw [hri, one_mul]
    have hAu_eq : (A.map Complex.ofReal).mulVec u =
        μ • u + fun _ => c + (μ - 1) * avg := by
      funext i
      have h1 : (A.map Complex.ofReal).mulVec u i =
          (A.map Complex.ofReal).mulVec v i - (A.map Complex.ofReal).mulVec (fun _ => avg) i := by
        simp only [u, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [h1, hv, hA_one]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
      ring
    have hsum_Au : ∑ i, (A.map Complex.ofReal).mulVec u i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [Finset.sum_comm]
      have hcolC : ∀ j : Fin n, ∑ i : Fin n, (A i j : ℂ) * u j = u j := by
        intro j
        rw [← Finset.sum_mul]
        have hcj : (∑ i : Fin n, (A i j : ℂ)) = 1 := by exact_mod_cast hcol j
        rw [hcj, one_mul]
      simp_rw [hcolC]
      exact hsum_u
    have hc_zero : c + (μ - 1) * avg = 0 := by
      have hsum_rhs : ∑ i : Fin n, ((μ • u + fun _ => c + (μ - 1) * avg) : Fin n → ℂ) i =
          (n : ℂ) * (c + (μ - 1) * avg) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsum_u, mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have h0 : (n : ℂ) * (c + (μ - 1) * avg) = 0 := by
        rw [← hsum_rhs, ← hAu_eq, hsum_Au]
      exact (mul_eq_zero.mp h0).resolve_left hnC
    refine ⟨u, hu_ne, hsum_u, ?_⟩
    rw [hAu_eq, hc_zero]
    funext i
    simp
  · rintro ⟨u, hu_ne, hsum_u, hAu⟩
    refine ⟨u, ?_, 0, ?_⟩
    · intro c hc
      have h0 : (n : ℂ) * c = 0 := by
        have : ∑ i : Fin n, u i = (n : ℂ) * c := by
          simp [hc]
        rw [← this, hsum_u]
      have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_left hnC
      apply hu_ne
      rw [hc, hc0]
      rfl
    · funext i
      simpa using congrFun hAu i

private lemma isQuotEigenvalue_norm_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1)
    {μ : ℂ} (hμ : IsQuotEigenvalue A μ) :
    ‖μ‖ ≤ 1 := by
  rcases n with _ | m
  · obtain ⟨v, hvnc, _⟩ := hμ
    exfalso
    exact hvnc 0 (funext fun i => Fin.elim0 i)
  · rw [isQuotEigenvalue_iff_zero_sum (Nat.succ_pos m) hrow hcol] at hμ
    obtain ⟨u, hu_ne, _, hAu⟩ := hμ
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖)
      Finset.univ_nonempty
    have hui0_pos : 0 < ‖u i0‖ := by
      by_contra hle
      push Not at hle
      apply hu_ne
      funext j
      have hj : ‖u j‖ ≤ 0 := (hi0 j (Finset.mem_univ j)).trans hle
      exact norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
    have h1 : ‖μ‖ * ‖u i0‖ ≤ ‖u i0‖ := by
      calc ‖μ‖ * ‖u i0‖
          = ‖(μ • u) i0‖ := by simp
        _ = ‖(A.map Complex.ofReal).mulVec u i0‖ := by rw [← hAu]
        _ = ‖∑ j, (A i0 j : ℂ) * u j‖ := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j, ‖(A i0 j : ℂ) * u j‖ := norm_sum_le _ _
        _ = ∑ j, A i0 j * ‖u j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i0 j)]
        _ ≤ ∑ j, A i0 j * ‖u i0‖ := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j)) (h0 i0 j)
        _ = (∑ j, A i0 j) * ‖u i0‖ := by rw [← Finset.sum_mul]
        _ = ‖u i0‖ := by rw [hrow i0, one_mul]
    nlinarith

private lemma spectralRadiusQuot_bddAbove {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) :
    BddAbove ({(0 : ℝ)} ∪ {x : ℝ | ∃ μ : ℂ, IsQuotEigenvalue A μ ∧ ‖μ‖ = x}) := by
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨μ, hμ, rfl⟩)
  · norm_num
  · exact isQuotEigenvalue_norm_le_one h0 hrow hcol hμ

private lemma spectralRadiusQuot_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) :
    0 ≤ spectralRadiusQuot A :=
  le_csSup (spectralRadiusQuot_bddAbove h0 hrow hcol) (Or.inl rfl)

private lemma spectralRadiusQuot_le_of_forall {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ μ : ℂ, IsQuotEigenvalue A μ → ‖μ‖ ≤ B) :
    spectralRadiusQuot A ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨μ, hμ, rfl⟩)
  · exact hB
  · exact h μ hμ

private lemma le_spectralRadiusQuot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1)
    {μ : ℂ} (hμ : IsQuotEigenvalue A μ) :
    ‖μ‖ ≤ spectralRadiusQuot A :=
  le_csSup (spectralRadiusQuot_bddAbove h0 hrow hcol) (Or.inr ⟨μ, hμ, rfl⟩)

/-- The `(m × m)` reduced matrix of an `(m + 1) × (m + 1)` matrix on `ℂ^{m+1} / span(1)`. -/
private def redMat {m : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => A i.succ j.succ - A 0 j.succ

private lemma redMat_map {m : ℕ} {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (redMat A).map f = redMat (A.map f) := by
  ext i j
  simp [redMat]

private lemma redMat_smul {m : ℕ} {R : Type*} [CommRing R] (c : R)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    redMat (c • A) = c • redMat A := by
  ext i j
  simp [redMat, mul_sub]

private lemma redMat_one {m : ℕ} {R : Type*} [Ring R] :
    redMat (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = 1 := by
  ext i j
  simp [redMat, Matrix.one_apply, (Fin.succ_ne_zero j).symm]

private lemma redMat_mul {m : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) R} {cA : R}
    (hA : ∀ i, ∑ j, A i j = cA) :
    redMat (A * B) = redMat A * redMat B := by
  ext i k
  simp only [redMat, Matrix.of_apply, Matrix.mul_apply]
  have hrow0 : ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) = A 0 0 - A i.succ 0 := by
    have h1 := hA i.succ
    have h2 := hA 0
    rw [Fin.sum_univ_succ] at h1 h2
    rw [Finset.sum_sub_distrib]
    linear_combination h1 - h2
  calc ∑ j : Fin (m + 1), A i.succ j * B j k.succ - ∑ j : Fin (m + 1), A 0 j * B j k.succ
      = ∑ j : Fin (m + 1), (A i.succ j - A 0 j) * B j k.succ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = (A i.succ 0 - A 0 0) * B 0 k.succ +
          ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) * B j.succ k.succ := by
          rw [Fin.sum_univ_succ]
    _ = -(A 0 0 - A i.succ 0) * B 0 k.succ +
          ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) * B j.succ k.succ := by ring
    _ = -(∑ j : Fin m, (A i.succ j.succ - A 0 j.succ)) * B 0 k.succ +
          ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) * B j.succ k.succ := by rw [hrow0]
    _ = ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) * (B j.succ k.succ - B 0 k.succ) := by
          have hsub :
              ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) * (B j.succ k.succ - B 0 k.succ) =
              ∑ j : Fin m, (A i.succ j.succ - A 0 j.succ) * B j.succ k.succ -
                (∑ j : Fin m, (A i.succ j.succ - A 0 j.succ)) * B 0 k.succ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [← Finset.sum_sub_distrib]
          rw [hsub]
          ring

private lemma redMat_pow {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} {cA : R}
    (hA : ∀ i, ∑ j, A i j = cA) (k : ℕ) :
    redMat (A ^ k) = (redMat A) ^ k := by
  induction k with
  | zero => exact redMat_one
  | succ k ih =>
    rw [pow_succ, pow_succ, redMat_mul (row_sum_pow hA k), ih]

private lemma isQuotEigenvalue_iff_redMat_mulVec {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hrow : ∀ i, ∑ j, A i j = 1) (μ : ℂ) :
    IsQuotEigenvalue A μ ↔
      ∃ w : Fin m → ℂ, w ≠ 0 ∧ ((redMat A).map Complex.ofReal).mulVec w = μ • w := by
  have hrowC : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), (A i j : ℂ) = 1 := by
    intro i; exact_mod_cast hrow i
  constructor
  · rintro ⟨v, hvnc, c, hv⟩
    let w : Fin m → ℂ := fun i => v i.succ - v 0
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hvnc (v 0)
      funext k
      refine Fin.cases rfl (fun i => ?_) k
      have hi := congrFun h0 i
      simp only [w, Pi.zero_apply, sub_eq_zero] at hi
      exact hi
    refine ⟨w, hw_ne, ?_⟩
    funext i
    have hsum_diff : ∑ j : Fin m, ((A i.succ j.succ : ℂ) - (A 0 j.succ : ℂ)) =
        (A 0 0 : ℂ) - (A i.succ 0 : ℂ) := by
      have h1 := hrowC i.succ
      have h2 := hrowC 0
      rw [Fin.sum_univ_succ] at h1 h2
      rw [Finset.sum_sub_distrib]
      linear_combination h1 - h2
    have hcalc : ((redMat A).map Complex.ofReal).mulVec w i =
        (A.map Complex.ofReal).mulVec v i.succ - (A.map Complex.ofReal).mulVec v 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, redMat, Matrix.of_apply, w]
      simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_diff]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hcalc, hv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
    ring
  · rintro ⟨w, hw_ne, hw⟩
    let v : Fin (m + 1) → ℂ := Fin.cons 0 w
    have hvnc : ∀ c : ℂ, v ≠ fun _ => c := by
      intro c hc
      have hc0 : c = 0 := by
        have := congrFun hc 0
        simpa [v] using this.symm
      apply hw_ne
      funext i
      have := congrFun hc i.succ
      simpa [v, hc0] using this
    refine ⟨v, hvnc, (A.map Complex.ofReal).mulVec v 0, ?_⟩
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [v]
    · have hi := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, redMat, Matrix.of_apply,
        Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_succ, v, Fin.cons_zero,
        Fin.cons_succ, mul_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hi

private lemma isQuotEigenvalue_iff_charpoly_root {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hrow : ∀ i, ∑ j, A i j = 1) (μ : ℂ) :
    IsQuotEigenvalue A μ ↔
      Polynomial.IsRoot ((redMat A).map Complex.ofReal).charpoly μ := by
  rw [isQuotEigenvalue_iff_redMat_mulVec hrow, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have hdiag : ∀ w : Fin m → ℂ, (Matrix.scalar (Fin m) μ).mulVec w = μ • w := fun w => by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨w, hw_ne, hw⟩
    refine ⟨w, hw_ne, ?_⟩
    rw [Matrix.sub_mulVec, hdiag, hw, sub_self]
  · rintro ⟨w, hw_ne, hw⟩
    refine ⟨w, hw_ne, ?_⟩
    rw [Matrix.sub_mulVec, hdiag, sub_eq_zero] at hw
    exact hw.symm

private lemma det_list_prod_eq_zero {m : ℕ} (L : List (Matrix (Fin m) (Fin m) ℂ))
    (h : L.prod.det = 0) : ∃ M ∈ L, M.det = 0 := by
  induction L with
  | nil => simp at h
  | cons M L ih =>
    rw [List.prod_cons, Matrix.det_mul, mul_eq_zero] at h
    rcases h with hM | hL
    · exact ⟨M, List.mem_cons_self, hM⟩
    · obtain ⟨N, hN, hN0⟩ := ih hL
      exact ⟨N, List.mem_cons_of_mem M hN, hN0⟩

private lemma isQuotEigenvalue_pow_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i, ∑ j, A i j = 1) {k : ℕ} (hk : 1 ≤ k) (lam : ℂ) :
    IsQuotEigenvalue (A ^ k) lam ↔ ∃ μ : ℂ, IsQuotEigenvalue A μ ∧ μ ^ k = lam := by
  rcases n with _ | m
  · constructor
    · rintro ⟨v, hvnc, _⟩; exact False.elim (hvnc 0 (funext fun i => Fin.elim0 i))
    · rintro ⟨μ, ⟨v, hvnc, _⟩, _⟩; exact False.elim (hvnc 0 (funext fun i => Fin.elim0 i))
  · have hrowk : ∀ i, ∑ j, (A ^ k) i j = 1 := by
      simpa using row_sum_pow hrow k
    rw [isQuotEigenvalue_iff_redMat_mulVec hrowk]
    simp_rw [isQuotEigenvalue_iff_redMat_mulVec hrow]
    let M : Matrix (Fin m) (Fin m) ℂ := (redMat A).map Complex.ofReal
    have hMk : ((redMat (A ^ k)).map Complex.ofReal) = M ^ k := by
      rw [redMat_pow hrow k]
      exact Matrix.map_pow (redMat A) Complex.ofRealHom k
    rw [hMk]
    constructor
    · rintro ⟨w, hw_ne, hMw⟩
      let p : Polynomial ℂ := X ^ k - C lam
      have hp_monic : p.Monic :=
        Polynomial.monic_X_pow_sub_C lam (by omega)
      have hp_splits : p.Splits := IsAlgClosed.splits p
      have hp_prod : (p.roots.map fun a => X - C a).prod = p :=
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic
          (Polynomial.splits_iff_card_roots.mp hp_splits)
      have hdet0 : (Polynomial.aeval M p).det = 0 := by
        rw [← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨w, hw_ne, ?_⟩
        have haeval : Polynomial.aeval M p = M ^ k - lam • (1 : Matrix (Fin m) (Fin m) ℂ) := by
          simp [p, Algebra.algebraMap_eq_smul_one]
        rw [haeval, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw, sub_self]
      obtain ⟨L, hL⟩ := Quotient.exists_rep p.roots
      have hL' : (L : Multiset ℂ) = p.roots := hL
      have hL_aeval : Polynomial.aeval M p =
          (L.map fun a => M - a • (1 : Matrix (Fin m) (Fin m) ℂ)).prod := by
        rw [← hp_prod, ← hL', Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hL_aeval] at hdet0
      obtain ⟨N, hN_mem, hN_det⟩ := det_list_prod_eq_zero _ hdet0
      obtain ⟨μ, hμ_L, rfl⟩ := List.mem_map.mp hN_mem
      have hμ_root : μ ∈ p.roots := by rw [← hL]; exact hμ_L
      have hroot : μ ^ k = lam := by
        have hr : p.IsRoot μ := (Polynomial.mem_roots hp_monic.ne_zero).mp hμ_root
        simpa [p, Polynomial.IsRoot, sub_eq_zero] using hr
      have hmulvec : ∃ v : Fin m → ℂ, v ≠ 0 ∧ M.mulVec v = μ • v := by
        rw [← Matrix.exists_mulVec_eq_zero_iff] at hN_det
        obtain ⟨v, hv_ne, hv⟩ := hN_det
        refine ⟨v, hv_ne, ?_⟩
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
        exact hv
      exact ⟨μ, hmulvec, hroot⟩
    · rintro ⟨μ, ⟨v, hv_ne, hv⟩, rfl⟩
      refine ⟨v, hv_ne, ?_⟩
      have hpow : ∀ t : ℕ, (M ^ t).mulVec v = (μ ^ t) • v := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
      exact hpow k

private lemma spectralRadiusQuot_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    spectralRadiusQuot (A ^ k) = (spectralRadiusQuot A) ^ k := by
  have h0k := nonneg_pow h0 k
  have hrowk : ∀ i, ∑ j, (A ^ k) i j = 1 := by simpa using row_sum_pow hrow k
  have hcolk : ∀ j, ∑ i, (A ^ k) i j = 1 := by simpa using col_sum_pow hcol k
  have hsr_nonneg : 0 ≤ spectralRadiusQuot A := spectralRadiusQuot_nonneg h0 hrow hcol
  apply le_antisymm
  · refine spectralRadiusQuot_le_of_forall (pow_nonneg hsr_nonneg k) ?_
    intro lam hlam
    rw [isQuotEigenvalue_pow_iff hrow hk] at hlam
    obtain ⟨μ, hμ, rfl⟩ := hlam
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg μ) (le_spectralRadiusQuot h0 hrow hcol hμ) k
  · by_cases hzero : spectralRadiusQuot A = 0
    · rw [hzero, zero_pow (by omega)]
      exact spectralRadiusQuot_nonneg h0k hrowk hcolk
    · have hsrk_nonneg : 0 ≤ spectralRadiusQuot (A ^ k) :=
        spectralRadiusQuot_nonneg h0k hrowk hcolk
      have hroot_le : spectralRadiusQuot A ≤ (spectralRadiusQuot (A ^ k)) ^ ((1 : ℝ) / (k : ℝ)) := by
        refine spectralRadiusQuot_le_of_forall (Real.rpow_nonneg hsrk_nonneg _) ?_
        intro μ hμ
        have hμk : IsQuotEigenvalue (A ^ k) (μ ^ k) :=
          (isQuotEigenvalue_pow_iff hrow hk (μ ^ k)).mpr ⟨μ, hμ, rfl⟩
        have hle : ‖μ‖ ^ k ≤ spectralRadiusQuot (A ^ k) := by
          simpa [norm_pow] using le_spectralRadiusQuot h0k hrowk hcolk hμk
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have h1 : (‖μ‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) ≤
            (spectralRadiusQuot (A ^ k)) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (norm_nonneg μ) k) hle (by positivity)
        have h2 : (‖μ‖ ^ k) ^ ((1 : ℝ) / (k : ℝ)) = ‖μ‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg μ)]
          simp [hkpos.ne']
        rwa [h2] at h1
      calc (spectralRadiusQuot A) ^ k
          ≤ ((spectralRadiusQuot (A ^ k)) ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ hsr_nonneg hroot_le k
        _ = spectralRadiusQuot (A ^ k) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hsrk_nonneg]
            have hkpos : (k : ℝ) ≠ 0 := by positivity
            simp [hkpos]

private lemma gamma_bddBelow (n r : ℕ) :
    BddBelow {x : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive A ∧ IsConvexPermComb r A ∧ spectralRadiusQuot A = x} := by
  refine ⟨0, ?_⟩
  rintro x ⟨A, _, hA, rfl⟩
  obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hA
  exact spectralRadiusQuot_nonneg h0 hrow hcol

private lemma gammaUnif_bddBelow (n r : ℕ) (hr : 1 ≤ r) :
    BddBelow {x : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive A ∧ IsUnifPermAvg r A ∧ spectralRadiusQuot A = x} := by
  refine ⟨0, ?_⟩
  rintro x ⟨A, _, hA, rfl⟩
  obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic (isUnifPermAvg_isConvexPermComb hr hA)
  exact spectralRadiusQuot_nonneg h0 hrow hcol

/-! ## Section 3 - Will Sawin's universal construction (Conjunct 2) -/

private lemma add_mod_cancel {g a b i : ℕ} (ha : a < g) (hb : b < g)
    (h : (i + a) % g = (i + b) % g) : a = b := by
  have h1 : (i + a) % g = (i % g + a) % g := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (i + b) % g = (i % g + b) % g := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at h
  have hg : 0 < g := by omega
  have hi : i % g < g := Nat.mod_lt i hg
  by_cases hia : i % g + a < g <;> by_cases hib : i % g + b < g
  · rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_of_lt hib] at h; omega
  · have hmodb : (i % g + b) % g = i % g + b - g := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hia, hmodb] at h; omega
  · have hmoda : (i % g + a) % g = i % g + a - g := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmoda, Nat.mod_eq_of_lt hib] at h; omega
  · have hmoda : (i % g + a) % g = i % g + a - g := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmodb : (i % g + b) % g = i % g + b - g := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmoda, hmodb] at h; omega

private def sawinFun (n r : ℕ) (hn : 1 ≤ n) (i : Fin r) (x : Fin n) : Fin n :=
  ⟨(r * x.val + (i.val + x.val / (n / Nat.gcd n r)) % r) % n, Nat.mod_lt _ (by omega)⟩

private lemma sawinFun_injective {n r : ℕ} (hn : 1 ≤ n) (i : Fin r) :
    Function.Injective (sawinFun n r hn i) := by
  intro x1 x2 heq
  have hval : (r * x1.val + (i.val + x1.val / (n / Nat.gcd n r)) % r) % n =
      (r * x2.val + (i.val + x2.val / (n / Nat.gcd n r)) % r) % n :=
    congrArg Fin.val heq
  set g := Nat.gcd n r
  set m := n / g
  set r' := r / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r (by omega)
  have hgn : g ∣ n := Nat.gcd_dvd_left n r
  have hgr : g ∣ r := Nat.gcd_dvd_right n r
  have hgm : g * m = n := Nat.mul_div_cancel' hgn
  have hgr' : g * r' = r := Nat.mul_div_cancel' hgr
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, mul_zero] at hgm; omega
    · exact hmpos
  have hmod_g : ∀ x : Fin n,
      ((r * x.val + (i.val + x.val / m) % r) % n) % g = (i.val + x.val / m) % g := by
    intro x
    rw [Nat.mod_mod_of_dvd _ hgn, Nat.add_mod,
      Nat.mul_mod, Nat.mod_eq_zero_of_dvd hgr, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod_of_dvd _ hgr, Nat.mod_mod]
  have hdiv_lt : ∀ x : Fin n, x.val / m < g := by
    intro x
    rw [Nat.div_lt_iff_lt_mul hm_pos, hgm]
    exact x.isLt
  have hq_mod : (i.val + x1.val / m) % g = (i.val + x2.val / m) % g := by
    rw [← hmod_g x1, ← hmod_g x2, hval]
  have hq_eq : x1.val / m = x2.val / m :=
    add_mod_cancel (hdiv_lt x1) (hdiv_lt x2) hq_mod
  set t := (i.val + x1.val / m) % r
  have hval' : (r * x1.val + t) % n = (r * x2.val + t) % n := by
    simpa [t, hq_eq] using hval
  have hrmod : (r * x1.val) % n = (r * x2.val) % n := by
    have hZ : ((r * x1.val : ℕ) : ℤ) ≡ ((r * x2.val : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
      have h1 : ((r * x1.val + t : ℕ) : ℤ) ≡ ((r * x2.val + t : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
        rw [Int.ModEq]
        exact_mod_cast hval'
      push_cast at h1
      exact Int.ModEq.add_right_cancel' (t : ℤ) h1
    rw [Int.ModEq] at hZ
    exact_mod_cast hZ
  have hcop : Nat.Coprime m r' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_diff : m ∣ (if x1.val ≤ x2.val then x2.val - x1.val else x1.val - x2.val) := by
    have hdiff_mod : ∀ a b : ℕ, a ≤ b → (r * a) % n = (r * b) % n → m ∣ (b - a) := by
      intro a b hab hmod
      have hndvd : n ∣ r * (b - a) := by
        rw [Nat.mul_sub_left_distrib]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left r hab)).mp hmod
      rw [← hgm, ← hgr', mul_assoc] at hndvd
      have hmdvd : m ∣ r' * (b - a) := (mul_dvd_mul_iff_left hg_pos.ne').mp hndvd
      exact hcop.dvd_of_dvd_mul_left hmdvd
    split_ifs with hle
    · exact hdiff_mod x1.val x2.val hle hrmod
    · exact hdiff_mod x2.val x1.val (by omega) hrmod.symm
  have hbound : (if x1.val ≤ x2.val then x2.val - x1.val else x1.val - x2.val) < m := by
    have h1 := Nat.div_add_mod x1.val m
    have h2 := Nat.div_add_mod x2.val m
    have hm1 := Nat.mod_lt x1.val hm_pos
    have hm2 := Nat.mod_lt x2.val hm_pos
    rw [hq_eq] at h1
    split_ifs <;> omega
  have hzero : (if x1.val ≤ x2.val then x2.val - x1.val else x1.val - x2.val) = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_diff hbound
  ext
  split_ifs at hzero <;> omega

private noncomputable def sawinPerm (n r : ℕ) (hn : 1 ≤ n) (_hr : 1 ≤ r) (i : Fin r) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (sawinFun n r hn i)
    ((Finite.injective_iff_bijective).mp (sawinFun_injective hn i))

private noncomputable def sawinMat (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) • (sawinPerm n r hn hr i).permMatrix ℝ

private lemma sawinMat_apply {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (x y : Fin n) :
    sawinMat n r hn hr x y =
      ((Finset.univ.filter (fun t : Fin r => (r * x.val + t.val) % n = y.val)).card : ℝ) /
        (r : ℝ) := by
  simp only [sawinMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_eq]
  rw [← Finset.mul_sum]
  let hshift : Equiv.Perm (Fin r) :=
    { toFun := fun i => ⟨(i.val + x.val / (n / Nat.gcd n r)) % r, Nat.mod_lt _ (by omega)⟩
      invFun := fun j =>
        ⟨(j.val + r - (x.val / (n / Nat.gcd n r)) % r) % r, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext
        dsimp only
        set c := x.val / (n / Nat.gcd n r)
        have hmodc : (i.val + c) % r = (i.val + c % r) % r := by
          rw [Nat.add_mod, Nat.add_mod i.val (c % r), Nat.mod_mod]
        rw [hmodc]
        have hi := i.isLt
        have hc := Nat.mod_lt c (show 0 < r by omega)
        by_cases hlt : i.val + c % r < r
        · rw [Nat.mod_eq_of_lt hlt]
          have : i.val + c % r + r - c % r = i.val + r := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hmod : (i.val + c % r) % r = i.val + c % r - r := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : i.val + c % r - r + r - c % r = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        ext
        dsimp only
        set c := x.val / (n / Nat.gcd n r)
        have hj := j.isLt
        have hc := Nat.mod_lt c (show 0 < r by omega)
        have h1 : ((j.val + r - c % r) % r + c) % r =
            ((j.val + r - c % r) + c % r) % r := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (j.val + r - c % r) (c % r), Nat.mod_mod]
        rw [h1]
        have h2 : j.val + r - c % r + c % r = j.val + r := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  have hsum :
      ∑ i : Fin r, (if y = sawinPerm n r hn hr i x then (1 : ℝ) else 0) =
      ∑ t : Fin r, (if (r * x.val + t.val) % n = y.val then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv hshift _ _ fun i => ?_
    have hval : (sawinPerm n r hn hr i x).val = (r * x.val + (hshift i).val) % n := by
      simp [sawinPerm, sawinFun, hshift]
    have heq : (y = sawinPerm n r hn hr i x) ↔ (r * x.val + (hshift i).val) % n = y.val := by
      constructor
      · intro h; rw [← hval, h]
      · intro h; ext; rw [hval, h]
    simp [heq]
  rw [hsum, Finset.sum_boole, one_div, inv_mul_eq_div]

private lemma sawinMat_pow_apply {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k)
    (x y : Fin n) :
    (sawinMat n r hn hr ^ k) x y =
      ((Finset.univ.filter (fun t : Fin (r ^ k) =>
        (r ^ k * x.val + t.val) % n = y.val)).card : ℝ) / ((r : ℝ) ^ k) := by
  induction k generalizing x y with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp only [Nat.zero_add, pow_one]
      rw [sawinMat_apply hn hr x y]
      have hcard :
          (Finset.univ.filter (fun t : Fin r => (r * x.val + t.val) % n = y.val)).card =
          (Finset.univ.filter (fun t : Fin (r ^ 1) =>
            (r * x.val + t.val) % n = y.val)).card := by
        refine Finset.card_bij (fun (t : Fin r) _ => t.cast (pow_one r).symm) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht
        · intro t1 _ t2 _ h
          exact Fin.ext (congrArg (Fin.val (n := r ^ 1)) h)
        · intro t ht
          refine ⟨t.cast (pow_one r), ?_, by ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht
      rw [hcard]
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      rw [pow_succ']
      simp only [Matrix.mul_apply, sawinMat_apply hn hr, ih hk1]
      have hdiv_out :
          ∑ z : Fin n,
            ((Finset.univ.filter (fun t1 : Fin r =>
                (r * x.val + t1.val) % n = z.val)).card : ℝ) / (r : ℝ) *
            (((Finset.univ.filter (fun t2 : Fin (r ^ (k + 1)) =>
                (r ^ (k + 1) * z.val + t2.val) % n = y.val)).card : ℝ) /
              ((r : ℝ) ^ (k + 1))) =
          (∑ z : Fin n,
            ((Finset.univ.filter (fun t1 : Fin r =>
                (r * x.val + t1.val) % n = z.val)).card *
              (Finset.univ.filter (fun t2 : Fin (r ^ (k + 1)) =>
                (r ^ (k + 1) * z.val + t2.val) % n = y.val)).card : ℕ) : ℝ) /
            ((r : ℝ) ^ (k + 2)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        push_cast
        rw [pow_succ']
        ring
      rw [hdiv_out]
      congr 1
      norm_cast
      have hcard_eq :
          ∑ z : Fin n,
            (Finset.univ.filter (fun t1 : Fin r =>
                (r * x.val + t1.val) % n = z.val)).card *
            (Finset.univ.filter (fun t2 : Fin (r ^ (k + 1)) =>
                (r ^ (k + 1) * z.val + t2.val) % n = y.val)).card =
          (Finset.univ.filter (fun p : Fin r × Fin (r ^ (k + 1)) =>
            (r ^ (k + 1) * ((r * x.val + p.1.val) % n) + p.2.val) % n = y.val)).card := by
        have hstep :
            ∀ z : Fin n,
              (Finset.univ.filter (fun t1 : Fin r =>
                  (r * x.val + t1.val) % n = z.val)).card *
              (Finset.univ.filter (fun t2 : Fin (r ^ (k + 1)) =>
                  (r ^ (k + 1) * z.val + t2.val) % n = y.val)).card =
              (Finset.univ.filter (fun p : Fin r × Fin (r ^ (k + 1)) =>
                (r * x.val + p.1.val) % n = z.val ∧
                (r ^ (k + 1) * z.val + p.2.val) % n = y.val)).card := by
          intro z
          rw [← Finset.card_product]
          congr 1
          ext ⟨t1, t2⟩
          simp
        simp_rw [hstep]
        rw [← Finset.card_biUnion]
        · congr 1
          ext ⟨t1, t2⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨z, hz, hy⟩
            rwa [hz]
          · intro hy
            exact ⟨⟨(r * x.val + t1.val) % n, Nat.mod_lt _ (by omega)⟩, rfl, hy⟩
        · intro z1 _ z2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          apply hne
          ext
          rw [← hp1.1, hp2.1]
      rw [hcard_eq]
      let e : Fin r × Fin (r ^ (k + 1)) ≃ Fin (r ^ (k + 2)) :=
        finProdFinEquiv.trans (finCongr (show r * r ^ (k + 1) = r ^ (k + 2) by
          rw [pow_succ' r (k + 1)]))
      have hmul_mod_add : ∀ a b c : ℕ, (a * b + c) % n = (a * (b % n) + c) % n := by
        intro a b c
        rw [Nat.add_mod (a * b), Nat.mul_mod a b,
          Nat.add_mod (a * (b % n)), Nat.mul_mod a (b % n), Nat.mod_mod]
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have heval : (e p).val = r ^ (k + 1) * p.1.val + p.2.val := by
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
            Equiv.coe_fn_mk]
          ring
        rw [heval]
        have hl : r ^ (k + 2) * x.val + (r ^ (k + 1) * p.1.val + p.2.val) =
            r ^ (k + 1) * (r * x.val + p.1.val) + p.2.val := by
          have hp2 : r ^ (k + 2) = r ^ (k + 1) * r := pow_succ r (k + 1)
          nlinarith
        rw [hl, hmul_mod_add]
        exact hp
      · intro p1 _ p2 _ h
        exact e.injective h
      · intro t ht
        refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have heval : (e (e.symm t)).val = r ^ (k + 1) * (e.symm t).1.val + (e.symm t).2.val := by
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
            Equiv.coe_fn_mk]
          ring
        rw [e.apply_symm_apply] at heval
        have hl : r ^ (k + 2) * x.val + (r ^ (k + 1) * (e.symm t).1.val + (e.symm t).2.val) =
            r ^ (k + 1) * (r * x.val + (e.symm t).1.val) + (e.symm t).2.val := by
          have hp2 : r ^ (k + 2) = r ^ (k + 1) * r := pow_succ r (k + 1)
          nlinarith
        rw [← hmul_mod_add, ← hl, ← heval]
        exact ht

private lemma card_mod_filter_bounds {n M a y : ℕ} (hn : 1 ≤ n) (hy : y < n) :
    M / n ≤ (Finset.univ.filter (fun t : Fin M => (a + t.val) % n = y)).card ∧
    (Finset.univ.filter (fun t : Fin M => (a + t.val) % n = y)).card ≤ M / n + 1 := by
  set q := M / n
  set s := M % n
  have hM : q * n + s = M := by
    rw [mul_comm]
    exact Nat.div_add_mod M n
  have hs : s < n := Nat.mod_lt M (by omega)
  let t0 : ℕ := (y + n - a % n) % n
  have ht0_lt : t0 < n := Nat.mod_lt _ (by omega)
  have ht0_mod : ∀ t : ℕ, (a + t) % n = y ↔ t % n = t0 := by
    intro t
    have ha := Nat.mod_lt a (show 0 < n by omega)
    constructor
    · intro h
      have h1 : (a % n + t % n) % n = y := by
        rwa [Nat.add_mod] at h
      have ht := Nat.mod_lt t (show 0 < n by omega)
      have h2 : (y + n - a % n) % n = t % n := by
        by_cases hlt : a % n + t % n < n
        · rw [Nat.mod_eq_of_lt hlt] at h1
          have : y + n - a % n = t % n + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        · have hmod : (a % n + t % n) % n = a % n + t % n - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h1
          have : y + n - a % n = t % n := by omega
          rw [this, Nat.mod_eq_of_lt ht]
      exact h2.symm
    · intro h
      rw [Nat.add_mod, h]
      by_cases hle : a % n ≤ y
      · have h1 : y + n - a % n = (y - a % n) + n := by omega
        have h2 : y - a % n < n := by omega
        have h3 : (y + n - a % n) % n = y - a % n := by
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [show t0 = (y + n - a % n) % n from rfl, h3]
        have h4 : a % n + (y - a % n) = y := by omega
        rw [h4, Nat.mod_eq_of_lt hy]
      · have : y + n - a % n < n := by omega
        rw [show t0 = (y + n - a % n) % n from rfl, Nat.mod_eq_of_lt this]
        have : a % n + (y + n - a % n) = y + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  constructor
  · have hle : (Finset.univ : Finset (Fin q)).card ≤
        (Finset.univ.filter (fun t : Fin M => (a + t.val) % n = y)).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin q =>
        (⟨j.val * n + t0, by
          have hj : j.val + 1 ≤ q := j.isLt
          have : j.val * n + t0 < (j.val + 1) * n := by nlinarith
          have : (j.val + 1) * n ≤ q * n := Nat.mul_le_mul_right n hj
          omega⟩ : Fin M)) ?_ ?_
      · intro j _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ht0_mod, Nat.mul_add_mod_of_lt ht0_lt]
      · intro j1 _ j2 _ heq
        have hval : j1.val * n + t0 = j2.val * n + t0 := congrArg Fin.val heq
        ext
        have : j1.val * n = j2.val * n := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
    simpa using hle
  · have hle : (Finset.univ.filter (fun t : Fin M => (a + t.val) % n = y)).card ≤
        (Finset.univ : Finset (Fin (q + 1))).card := by
      refine Finset.card_le_card_of_injOn (fun t : Fin M =>
        (⟨t.val / n, by
          have htlt : t.val < M := t.isLt
          have : t.val < (q + 1) * n := by nlinarith
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this⟩ : Fin (q + 1))) ?_ ?_
      · intro t _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        have hm1 : t1.val % n = t0 := (ht0_mod t1.val).mp ht1
        have hm2 : t2.val % n = t0 := (ht0_mod t2.val).mp ht2
        have hd : t1.val / n = t2.val / n := congrArg Fin.val heq
        ext
        have h1 := Nat.div_add_mod t1.val n
        have h2 := Nat.div_add_mod t2.val n
        rw [hd, hm1] at h1
        rw [hm2] at h2
        linarith
    simpa using hle

private lemma card_mod_filter_dvd {n M a y : ℕ} (hn : 1 ≤ n) (hy : y < n) (hdvd : n ∣ M) :
    (Finset.univ.filter (fun t : Fin M => (a + t.val) % n = y)).card = M / n := by
  set q := M / n
  have hM : q * n = M := by
    rw [mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have hbounds := card_mod_filter_bounds (a := a) (M := M) hn hy
  apply le_antisymm _ hbounds.1
  have hle : (Finset.univ.filter (fun t : Fin M => (a + t.val) % n = y)).card ≤
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin M =>
      (⟨t.val / n, by
        have htlt : t.val < q * n := by rw [hM]; exact t.isLt
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr htlt⟩ : Fin q)) ?_ ?_
    · intro t _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      have hd : t1.val / n = t2.val / n := congrArg Fin.val heq
      have hmod_add : ∀ z : ℕ, (a + z % n) % n = (a + z) % n := fun z => by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmod : t1.val % n = t2.val % n := by
        have h1 : (a + t1.val % n) % n = (a + t2.val % n) % n := by
          rw [hmod_add, hmod_add, ht1, ht2]
        exact add_mod_cancel (Nat.mod_lt t1.val (by omega)) (Nat.mod_lt t2.val (by omega)) h1
      ext
      have h1 := Nat.div_add_mod t1.val n
      have h2 := Nat.div_add_mod t2.val n
      rw [hd, hmod] at h1
      linarith
  simpa using hle

private lemma sawinMat_isPrimitive {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    IsPrimitive (sawinMat n r hn (by omega)) := by
  refine ⟨n, by omega, fun x y => ?_⟩
  rw [sawinMat_pow_apply hn (by omega) n (by omega)]
  have hbounds := card_mod_filter_bounds (a := r ^ n * x.val) (M := r ^ n) hn y.isLt
  have hlt : n < r ^ n := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ r ^ n := Nat.pow_le_pow_left hr n
  have hdiv : 1 ≤ r ^ n / n := Nat.div_pos (by omega) (by omega)
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter (fun t : Fin (r ^ n) =>
      (r ^ n * x.val + t.val) % n = y.val)).card : ℝ) := by
    exact_mod_cast le_trans hdiv hbounds.1
  have hrpos : (0 : ℝ) < (r : ℝ) ^ n := by positivity
  exact div_pos (by linarith) hrpos

private lemma sawinMat_spectralRadius_le {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    spectralRadiusQuot (sawinMat n r hn (by omega)) ≤ 1 / (r : ℝ) := by
  have hds :
      (∀ i j, 0 ≤ sawinMat n r hn (by omega) i j) ∧
      (∀ i, ∑ j, sawinMat n r hn (by omega) i j = 1) ∧
      (∀ j, ∑ i, sawinMat n r hn (by omega) i j = 1) :=
    isConvexPermComb_doublyStochastic
      (isUnifPermAvg_isConvexPermComb (by omega) ⟨sawinPerm n r hn (by omega), rfl⟩)
  refine spectralRadiusQuot_le_of_forall (by positivity) ?_
  intro μ hμ
  rw [isQuotEigenvalue_iff_zero_sum hn hds.2.1 hds.2.2] at hμ
  obtain ⟨u, hu_ne, hsum_u, hAu⟩ := hμ
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n, u x0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu_ne (funext h)
  have hx0_pos : 0 < ‖u x0‖ := norm_pos_iff.mpr hx0
  have hpow : ∀ k : ℕ,
      ((sawinMat n r hn (by omega) ^ k).map Complex.ofReal).mulVec u = (μ ^ k) • u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul : (sawinMat n r hn (by omega) ^ k * sawinMat n r hn (by omega)).map Complex.ofReal =
          (sawinMat n r hn (by omega) ^ k).map Complex.ofReal *
          (sawinMat n r hn (by omega)).map Complex.ofReal :=
        Matrix.map_mul (f := Complex.ofRealHom)
      rw [pow_succ, hmul, ← Matrix.mulVec_mulVec, hAu,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hbound_k : ∀ k : ℕ, 1 ≤ k →
      (r : ℝ) ^ k * ‖μ‖ ^ k ≤ (∑ y : Fin n, ‖u y‖) / ‖u x0‖ := by
    intro k hk
    have h1 := congrFun (hpow k) x0
    have hsub : ((sawinMat n r hn (by omega) ^ k).map Complex.ofReal).mulVec u x0 =
        ∑ y : Fin n, (((sawinMat n r hn (by omega) ^ k) x0 y - 1 / (n : ℝ) : ℝ) : ℂ) * u y := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sub, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_u, mul_zero, sub_zero]
    have hdiff : ∀ y : Fin n,
        |(sawinMat n r hn (by omega) ^ k) x0 y - 1 / (n : ℝ)| ≤ 1 / ((r : ℝ) ^ k) := by
      intro y
      rw [sawinMat_pow_apply hn (by omega) k hk]
      have hb := card_mod_filter_bounds (a := r ^ k * x0.val) (M := r ^ k) hn y.isLt
      have hdiv_mod : ((r ^ k / n : ℕ) : ℝ) * (n : ℝ) + ((r ^ k % n : ℕ) : ℝ) = (r : ℝ) ^ k := by
        exact_mod_cast (show r ^ k / n * n + r ^ k % n = r ^ k by
          have := Nat.div_add_mod (r ^ k) n; linarith)
      have hrem_lt : ((r ^ k % n : ℕ) : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.mod_lt (r ^ k) (by omega)
      have hrem_nonneg : (0 : ℝ) ≤ ((r ^ k % n : ℕ) : ℝ) := Nat.cast_nonneg _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
      have hcard_lo : ((r ^ k / n : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun t : Fin (r ^ k) =>
            (r ^ k * x0.val + t.val) % n = y.val)).card : ℝ) := by exact_mod_cast hb.1
      have hcard_hi :
          ((Finset.univ.filter (fun t : Fin (r ^ k) =>
            (r ^ k * x0.val + t.val) % n = y.val)).card : ℝ) ≤
          ((r ^ k / n : ℕ) : ℝ) + 1 := by exact_mod_cast hb.2
      have hq_eq : (1 : ℝ) / (n : ℝ) =
          (((r ^ k / n : ℕ) : ℝ) + ((r ^ k % n : ℕ) : ℝ) / (n : ℝ)) / ((r : ℝ) ^ k) := by
        field_simp [hn_pos.ne', hrk_pos.ne']
        linarith
      rw [hq_eq, ← sub_div, abs_le]
      have hrem_le : ((r ^ k % n : ℕ) : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hrem_lt.le
      have hrem_ge : (0 : ℝ) ≤ ((r ^ k % n : ℕ) : ℝ) / (n : ℝ) := div_nonneg hrem_nonneg hn_pos.le
      constructor
      · rw [show -(1 / (r : ℝ) ^ k) = (-1) / ((r : ℝ) ^ k) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hrk_pos.le
      · exact div_le_div_of_nonneg_right (by linarith) hrk_pos.le
    have hnorm : ‖μ‖ ^ k * ‖u x0‖ ≤ (1 / ((r : ℝ) ^ k)) * ∑ y : Fin n, ‖u y‖ := by
      calc ‖μ‖ ^ k * ‖u x0‖
          = ‖(μ ^ k) * u x0‖ := by rw [norm_mul, norm_pow]
        _ = ‖((sawinMat n r hn (by omega) ^ k).map Complex.ofReal).mulVec u x0‖ := by
            rw [h1]; rfl
        _ = ‖∑ y : Fin n,
              (((sawinMat n r hn (by omega) ^ k) x0 y - 1 / (n : ℝ) : ℝ) : ℂ) * u y‖ := by
            rw [hsub]
        _ ≤ ∑ y : Fin n,
              ‖(((sawinMat n r hn (by omega) ^ k) x0 y - 1 / (n : ℝ) : ℝ) : ℂ) * u y‖ :=
            norm_sum_le _ _
        _ = ∑ y : Fin n,
              |(sawinMat n r hn (by omega) ^ k) x0 y - 1 / (n : ℝ)| * ‖u y‖ := by
            refine Finset.sum_congr rfl fun y _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ y : Fin n, (1 / ((r : ℝ) ^ k)) * ‖u y‖ :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdiff y) (norm_nonneg _)
        _ = (1 / ((r : ℝ) ^ k)) * ∑ y : Fin n, ‖u y‖ := by rw [← Finset.mul_sum]
    have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
    rw [le_div_iff₀ hx0_pos]
    calc (r : ℝ) ^ k * ‖μ‖ ^ k * ‖u x0‖
        = (r : ℝ) ^ k * (‖μ‖ ^ k * ‖u x0‖) := by ring
      _ ≤ (r : ℝ) ^ k * ((1 / ((r : ℝ) ^ k)) * ∑ y : Fin n, ‖u y‖) :=
          mul_le_mul_of_nonneg_left hnorm hrk_pos.le
      _ = ∑ y : Fin n, ‖u y‖ := by field_simp [hrk_pos.ne']
  by_contra hgt
  push Not at hgt
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrmu : 1 < (r : ℝ) * ‖μ‖ := by
    have := mul_lt_mul_of_pos_left hgt hr_pos
    rwa [mul_one_div_cancel hr_pos.ne'] at this
  set C := (∑ y : Fin n, ‖u y‖) / ‖u x0‖
  have hd : 0 < (r : ℝ) * ‖μ‖ - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ((r : ℝ) * ‖μ‖ - 1))
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hge1 : (-2 : ℝ) ≤ (r : ℝ) * ‖μ‖ - 1 := by linarith
  have hbern : 1 + ((k + 1 : ℕ) : ℝ) * ((r : ℝ) * ‖μ‖ - 1) ≤ ((r : ℝ) * ‖μ‖) ^ (k + 1) := by
    have h1 := one_add_mul_le_pow hge1 (k + 1)
    rwa [add_sub_cancel] at h1
  have hmul_pow : ((r : ℝ) * ‖μ‖) ^ (k + 1) = (r : ℝ) ^ (k + 1) * ‖μ‖ ^ (k + 1) := mul_pow _ _ _
  have hle := hbound_k (k + 1) hk1
  have hC_lt : C < ((k + 1 : ℕ) : ℝ) * ((r : ℝ) * ‖μ‖ - 1) := by
    have h1 : C < (k : ℝ) * ((r : ℝ) * ‖μ‖ - 1) := (div_lt_iff₀ hd).mp hk
    push_cast
    nlinarith
  linarith

private lemma sawinMat_spectralRadius_eq_zero {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hdvd : ∃ k : ℕ, 0 < k ∧ n ∣ r ^ k) :
    spectralRadiusQuot (sawinMat n r hn (by omega)) = 0 := by
  obtain ⟨k, hk, hndvd⟩ := hdvd
  have hds :
      (∀ i j, 0 ≤ sawinMat n r hn (by omega) i j) ∧
      (∀ i, ∑ j, sawinMat n r hn (by omega) i j = 1) ∧
      (∀ j, ∑ i, sawinMat n r hn (by omega) i j = 1) :=
    isConvexPermComb_doublyStochastic
      (isUnifPermAvg_isConvexPermComb (by omega) ⟨sawinPerm n r hn (by omega), rfl⟩)
  apply le_antisymm _ (spectralRadiusQuot_nonneg hds.1 hds.2.1 hds.2.2)
  refine spectralRadiusQuot_le_of_forall le_rfl ?_
  intro μ hμ
  rw [isQuotEigenvalue_iff_zero_sum hn hds.2.1 hds.2.2] at hμ
  obtain ⟨u, hu_ne, hsum_u, hAu⟩ := hμ
  have hpow : ((sawinMat n r hn (by omega) ^ k).map Complex.ofReal).mulVec u = (μ ^ k) • u := by
    have hgen : ∀ t : ℕ,
        ((sawinMat n r hn (by omega) ^ t).map Complex.ofReal).mulVec u = (μ ^ t) • u := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hmul : (sawinMat n r hn (by omega) ^ t * sawinMat n r hn (by omega)).map Complex.ofReal =
            (sawinMat n r hn (by omega) ^ t).map Complex.ofReal *
            (sawinMat n r hn (by omega)).map Complex.ofReal :=
          Matrix.map_mul (f := Complex.ofRealHom)
        rw [pow_succ, hmul, ← Matrix.mulVec_mulVec, hAu,
          Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    exact hgen k
  have hconst : ∀ x y : Fin n, (sawinMat n r hn (by omega) ^ k) x y = 1 / (n : ℝ) := by
    intro x y
    rw [sawinMat_pow_apply hn (by omega) k hk, card_mod_filter_dvd hn y.isLt hndvd]
    have hmul : ((r ^ k / n : ℕ) : ℝ) * (n : ℝ) = (r : ℝ) ^ k := by
      exact_mod_cast (Nat.div_mul_cancel hndvd)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
    field_simp [hn_pos.ne', hrk_pos.ne']
    linarith
  have hzero : (μ ^ k) • u = 0 := by
    rw [← hpow]
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hconst, ← Finset.mul_sum, hsum_u,
      mul_zero, Pi.zero_apply]
  have hμk0 : μ ^ k = 0 := by
    by_contra hne
    apply hu_ne
    have := congrArg ((μ ^ k)⁻¹ • ·) hzero
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  have hμ0 : μ = 0 := eq_zero_of_pow_eq_zero hμk0
  simp [hμ0]

private lemma part2 :
    ∀ (n r : ℕ), 1 ≤ n → 2 ≤ r →
      (∃ A : Matrix (Fin n) (Fin n) ℝ,
        IsPrimitive A ∧ IsUnifPermAvg r A ∧
        spectralRadiusQuot A ≤ 1 / (r : ℝ) ∧
        ((∃ k : ℕ, 0 < k ∧ n ∣ r ^ k) → spectralRadiusQuot A = 0)) ∧
      gamma n r ≤ gammaUnif n r ∧ gammaUnif n r ≤ 1 / (r : ℝ) := by
  intro n r hn hr
  have hr1 : 1 ≤ r := by omega
  let A := sawinMat n r hn hr1
  have hprim : IsPrimitive A := sawinMat_isPrimitive hn hr
  have hunif : IsUnifPermAvg r A := ⟨sawinPerm n r hn hr1, rfl⟩
  have hle : spectralRadiusQuot A ≤ 1 / (r : ℝ) := sawinMat_spectralRadius_le hn hr
  have hzero : (∃ k : ℕ, 0 < k ∧ n ∣ r ^ k) → spectralRadiusQuot A = 0 :=
    sawinMat_spectralRadius_eq_zero hn hr
  refine ⟨⟨A, hprim, hunif, hle, hzero⟩, ?_, ?_⟩
  · refine csInf_le_csInf (gamma_bddBelow n r) ⟨spectralRadiusQuot A, A, hprim, hunif, rfl⟩ ?_
    rintro x ⟨B, hBp, hBu, rfl⟩
    exact ⟨B, hBp, isUnifPermAvg_isConvexPermComb hr1 hBu, rfl⟩
  · exact (csInf_le (gammaUnif_bddBelow n r hr1) ⟨A, hprim, hunif, rfl⟩).trans hle

/-! ## Section 4 - Exact characterization of `gammaUnif` (Conjunct 3) -/

private lemma monic_factor_X_pow (Q : Polynomial ℤ) (hQ : Q.Monic) :
    ∃ (d : ℕ) (R : Polynomial ℤ), R.Monic ∧ R.coeff 0 ≠ 0 ∧ Q = X ^ d * R := by
  suffices h : ∀ (deg : ℕ) (P : Polynomial ℤ), P.natDegree ≤ deg → P.Monic →
      ∃ (d : ℕ) (R : Polynomial ℤ), R.Monic ∧ R.coeff 0 ≠ 0 ∧ P = X ^ d * R from
    h Q.natDegree Q le_rfl hQ
  intro deg
  induction deg with
  | zero =>
    intro P hdeg hP
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP (Nat.le_zero.mp hdeg)
    exact ⟨0, 1, Polynomial.monic_one, by simp, by simp [hP1]⟩
  | succ deg ih =>
    intro P hdeg hP
    by_cases hc0 : P.coeff 0 = 0
    · have hdvd : X ∣ P := Polynomial.X_dvd_iff.mpr hc0
      obtain ⟨P1, hP1_eq⟩ := hdvd
      have hP1_monic : P1.Monic :=
        Polynomial.Monic.of_mul_monic_left Polynomial.monic_X (hP1_eq ▸ hP)
      have hP1_deg : P1.natDegree ≤ deg := by
        have h1 : P.natDegree = 1 + P1.natDegree := by
          rw [hP1_eq, Polynomial.natDegree_X_mul hP1_monic.ne_zero]
          ring
        omega
      obtain ⟨d, R, hRm, hRc, hP1_fac⟩ := ih P1 hP1_deg hP1_monic
      exact ⟨d + 1, R, hRm, hRc, by rw [hP1_eq, hP1_fac, pow_succ', mul_assoc]⟩
    · exact ⟨0, P, hP, hc0, by simp⟩

private lemma norm_multiset_prod_C (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun z => ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma unifPermAvg_dichotomy {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnifPermAvg r A) :
    (spectralRadiusQuot A = 0 ∧ n ∣ r ^ n) ∨ 1 / (r : ℝ) ≤ spectralRadiusQuot A := by
  have hds := isConvexPermComb_doublyStochastic (isUnifPermAvg_isConvexPermComb hr hA)
  obtain ⟨σ, rfl⟩ := hA
  rcases n with _ | m
  · omega
  · rcases m with _ | m'
    · left
      refine ⟨?_, one_dvd _⟩
      apply le_antisymm _ (spectralRadiusQuot_nonneg hds.1 hds.2.1 hds.2.2)
      refine spectralRadiusQuot_le_of_forall le_rfl ?_
      intro μ ⟨v, hvnc, _⟩
      exfalso
      exact hvnc (v 0) (funext fun i => by fin_cases i; rfl)
    · let B : Matrix (Fin (m' + 1 + 1)) (Fin (m' + 1 + 1)) ℤ := ∑ i : Fin r, (σ i).permMatrix ℤ
      have hBrow : ∀ i, ∑ j, B i j = (r : ℤ) := by
        intro i
        simp only [B, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp_rw [permMatrix_row_sum]
        simp
      have hBcol : ∀ j, ∑ i, B i j = (r : ℤ) := by
        intro j
        simp only [B, Matrix.sum_apply]
        rw [Finset.sum_comm]
        simp_rw [permMatrix_col_sum]
        simp
      let MB : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := redMat B
      let Q : Polynomial ℤ := MB.charpoly
      have hA_eq : ∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) • (σ i).permMatrix ℝ =
          ((1 : ℝ) / (r : ℝ)) • B.map (Int.castRingHom ℝ) := by
        ext x y
        simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          Int.coe_castRingHom, Int.cast_sum, permMatrix_apply_eq]
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      have hred_eq : ((redMat (∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) • (σ i).permMatrix ℝ)).map
          Complex.ofReal) =
          ((1 : ℂ) / (r : ℂ)) • (MB.map (Int.castRingHom ℂ)) := by
        rw [hA_eq, redMat_smul]
        ext i j
        simp [MB, redMat, smul_eq_mul]
      have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heig_iff : ∀ μ : ℂ,
          IsQuotEigenvalue (∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) • (σ i).permMatrix ℝ) μ ↔
          Polynomial.IsRoot (Q.map (Int.castRingHom ℂ)) ((r : ℂ) * μ) := by
        intro μ
        rw [isQuotEigenvalue_iff_redMat_mulVec hds.2.1, hred_eq,
          ← Matrix.charpoly_map MB (Int.castRingHom ℂ), Polynomial.IsRoot, Matrix.eval_charpoly,
          ← Matrix.exists_mulVec_eq_zero_iff]
        have hdiag : ∀ w : Fin (m' + 1) → ℂ,
            (Matrix.scalar (Fin (m' + 1)) ((r : ℂ) * μ)).mulVec w = ((r : ℂ) * μ) • w := fun w => by
          ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        constructor
        · rintro ⟨w, hw_ne, hw⟩
          refine ⟨w, hw_ne, ?_⟩
          rw [Matrix.sub_mulVec, hdiag]
          have h1 : (r : ℂ) • (((1 : ℂ) / (r : ℂ)) • (MB.map (Int.castRingHom ℂ))).mulVec w =
              (r : ℂ) • (μ • w) := congrArg ((r : ℂ) • ·) hw
          rw [Matrix.smul_mulVec, smul_smul, smul_smul, mul_one_div_cancel hrC, one_smul] at h1
          rw [h1, sub_self]
        · rintro ⟨w, hw_ne, hw⟩
          refine ⟨w, hw_ne, ?_⟩
          rw [Matrix.sub_mulVec, hdiag, sub_eq_zero] at hw
          rw [Matrix.smul_mulVec, ← hw, smul_smul, one_div, inv_mul_cancel_left₀ hrC]
      by_cases hnz : ∃ α : ℂ, Polynomial.IsRoot (Q.map (Int.castRingHom ℂ)) α ∧ α ≠ 0
      · right
        obtain ⟨α, hα_root, hα_ne⟩ := hnz
        have hQ_monic : Q.Monic := Matrix.charpoly_monic MB
        obtain ⟨d, R, hR_monic, hR_coeff0, hQR⟩ := monic_factor_X_pow Q hQ_monic
        set RC : Polynomial ℂ := R.map (Int.castRingHom ℂ)
        have hRC_monic : RC.Monic := hR_monic.map (Int.castRingHom ℂ)
        have hRC_splits : RC.Splits := IsAlgClosed.splits RC
        have hRC_prod : (RC.roots.map fun β => X - C β).prod = RC :=
          Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hRC_monic
            (Polynomial.splits_iff_card_roots.mp hRC_splits)
        have hα_R : RC.IsRoot α := by
          have hmap : Q.map (Int.castRingHom ℂ) = X ^ d * RC := by
            rw [hQR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
          rw [hmap, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X] at hα_root
          exact (mul_eq_zero.mp hα_root).resolve_left (pow_ne_zero d hα_ne)
        have hroots_ne : RC.roots ≠ 0 := by
          intro h0
          have hmem : α ∈ RC.roots := (Polynomial.mem_roots hRC_monic.ne_zero).mpr hα_R
          rw [h0] at hmem
          exact Multiset.notMem_zero α hmem
        have hprod_norm : (1 : ℝ) ≤ (RC.roots.map fun β => ‖β‖).prod := by
          have heval0 : RC.eval 0 = (R.coeff 0 : ℂ) := by
            simp [RC, ← Polynomial.coeff_zero_eq_eval_zero]
          have hprod0 : (RC.roots.map fun β => -β).prod = RC.eval 0 := by
            have := congrArg (Polynomial.eval 0) hRC_prod
            simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using this
          have hnorm_eq : (RC.roots.map fun β => ‖β‖).prod = ‖(R.coeff 0 : ℂ)‖ := by
            rw [← heval0, ← hprod0, norm_multiset_prod_C, Multiset.map_map]
            congr 1
            exact Multiset.map_congr rfl fun β _ => by simp
          rw [hnorm_eq, Complex.norm_intCast]
          have h1 : (1 : ℤ) ≤ |R.coeff 0| := Int.one_le_abs hR_coeff0
          exact_mod_cast h1
        have hex_ge : ∃ β ∈ RC.roots, (1 : ℝ) ≤ ‖β‖ := by
          by_contra hall
          push Not at hall
          have hlt : (RC.roots.map fun β => ‖β‖).prod < 1 := by
            have hlt_aux : ∀ s : Multiset ℂ, s ≠ 0 → (∀ β ∈ s, ‖β‖ < 1) →
                (s.map fun β => ‖β‖).prod < 1 := by
              intro s
              induction s using Multiset.induction_on with
              | empty => intro h; exact False.elim (h rfl)
              | cons a s ih =>
                intro _ ha
                rw [Multiset.map_cons, Multiset.prod_cons]
                have ha1 : ‖a‖ < 1 := ha a (Multiset.mem_cons_self a s)
                by_cases hs : s = 0
                · simpa [hs] using ha1
                · have hs1 : (s.map fun β => ‖β‖).prod < 1 :=
                    ih hs fun β hβ => ha β (Multiset.mem_cons_of_mem hβ)
                  have hs0 : 0 ≤ (s.map fun β => ‖β‖).prod :=
                    Multiset.prod_nonneg fun x hx => by
                      obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hx
                      exact norm_nonneg β
                  nlinarith [norm_nonneg a]
            exact hlt_aux RC.roots hroots_ne hall
          linarith
        obtain ⟨β, hβ_mem, hβ_norm⟩ := hex_ge
        have hβ_Q : (Q.map (Int.castRingHom ℂ)).IsRoot β := by
          have hβ_R : RC.IsRoot β := (Polynomial.mem_roots hRC_monic.ne_zero).mp hβ_mem
          have hmap : Q.map (Int.castRingHom ℂ) = X ^ d * RC := by
            rw [hQR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
          rw [hmap, Polynomial.IsRoot, Polynomial.eval_mul, hβ_R, mul_zero]
        have hμ_eig :
            IsQuotEigenvalue (∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) • (σ i).permMatrix ℝ)
              (β / (r : ℂ)) := by
          rw [heig_iff, mul_div_cancel₀ β hrC]
          exact hβ_Q
        have hle := le_spectralRadiusQuot hds.1 hds.2.1 hds.2.2 hμ_eig
        have hnorm_div : ‖β / (r : ℂ)‖ = ‖β‖ / (r : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
        rw [hnorm_div] at hle
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        exact (div_le_div_of_nonneg_right hβ_norm hr_pos.le).trans hle
      · left
        push Not at hnz
        have hsr0 :
            spectralRadiusQuot (∑ i : Fin r, ((1 : ℝ) / (r : ℝ)) • (σ i).permMatrix ℝ) = 0 := by
          apply le_antisymm _ (spectralRadiusQuot_nonneg hds.1 hds.2.1 hds.2.2)
          refine spectralRadiusQuot_le_of_forall le_rfl ?_
          intro μ hμ
          have hroot := (heig_iff μ).mp hμ
          have hrm0 : (r : ℂ) * μ = 0 := hnz ((r : ℂ) * μ) hroot
          have hμ0 : μ = 0 := (mul_eq_zero.mp hrm0).resolve_left hrC
          simp [hμ0]
        refine ⟨hsr0, ?_⟩
        set QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
        have hQ_monic : Q.Monic := Matrix.charpoly_monic MB
        have hQC_monic : QC.Monic := hQ_monic.map (Int.castRingHom ℂ)
        have hQC_deg : QC.natDegree = m' + 1 := by
          rw [Polynomial.Monic.natDegree_map hQ_monic, Matrix.charpoly_natDegree_eq_dim]
          simp
        have hQC_splits : QC.Splits := IsAlgClosed.splits QC
        have hQC_prod : (QC.roots.map fun β => X - C β).prod = QC :=
          Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQC_monic
            (Polynomial.splits_iff_card_roots.mp hQC_splits)
        have hroots_zero : ∀ β ∈ QC.roots, β = 0 := fun β hβ =>
          hnz β ((Polynomial.mem_roots hQC_monic.ne_zero).mp hβ)
        have hQC_eq : QC = X ^ (m' + 1) := by
          rw [← hQC_prod]
          have hmap_eq : QC.roots.map (fun β => X - C β) = Multiset.replicate QC.roots.card X := by
            rw [Multiset.eq_replicate]
            refine ⟨by simp, fun p hp => ?_⟩
            obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hp
            rw [hroots_zero β hβ, map_zero, sub_zero]
          rw [hmap_eq, Multiset.prod_replicate,
            Polynomial.splits_iff_card_roots.mp hQC_splits, hQC_deg]
        have hQ_eq : Q = X ^ (m' + 1) := by
          apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
          simpa [QC] using hQC_eq
        have hMB_pow : MB ^ (m' + 1) = 0 := by
          have hch := Matrix.aeval_self_charpoly MB
          change Polynomial.aeval MB Q = 0 at hch
          rw [hQ_eq, map_pow, Polynomial.aeval_X] at hch
          exact hch
        have hred_Bm : redMat (B ^ (m' + 1)) = 0 := by
          rw [redMat_pow hBrow (m' + 1)]
          exact hMB_pow
        have hrow_eq_succ : ∀ (i j : Fin (m' + 1)),
            (B ^ (m' + 1)) i.succ j.succ = (B ^ (m' + 1)) 0 j.succ := by
          intro i j
          have hij := congrFun (congrFun hred_Bm i) j
          simp only [redMat, Matrix.of_apply, Matrix.zero_apply, sub_eq_zero] at hij
          exact hij
        have hrow_eq_zero : ∀ (i : Fin (m' + 1)),
            (B ^ (m' + 1)) i.succ 0 = (B ^ (m' + 1)) 0 0 := by
          intro i
          have h1 := row_sum_pow hBrow (m' + 1) i.succ
          have h2 := row_sum_pow hBrow (m' + 1) 0
          rw [Fin.sum_univ_succ] at h1 h2
          have hsum_eq : ∑ j : Fin (m' + 1), (B ^ (m' + 1)) i.succ j.succ =
              ∑ j : Fin (m' + 1), (B ^ (m' + 1)) 0 j.succ :=
            Finset.sum_congr rfl fun j _ => hrow_eq_succ i j
          linarith
        have hcol0_const : ∀ i : Fin (m' + 1 + 1),
            (B ^ (m' + 1)) i 0 = (B ^ (m' + 1)) 0 0 := by
          intro i
          refine Fin.cases rfl (fun j => hrow_eq_zero j) i
        have hcol_sum := col_sum_pow hBcol (m' + 1) 0
        have hdiv_int : ((m' + 1 + 1 : ℕ) : ℤ) * (B ^ (m' + 1)) 0 0 =
            ((r ^ (m' + 1) : ℕ) : ℤ) := by
          have hsum : ∑ i : Fin (m' + 1 + 1), (B ^ (m' + 1)) i 0 =
              ((m' + 1 + 1 : ℕ) : ℤ) * (B ^ (m' + 1)) 0 0 := by
            simp [hcol0_const]
          rw [← hsum, hcol_sum]
          push_cast
          rfl
        have hdvd_Z : ((m' + 1 + 1 : ℕ) : ℤ) ∣ ((r ^ (m' + 1) : ℕ) : ℤ) :=
          ⟨(B ^ (m' + 1)) 0 0, hdiv_int.symm⟩
        have hdvd_m : (m' + 1 + 1) ∣ r ^ (m' + 1) := Int.ofNat_dvd.mp hdvd_Z
        exact dvd_trans hdvd_m (pow_dvd_pow r (Nat.le_succ (m' + 1)))

private lemma part3 :
    (∀ (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → 1 ≤ r → IsUnifPermAvg r A →
      (spectralRadiusQuot A = 0 ∧ n ∣ r ^ n) ∨ 1 / (r : ℝ) ≤ spectralRadiusQuot A) ∧
    (∀ (n r : ℕ), 1 ≤ n → 2 ≤ r →
      ((∃ k : ℕ, 0 < k ∧ n ∣ r ^ k) → gammaUnif n r = 0) ∧
      ((∀ k : ℕ, 0 < k → ¬ (n ∣ r ^ k)) → gammaUnif n r = 1 / (r : ℝ))) := by
  refine ⟨fun n r A hn hr hA => unifPermAvg_dichotomy hn hr hA, fun n r hn hr => ?_⟩
  have hr1 : 1 ≤ r := by omega
  obtain ⟨⟨A, hprim, hunif, hle, hzero⟩, _, hgu_le⟩ := part2 n r hn hr
  have hne : {x : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive B ∧ IsUnifPermAvg r B ∧ spectralRadiusQuot B = x}.Nonempty :=
    ⟨spectralRadiusQuot A, A, hprim, hunif, rfl⟩
  constructor
  · intro hdvd
    apply le_antisymm
    · calc gammaUnif n r ≤ spectralRadiusQuot A :=
            csInf_le (gammaUnif_bddBelow n r hr1) ⟨A, hprim, hunif, rfl⟩
        _ = 0 := hzero hdvd
    · refine le_csInf hne ?_
      rintro x ⟨B, _, hBu, rfl⟩
      obtain ⟨h0, hrow, hcol⟩ :=
        isConvexPermComb_doublyStochastic (isUnifPermAvg_isConvexPermComb hr1 hBu)
      exact spectralRadiusQuot_nonneg h0 hrow hcol
  · intro hndvd
    apply le_antisymm hgu_le
    refine le_csInf hne ?_
    rintro x ⟨B, _, hBu, rfl⟩
    rcases unifPermAvg_dichotomy hn hr1 hBu with ⟨_, hdvd⟩ | hge
    · exact False.elim (hndvd n (by omega) hdvd)
    · exact hge

/-! ## Section 5 - General non-uniform convex combinations (Conjunct 4) -/

private lemma charpoly_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  have heval : ∀ z : ℂ, M.charpoly.eval z =
      (X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0)).eval z := by
    intro z
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, eval_add, eval_sub, eval_pow, eval_X,
      eval_mul, eval_C]
    ring
  exact Polynomial.funext heval

private lemma quad_root_norm_ge {b c r : ℝ}
    (h : r ^ 2 ≤ |c| ∨ r ^ 2 - |b| * r + c ≤ 0 ∨ (r ≤ 1 ∧ 1 - b + c = 0)) :
    ∃ μ : ℂ,
      (X ^ 2 - C (b : ℂ) * X + C (c : ℂ)).IsRoot μ ∧ r ≤ ‖μ‖ := by
  let p : Polynomial ℂ := X ^ 2 - C (b : ℂ) * X + C (c : ℂ)
  have hp_monic : p.Monic := by
    have hdeg1 : (C (b : ℂ) * X).natDegree ≤ 1 := by
      calc (C (b : ℂ) * X).natDegree ≤ (C (b : ℂ)).natDegree + X.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    have hsub : (X ^ 2 - C (b : ℂ) * X).Monic := by
      refine (Polynomial.monic_X_pow 2).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      calc (C (b : ℂ) * X).degree ≤ ((C (b : ℂ) * X).natDegree : WithBot ℕ) :=
            Polynomial.degree_le_natDegree
        _ ≤ (1 : ℕ) := by exact_mod_cast hdeg1
        _ < (2 : ℕ) := by norm_cast
    refine hsub.add_of_left ?_
    have hdeg_sub : (X ^ 2 - C (b : ℂ) * X).degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 2
      · rw [Polynomial.degree_X_pow]
        calc (C (b : ℂ) * X).degree ≤ ((C (b : ℂ) * X).natDegree : WithBot ℕ) :=
              Polynomial.degree_le_natDegree
          _ ≤ (1 : ℕ) := by exact_mod_cast hdeg1
          _ < (2 : ℕ) := by norm_cast
    rw [hdeg_sub]
    calc (C (c : ℂ)).degree ≤ 0 := Polynomial.degree_C_le
      _ < 2 := by norm_cast
  have hp_deg : p.natDegree = 2 := by
    have h1 : (C (b : ℂ) * X - C (c : ℂ)).degree < (X ^ 2 : Polynomial ℂ).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · calc (C (b : ℂ) * X).degree ≤ (C (b : ℂ)).degree + X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_cast
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
    have hp_eq : p = X ^ 2 - (C (b : ℂ) * X - C (c : ℂ)) := by ring
    have hdeg_p : p.degree = (2 : ℕ) := by
      rw [hp_eq, Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_p
  rcases h with hc_ge | hquad_le | ⟨hr1, hroot1⟩
  · have hsplits : p.Splits := IsAlgClosed.splits p
    have hprod : (p.roots.map fun α => X - C α).prod = p :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic
        (Polynomial.splits_iff_card_roots.mp hsplits)
    have hcard2 : p.roots.card = 2 := by
      rw [Polynomial.splits_iff_card_roots.mp hsplits, hp_deg]
    obtain ⟨α1, α2, hroots⟩ := Multiset.card_eq_two.mp hcard2
    have hmul : α1 * α2 = (c : ℂ) := by
      have h0 := congrArg (Polynomial.eval 0) hprod
      rw [hroots] at h0
      simp [p] at h0
      exact h0
    have hnorm_mul : ‖α1‖ * ‖α2‖ = |c| := by
      rw [← norm_mul, hmul, Complex.norm_real, Real.norm_eq_abs]
    have hroot1 : p.IsRoot α1 :=
      (Polynomial.mem_roots hp_monic.ne_zero).mp (by rw [hroots]; simp)
    have hroot2 : p.IsRoot α2 :=
      (Polynomial.mem_roots hp_monic.ne_zero).mp (by rw [hroots]; simp)
    by_cases h1 : r ≤ ‖α1‖
    · exact ⟨α1, hroot1, h1⟩
    · refine ⟨α2, hroot2, ?_⟩
      push Not at h1
      by_contra h2
      push Not at h2
      have : ‖α1‖ * ‖α2‖ < r * r :=
        mul_lt_mul'' h1 h2 (norm_nonneg α1) (norm_nonneg α2)
      nlinarith
  · have hdisc : 0 ≤ b ^ 2 - 4 * c := by
      have h1 : (r - |b| / 2) ^ 2 = r ^ 2 - |b| * r + b ^ 2 / 4 := by
        have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
        nlinarith
      nlinarith [sq_nonneg (r - |b| / 2)]
    let s : ℝ := if 0 ≤ b then (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
      else (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
    have hs_root : s ^ 2 - b * s + c = 0 := by
      simp only [s]
      split_ifs <;> nlinarith
    have hs_ge : r ≤ |s| := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_nonneg _
      simp only [s]
      split_ifs with hb
      · have habs_b : |b| = b := abs_of_nonneg hb
        rw [habs_b] at hquad_le
        have hpos : 0 ≤ (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 := by linarith
        rw [abs_of_nonneg hpos]
        by_cases h2r : 2 * r ≤ b
        · linarith
        · have hsq_le : (2 * r - b) ^ 2 ≤ Real.sqrt (b ^ 2 - 4 * c) ^ 2 := by nlinarith
          have hle : 2 * r - b ≤ Real.sqrt (b ^ 2 - 4 * c) := by
            nlinarith [sq_nonneg (2 * r - b - Real.sqrt (b ^ 2 - 4 * c))]
          linarith
      · have hb' : b < 0 := lt_of_not_ge hb
        have habs_b : |b| = -b := abs_of_neg hb'
        rw [habs_b] at hquad_le
        have hneg : (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        by_cases h2r : 2 * r ≤ -b
        · linarith
        · have hsq_le : (2 * r + b) ^ 2 ≤ Real.sqrt (b ^ 2 - 4 * c) ^ 2 := by nlinarith
          have hle : 2 * r + b ≤ Real.sqrt (b ^ 2 - 4 * c) := by
            nlinarith [sq_nonneg (2 * r + b - Real.sqrt (b ^ 2 - 4 * c))]
          linarith
    refine ⟨(s : ℂ), ?_, ?_⟩
    · simp only [Polynomial.IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      exact_mod_cast hs_root
    · rwa [Complex.norm_real, Real.norm_eq_abs]
  · refine ⟨1, ?_, by simpa using hr1⟩
    simp only [Polynomial.IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_pow,
      mul_one]
    exact_mod_cast hroot1

private lemma fin3_perm_eval_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
    (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
    (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize ha : σ 0 = a at h01 h02
  generalize hb : σ 1 = b at h01 h12
  generalize hc : σ 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma fin3_perm_pair_bound (σ0 σ1 : Equiv.Perm (Fin 3)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      t • σ0.permMatrix ℝ + (1 - t) • σ1.permMatrix ℝ
    2 - Real.sqrt 3 ≤ spectralRadiusQuot A := by
  intro A
  have hconv : IsConvexPermComb 2 A := by
    refine ⟨![t, 1 - t], ![σ0, σ1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [ht0, sub_nonneg.mpr ht1]
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two, A]
  have hds := isConvexPermComb_doublyStochastic hconv
  set r := 2 - Real.sqrt 3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr_nonneg : 0 ≤ r := by nlinarith
  have hr_sq : r ^ 2 = 7 - 4 * Real.sqrt 3 := by nlinarith
  set M : Matrix (Fin 2) (Fin 2) ℝ := redMat A
  set b : ℝ := M 0 0 + M 1 1
  set c : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  have hquad : r ^ 2 ≤ |c| ∨ r ^ 2 - |b| * r + c ≤ 0 ∨ (r ≤ 1 ∧ 1 - b + c = 0) := by
    have hcases :
        ((c = 1 ∨ c = -1) ∨
        (c = 1 - 3 * t * (1 - t) ∨ c = -(1 - 3 * t * (1 - t))) ∨
        (1 - b + c = 0) ∨
        (b = t - 1 ∧ c = 1 - 2 * t) ∨
        (b = -t ∧ c = 2 * t - 1)) := by
      have hM_def : ∀ i j : Fin 2,
          M i j = (t * ((if j.succ = σ0 i.succ then (1 : ℝ) else 0) -
              (if j.succ = σ0 0 then (1 : ℝ) else 0))) +
            ((1 - t) * ((if j.succ = σ1 i.succ then (1 : ℝ) else 0) -
              (if j.succ = σ1 0 then (1 : ℝ) else 0))) := by
        intro i j
        simp only [M, redMat, Matrix.of_apply, A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          permMatrix_apply_eq]
        ring
      have hb_eq : b = M 0 0 + M 1 1 := rfl
      have hc_eq : c = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl
      rw [hb_eq, hc_eq]
      simp only [hM_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rcases fin3_perm_eval_cases σ0 with
        ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩ |
        ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩ | ⟨h00, h01, h02⟩ <;>
      rcases fin3_perm_eval_cases σ1 with
        ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ |
        ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ <;>
      simp only [h00, h01, h02, h10, h11, h12, Fin.isValue, ↓reduceIte,
        (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)] <;>
      first
        | (left; left; ring1)
        | (left; right; ring1)
        | (right; left; left; ring1)
        | (right; left; right; ring1)
        | (right; right; left; ring1)
        | (right; right; right; left; exact ⟨by ring1, by ring1⟩)
        | (right; right; right; right; exact ⟨by ring1, by ring1⟩)
    rcases hcases with (hc | hc) | (hc | hc) | h1root | ⟨hb, hc⟩ | ⟨hb, hc⟩
    · left; rw [hc, abs_one]; nlinarith
    · left; rw [hc, abs_neg, abs_one]; nlinarith
    · left
      have hpos : 0 ≤ 1 - 3 * t * (1 - t) := by nlinarith [sq_nonneg (t - 1 / 2)]
      rw [hc, abs_of_nonneg hpos]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · left
      have hpos : 0 ≤ 1 - 3 * t * (1 - t) := by nlinarith [sq_nonneg (t - 1 / 2)]
      rw [hc, abs_neg, abs_of_nonneg hpos]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · right; right
      exact ⟨by nlinarith, h1root⟩
    · by_cases htle : t ≤ 2 * Real.sqrt 3 - 3
      · left
        have hpos : 0 ≤ 1 - 2 * t := by nlinarith
        rw [hc, abs_of_nonneg hpos]
        nlinarith
      · right; left
        rw [hb, hc, abs_of_nonpos (by linarith)]
        nlinarith
    · by_cases htle : 1 - t ≤ 2 * Real.sqrt 3 - 3
      · left
        have hpos : 0 ≤ 2 * t - 1 := by nlinarith
        rw [hc, abs_of_nonneg hpos]
        nlinarith
      · right; left
        rw [hb, hc, abs_of_nonpos (by linarith)]
        nlinarith
  obtain ⟨μ, hroot, hnorm⟩ := quad_root_norm_ge hquad
  have hchar : (M.map Complex.ofReal).charpoly =
      X ^ 2 - C (b : ℂ) * X + C (c : ℂ) := by
    rw [charpoly_fin2]
    simp [b, c]
  have hμ : IsQuotEigenvalue A μ := by
    rw [isQuotEigenvalue_iff_charpoly_root hds.2.1, hchar]
    exact hroot
  exact hnorm.trans (le_spectralRadiusQuot hds.1 hds.2.1 hds.2.2 hμ)

private lemma gamma_3_2_attaining :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      IsPrimitive A ∧ IsConvexPermComb 2 A ∧ spectralRadiusQuot A = 2 - Real.sqrt 3 := by
  let t : ℝ := 2 * Real.sqrt 3 - 3
  let σ0 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let A : Matrix (Fin 3) (Fin 3) ℝ := t • σ0.permMatrix ℝ + (1 - t) • σ1.permMatrix ℝ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ht_pos : 0 < t := by dsimp [t]; nlinarith
  have h1t_pos : 0 < 1 - t := by dsimp [t]; nlinarith
  have hconv : IsConvexPermComb 2 A := by
    refine ⟨![t, 1 - t], ![σ0, σ1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [ht_pos.le, h1t_pos.le]
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two, A]
  have hds := isConvexPermComb_doublyStochastic hconv
  have hσ0 : σ0 0 = 0 ∧ σ0 1 = 2 ∧ σ0 2 = 1 := by decide
  have hσ1 : σ1 0 = 1 ∧ σ1 1 = 2 ∧ σ1 2 = 0 := by decide
  have hA_entries :
      A 0 0 = t ∧ A 0 1 = 1 - t ∧ A 0 2 = 0 ∧
      A 1 0 = 0 ∧ A 1 1 = 0 ∧ A 1 2 = 1 ∧
      A 2 0 = 1 - t ∧ A 2 1 = t ∧ A 2 2 = 0 := by
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_eq,
      hσ0.1, hσ0.2.1, hσ0.2.2, hσ1.1, hσ1.2.1, hσ1.2.2, ↓reduceIte,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
      (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hprim : IsPrimitive A := by
    refine ⟨3, by norm_num, fun i j => ?_⟩
    have hpow3 : (A ^ 3) i j =
        ∑ k : Fin 3, (∑ l : Fin 3, A i l * A l k) * A k j := by
      rw [pow_succ, pow_two]
      simp [Matrix.mul_apply]
    rw [hpow3]
    simp only [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [hA_entries] <;>
      positivity
  have hsr : spectralRadiusQuot A = 2 - Real.sqrt 3 := by
    have hred :
        ((redMat A).map Complex.ofReal).charpoly =
          (X + C ((2 - Real.sqrt 3 : ℝ) : ℂ)) ^ 2 := by
      rw [charpoly_fin2]
      have hm00 : (redMat A) 0 0 = t - 1 := by
        simp [redMat, hA_entries]
      have hm01 : (redMat A) 0 1 = 1 := by
        simp [redMat, hA_entries]
      have hm10 : (redMat A) 1 0 = 2 * t - 1 := by
        simp [redMat, hA_entries]; ring
      have hm11 : (redMat A) 1 1 = 0 := by
        simp [redMat, hA_entries]
      have htr : ((redMat A) 0 0 + (redMat A) 1 1 : ℝ) = -(2 * (2 - Real.sqrt 3)) := by
        rw [hm00, hm11]; dsimp [t]; ring
      have hdet : ((redMat A) 0 0 * (redMat A) 1 1 - (redMat A) 0 1 * (redMat A) 1 0 : ℝ) =
          (2 - Real.sqrt 3) ^ 2 := by
        rw [hm00, hm01, hm10, hm11]; dsimp [t]; nlinarith
      apply Polynomial.funext
      intro z
      simp only [Matrix.map_apply, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      have htrC : (((redMat A) 0 0 : ℂ) + ((redMat A) 1 1 : ℂ)) =
          ((-(2 * (2 - Real.sqrt 3)) : ℝ) : ℂ) := by exact_mod_cast htr
      have hdetC : (((redMat A) 0 0 : ℂ) * ((redMat A) 1 1 : ℂ) -
          ((redMat A) 0 1 : ℂ) * ((redMat A) 1 0 : ℂ)) =
          (((2 - Real.sqrt 3) ^ 2 : ℝ) : ℂ) := by exact_mod_cast hdet
      rw [htrC, hdetC]
      push_cast
      ring
    apply le_antisymm
    · refine spectralRadiusQuot_le_of_forall (by nlinarith) ?_
      intro μ hμ
      rw [isQuotEigenvalue_iff_charpoly_root hds.2.1, hred, Polynomial.IsRoot, eval_pow,
        eval_add, eval_X, eval_C] at hμ
      have hμeq : μ = -((2 - Real.sqrt 3 : ℝ) : ℂ) := by
        have h0 : μ + ((2 - Real.sqrt 3 : ℝ) : ℂ) = 0 := eq_zero_of_pow_eq_zero hμ
        linear_combination h0
      rw [hμeq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    · have hμ : IsQuotEigenvalue A (-((2 - Real.sqrt 3 : ℝ) : ℂ)) := by
        rw [isQuotEigenvalue_iff_charpoly_root hds.2.1, hred, Polynomial.IsRoot, eval_pow,
          eval_add, eval_X, eval_C]
        simp
      have hle := le_spectralRadiusQuot hds.1 hds.2.1 hds.2.2 hμ
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at hle
      exact hle
  exact ⟨A, hprim, hconv, hsr⟩

/-! ## Section 6 - Structural inequalities for `gamma` (Conjunct 5) -/

private lemma gamma_mono {n r s : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hrs : r ≤ s) :
    gamma n s ≤ gamma n r := by
  obtain ⟨⟨A, hprim, hunif, _, _⟩, _, _⟩ := part2 n r hn hr
  have hne : {x : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive B ∧ IsConvexPermComb r B ∧ spectralRadiusQuot B = x}.Nonempty :=
    ⟨spectralRadiusQuot A, A, hprim, isUnifPermAvg_isConvexPermComb (by omega) hunif, rfl⟩
  refine csInf_le_csInf (gamma_bddBelow n s) hne ?_
  rintro x ⟨B, hBp, ⟨w, σ, hw, hw1, rfl⟩, rfl⟩
  refine ⟨_, hBp, ?_, rfl⟩
  let w' : Fin s → ℝ := fun i => if h : i.val < r then w ⟨i.val, h⟩ else 0
  let σ' : Fin s → Equiv.Perm (Fin n) := fun i => if h : i.val < r then σ ⟨i.val, h⟩ else 1
  refine ⟨w', σ', ?_, ?_, ?_⟩
  · intro i; simp only [w']; split_ifs with h; exact hw _; exact le_rfl
  · have hsum : ∑ i : Fin s, w' i = ∑ i : Fin r, w i := by
      have hsplit : ∑ i : Fin s, w' i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < r), w' i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [w', hi]
      rw [hsplit]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hrs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi
        have hlt : i.val < r := (Finset.mem_filter.mp hi).2
        simp [w', hlt]
    rw [hsum, hw1]
  · have hsum : ∑ i : Fin s, w' i • (σ' i).permMatrix ℝ =
        ∑ i : Fin r, w i • (σ i).permMatrix ℝ := by
      have hsplit : ∑ i : Fin s, w' i • (σ' i).permMatrix ℝ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < r),
            w' i • (σ' i).permMatrix ℝ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [w', hi]
      rw [hsplit]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hrs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi
        have hlt : i.val < r := (Finset.mem_filter.mp hi).2
        simp [w', σ', hlt]
    exact hsum

private lemma gamma_diag_eq_zero {n : ℕ} (hn : 2 ≤ n) : gamma n n = 0 := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨⟨A, hprim, hunif, _, _⟩, hle, _⟩ := part2 n n hn1 hn
  have hgu0 : gammaUnif n n = 0 := (part3.2 n n hn1 hn).1 ⟨1, by norm_num, by simp⟩
  apply le_antisymm (hle.trans hgu0.le)
  refine le_csInf ⟨spectralRadiusQuot A, A, hprim,
      isUnifPermAvg_isConvexPermComb hn1 hunif, rfl⟩ ?_
  rintro x ⟨B, _, hBc, rfl⟩
  obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hBc
  exact spectralRadiusQuot_nonneg h0 hrow hcol

private lemma isPrimitive_mul_pos {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) (hB0 : ∀ i j, 0 ≤ B i j) (hBcol : ∀ j, ∑ i, B i j = 1) :
    ∀ i j, 0 < (A * B) i j := by
  intro i j
  have hex : ∃ k : Fin n, 0 < B k j := by
    by_contra h
    push Not at h
    have h0 : ∑ k : Fin n, B k j = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (h k) (hB0 k j)
    linarith [hBcol j]
  obtain ⟨k0, hk0⟩ := hex
  simp only [Matrix.mul_apply]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hB0 k j)) ?_
  exact ⟨k0, Finset.mem_univ k0, mul_pos (hA i k0) hk0⟩

private lemma isPrimitive_pow_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ i, A i j = 1) {k : ℕ}
    (hk : ∀ i j, 0 < (A ^ k) i j) (t : ℕ) :
    ∀ i j, 0 < (A ^ (k + t)) i j := by
  induction t with
  | zero => simpa using hk
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ]
    exact isPrimitive_mul_pos ih h0 hcol

private lemma isPrimitive_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ i, A i j = 1)
    (hprim : IsPrimitive A) {k : ℕ} (hk : 1 ≤ k) :
    IsPrimitive (A ^ k) := by
  obtain ⟨m, hm, hAm⟩ := hprim
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul]
  have hle : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
  have heq : k * m = m + (k * m - m) := by omega
  rw [heq]
  exact isPrimitive_pow_ge h0 hcol hAm (k * m - m)

private lemma isConvexPermComb_mul {n r s : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsConvexPermComb r A) (hB : IsConvexPermComb s B) :
    IsConvexPermComb (r * s) (A * B) := by
  obtain ⟨w1, σ1, hw1, hw1_sum, rfl⟩ := hA
  obtain ⟨w2, σ2, hw2, hw2_sum, rfl⟩ := hB
  let e : Fin r × Fin s ≃ Fin (r * s) := finProdFinEquiv
  refine ⟨fun k => w1 (e.symm k).1 * w2 (e.symm k).2,
    fun k => σ2 (e.symm k).2 * σ1 (e.symm k).1, ?_, ?_, ?_⟩
  · intro k; exact mul_nonneg (hw1 _) (hw2 _)
  · rw [Equiv.sum_comp e.symm (fun p : Fin r × Fin s => w1 p.1 * w2 p.2)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw2_sum, mul_one]
    exact hw1_sum
  · rw [Equiv.sum_comp e.symm
      (fun p : Fin r × Fin s => (w1 p.1 * w2 p.2) • (σ2 p.2 * σ1 p.1).permMatrix ℝ)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.permMatrix_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma isConvexPermComb_pow {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsConvexPermComb r A) {k : ℕ} (hk : 1 ≤ k) :
    IsConvexPermComb (r ^ k) (A ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simpa using hA
    · rw [pow_succ, pow_succ]
      exact isConvexPermComb_mul (ih (Nat.succ_pos k)) hA

private lemma gamma_pow_le {n r k : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hk : 1 ≤ k) :
    gamma n (r ^ k) ≤ (gamma n r) ^ k := by
  obtain ⟨⟨A0, hA0p, hA0u, _, _⟩, _, _⟩ := part2 n r hn hr
  have hne_r : {x : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive A ∧ IsConvexPermComb r A ∧ spectralRadiusQuot A = x}.Nonempty :=
    ⟨spectralRadiusQuot A0, A0, hA0p, isUnifPermAvg_isConvexPermComb (by omega) hA0u, rfl⟩
  have hgr_nonneg : 0 ≤ gamma n r := by
    refine le_csInf hne_r ?_
    rintro x ⟨A, _, hAc, rfl⟩
    obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hAc
    exact spectralRadiusQuot_nonneg h0 hrow hcol
  have hgrk_nonneg : 0 ≤ gamma n (r ^ k) := by
    have hrk : 2 ≤ r ^ k := by
      calc 2 ≤ r := hr
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk
    obtain ⟨⟨B0, hB0p, hB0u, _, _⟩, _, _⟩ := part2 n (r ^ k) hn hrk
    refine le_csInf ⟨spectralRadiusQuot B0, B0, hB0p,
        isUnifPermAvg_isConvexPermComb (by omega) hB0u, rfl⟩ ?_
    rintro x ⟨B, _, hBc, rfl⟩
    obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hBc
    exact spectralRadiusQuot_nonneg h0 hrow hcol
  have hroot : (gamma n (r ^ k)) ^ ((1 : ℝ) / (k : ℝ)) ≤ gamma n r := by
    refine le_csInf hne_r ?_
    rintro x ⟨A, hAp, hAc, rfl⟩
    obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hAc
    have hle : gamma n (r ^ k) ≤ (spectralRadiusQuot A) ^ k := by
      rw [← spectralRadiusQuot_pow h0 hrow hcol hk]
      exact csInf_le (gamma_bddBelow n (r ^ k))
        ⟨A ^ k, isPrimitive_pow h0 hcol hAp hk, isConvexPermComb_pow hAc hk, rfl⟩
    have hsr_nonneg := spectralRadiusQuot_nonneg h0 hrow hcol
    have h1 := Real.rpow_le_rpow hgrk_nonneg hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
    have h2 : ((spectralRadiusQuot A) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = spectralRadiusQuot A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsr_nonneg]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      simp [hk0]
    rwa [h2] at h1
  calc gamma n (r ^ k)
      = ((gamma n (r ^ k)) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hgrk_nonneg]
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          simp [hk0]
    _ ≤ (gamma n r) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hgrk_nonneg _) hroot k

/-- Kronecker product reindexed onto `Fin (m * n)`. -/
private def kronFin {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.kroneckerMap (· * ·) A B).reindex finProdFinEquiv finProdFinEquiv

private lemma kronFin_apply {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin (m * n)) :
    kronFin A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  simp [kronFin, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

private lemma kronFin_mul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A1 A2 : Matrix (Fin m) (Fin m) R) (B1 B2 : Matrix (Fin n) (Fin n) R) :
    kronFin (A1 * A2) (B1 * B2) = kronFin A1 B1 * kronFin A2 B2 := by
  ext i j
  simp only [kronFin, Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.mul_apply]
  exact (Equiv.sum_comp finProdFinEquiv.symm _).symm

private lemma kronFin_pow {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    kronFin A B ^ k = kronFin (A ^ k) (B ^ k) := by
  induction k with
  | zero =>
    ext i j
    simp only [pow_zero, kronFin_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]
    · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h =>
        hij (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 =>
          hne (Prod.ext h1 h2)
        simp only [hij, h1, h2, ↓reduceIte, mul_zero]
      · simp only [hij, h1, ↓reduceIte, zero_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, kronFin_mul]

private lemma kronFin_isPrimitive {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hAcol : ∀ j, ∑ i, A i j = 1) (hAp : IsPrimitive A)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBcol : ∀ j, ∑ i, B i j = 1) (hBp : IsPrimitive B) :
    IsPrimitive (kronFin A B) := by
  obtain ⟨k1, hk1, hAk1⟩ := hAp
  obtain ⟨k2, hk2, hBk2⟩ := hBp
  let k := max k1 k2
  refine ⟨k, lt_of_lt_of_le hk1 (le_max_left _ _), fun i j => ?_⟩
  rw [kronFin_pow, kronFin_apply]
  have h1 : ∀ a b, 0 < (A ^ k) a b := by
    have heq : k = k1 + (k - k1) := by omega
    rw [heq]; exact isPrimitive_pow_ge hA0 hAcol hAk1 (k - k1)
  have h2 : ∀ a b, 0 < (B ^ k) a b := by
    have heq : k = k2 + (k - k2) := by omega
    rw [heq]; exact isPrimitive_pow_ge hB0 hBcol hBk2 (k - k2)
  exact mul_pos (h1 _ _) (h2 _ _)

private lemma kronFin_isConvexPermComb {m n r s : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsConvexPermComb r A) (hB : IsConvexPermComb s B) :
    IsConvexPermComb (r * s) (kronFin A B) := by
  obtain ⟨w1, σ1, hw1, hw1_sum, rfl⟩ := hA
  obtain ⟨w2, σ2, hw2, hw2_sum, rfl⟩ := hB
  let e : Fin r × Fin s ≃ Fin (r * s) := finProdFinEquiv
  let prodPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin n) → Equiv.Perm (Fin (m * n)) :=
    fun τ1 τ2 => finProdFinEquiv.symm.trans ((Equiv.prodCongr τ1 τ2).trans finProdFinEquiv)
  refine ⟨fun k => w1 (e.symm k).1 * w2 (e.symm k).2,
    fun k => prodPerm (σ1 (e.symm k).1) (σ2 (e.symm k).2), ?_, ?_, ?_⟩
  · intro k; exact mul_nonneg (hw1 _) (hw2 _)
  · rw [Equiv.sum_comp e.symm (fun p : Fin r × Fin s => w1 p.1 * w2 p.2)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw2_sum, mul_one]
    exact hw1_sum
  · ext i j
    rw [kronFin_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Equiv.sum_comp e.symm
      (fun p : Fin r × Fin s =>
        w1 p.1 * w2 p.2 * (prodPerm (σ1 p.1) (σ2 p.2)).permMatrix ℝ i j)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [permMatrix_apply_eq, permMatrix_apply_eq, permMatrix_apply_eq]
    have hiff :
        j = prodPerm (σ1 a) (σ2 b) i ↔
        (finProdFinEquiv.symm j).1 = σ1 a (finProdFinEquiv.symm i).1 ∧
        (finProdFinEquiv.symm j).2 = σ2 b (finProdFinEquiv.symm i).2 := by
      simp only [prodPerm, Equiv.trans_apply, Equiv.prodCongr_apply]
      constructor
      · intro h
        have h' := congrArg finProdFinEquiv.symm h
        rw [Equiv.symm_apply_apply] at h'
        exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
      · rintro ⟨h1, h2⟩
        have h' : finProdFinEquiv.symm j =
            (σ1 a (finProdFinEquiv.symm i).1, σ2 b (finProdFinEquiv.symm i).2) :=
          Prod.ext h1 h2
        exact (finProdFinEquiv.apply_symm_apply j).symm.trans (congrArg finProdFinEquiv h')
    by_cases h1 : (finProdFinEquiv.symm j).1 = σ1 a (finProdFinEquiv.symm i).1 <;>
      by_cases h2 : (finProdFinEquiv.symm j).2 = σ2 b (finProdFinEquiv.symm i).2
    · have hj := hiff.mpr ⟨h1, h2⟩
      rw [if_pos hj, if_pos h1, if_pos h2]
      ring
    · have hj : j ≠ prodPerm (σ1 a) (σ2 b) i := fun h => h2 (hiff.mp h).2
      rw [if_neg hj, if_pos h1, if_neg h2]
      ring
    · have hj : j ≠ prodPerm (σ1 a) (σ2 b) i := fun h => h1 (hiff.mp h).1
      rw [if_neg hj, if_neg h1, if_pos h2]
      ring
    · have hj : j ≠ prodPerm (σ1 a) (σ2 b) i := fun h => h1 (hiff.mp h).1
      rw [if_neg hj, if_neg h1, if_neg h2]
      ring

/-- Matrix-equation lemma: if `S * X * Tᵀ = λ • X` with `X ≠ 0`, then either `λ = 0`
or `λ = α * β` for eigenvalues `α` of `S` and `β` of `T`. -/
private lemma matrix_eq_eigenvalue {m n : ℕ}
    (S : Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) (hX : X ≠ 0) (lam : ℂ)
    (heq : S * X * T.transpose = lam • X) :
    lam = 0 ∨ ∃ α β : ℂ,
      (∃ u : Fin m → ℂ, u ≠ 0 ∧ S.mulVec u = α • u) ∧
      (∃ v : Fin n → ℂ, v ≠ 0 ∧ T.mulVec v = β • v) ∧
      lam = α * β := by
  by_cases hlam0 : lam = 0
  · exact Or.inl hlam0
  · right
    have hstep : ∀ (L : List ℂ),
        (L.map fun β => lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S).prod * X =
        S ^ L.length * X *
          (L.map fun β => T.transpose - β • (1 : Matrix (Fin n) (Fin n) ℂ)).prod := by
      intro L
      induction L with
      | nil => simp
      | cons β L ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [Matrix.mul_assoc, ih]
        have hcomm : (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S) * S ^ L.length =
            S ^ L.length * (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S) := by
          rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, ← pow_succ', ← pow_succ]
        calc (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S) *
              (S ^ L.length * X *
                (L.map fun γ => T.transpose - γ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod)
            = ((lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S) * S ^ L.length) * X *
                (L.map fun γ => T.transpose - γ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod := by
              simp [Matrix.mul_assoc]
          _ = S ^ L.length * ((lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S) * X) *
                (L.map fun γ => T.transpose - γ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod := by
              rw [hcomm]; simp [Matrix.mul_assoc]
          _ = S ^ L.length * (S * X * (T.transpose - β • (1 : Matrix (Fin n) (Fin n) ℂ))) *
                (L.map fun γ => T.transpose - γ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod := by
              congr 2
              rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
                Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, heq]
          _ = S ^ (L.length + 1) * X *
                ((T.transpose - β • (1 : Matrix (Fin n) (Fin n) ℂ)) *
                  (L.map fun γ => T.transpose - γ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod) := by
              rw [pow_succ]
              simp [Matrix.mul_assoc]
    let p : Polynomial ℂ := T.transpose.charpoly
    have hp_monic : p.Monic := Matrix.charpoly_monic T.transpose
    have hp_splits : p.Splits := IsAlgClosed.splits p
    have hp_prod : (p.roots.map fun β => Polynomial.X - C β).prod = p :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic
        (Polynomial.splits_iff_card_roots.mp hp_splits)
    obtain ⟨L, hL⟩ := Quotient.exists_rep p.roots
    have hL' : (L : Multiset ℂ) = p.roots := hL
    have hL_prod : (L.map fun β => T.transpose - β • (1 : Matrix (Fin n) (Fin n) ℂ)).prod = 0 := by
      have haeval : Polynomial.aeval T.transpose p = 0 := Matrix.aeval_self_charpoly T.transpose
      rw [← hp_prod, ← hL'] at haeval
      have h1 : Polynomial.aeval T.transpose
          ((L : Multiset ℂ).map (fun β => Polynomial.X - C β)).prod =
          (L.map fun β => T.transpose - β • (1 : Matrix (Fin n) (Fin n) ℂ)).prod := by
        rw [Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun β _ => ?_
        simp [Algebra.algebraMap_eq_smul_one]
      rw [← h1]
      exact haeval
    have hprodX0 : (L.map fun β => lam • (1 : Matrix (Fin m) (Fin m) ℂ) - β • S).prod * X = 0 := by
      rw [hstep L, hL_prod, Matrix.mul_zero]
    have hzero_vec : ∀ (Ms : List (Matrix (Fin m) (Fin m) ℂ)) (Y : Matrix (Fin m) (Fin n) ℂ),
        Y ≠ 0 → Ms.prod * Y = 0 →
        ∃ M ∈ Ms, ∃ u : Fin m → ℂ, u ≠ 0 ∧ M.mulVec u = 0 := by
      intro Ms
      induction Ms with
      | nil =>
        intro Y hY h0
        simp only [List.prod_nil, Matrix.one_mul] at h0
        exact False.elim (hY h0)
      | cons M Ms ih =>
        intro Y hY h0
        simp only [List.prod_cons, Matrix.mul_assoc] at h0
        by_cases hMsY : Ms.prod * Y = 0
        · obtain ⟨M', hM', u, hu, hMu⟩ := ih Y hY hMsY
          exact ⟨M', List.mem_cons_of_mem M hM', u, hu, hMu⟩
        · obtain ⟨j, hj⟩ : ∃ j : Fin n, (fun i => (Ms.prod * Y) i j) ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hMsY
            ext i j
            exact congrFun (hall j) i
          refine ⟨M, List.mem_cons_self, fun i => (Ms.prod * Y) i j, hj, ?_⟩
          funext i
          have hij := congrFun (congrFun h0 i) j
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij
    obtain ⟨M, hM_mem, u, hu_ne, hMu⟩ := hzero_vec _ X hX hprodX0
    obtain ⟨β, hβ_L, rfl⟩ := List.mem_map.mp hM_mem
    have hβ_mem : β ∈ p.roots := by rw [← hL]; exact hβ_L
    have hβ_root : T.charpoly.IsRoot β := by
      rw [← Matrix.charpoly_transpose T]
      exact (Polynomial.mem_roots hp_monic.ne_zero).mp hβ_mem
    have hβ_eig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ T.mulVec v = β • v := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hβ_root
      obtain ⟨v, hv_ne, hv⟩ := hβ_root
      refine ⟨v, hv_ne, ?_⟩
      have hdiag : (Matrix.scalar (Fin n) β).mulVec v = β • v := by
        ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [Matrix.sub_mulVec, hdiag, sub_eq_zero] at hv
      exact hv.symm
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [h0, zero_smul, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hMu
      exact hu_ne ((smul_eq_zero.mp hMu).resolve_left hlam0)
    have hSu : S.mulVec u = (lam / β) • u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        sub_eq_zero] at hMu
      have h1 := congrArg (β⁻¹ • ·) hMu.symm
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hβ_ne, one_smul] at h1
      simpa [div_eq_inv_mul] using h1
    exact ⟨lam / β, β, ⟨u, hu_ne, hSu⟩, hβ_eig, (div_mul_cancel₀ lam hβ_ne).symm⟩

private lemma spectralRadiusQuot_kronFin_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hArow : ∀ i, ∑ j, A i j = 1) (hAcol : ∀ j, ∑ i, A i j = 1)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBrow : ∀ i, ∑ j, B i j = 1) (hBcol : ∀ j, ∑ i, B i j = 1) :
    spectralRadiusQuot (kronFin A B) ≤ max (spectralRadiusQuot A) (spectralRadiusQuot B) := by
  have hsrA_nonneg := spectralRadiusQuot_nonneg hA0 hArow hAcol
  have hsrB_nonneg := spectralRadiusQuot_nonneg hB0 hBrow hBcol
  have hAB0 : ∀ i j, 0 ≤ kronFin A B i j := fun i j => by
    rw [kronFin_apply]; exact mul_nonneg (hA0 _ _) (hB0 _ _)
  have hABrow : ∀ i, ∑ j, kronFin A B i j = 1 := by
    intro i
    simp_rw [kronFin_apply]
    rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin m × Fin n =>
        A (finProdFinEquiv.symm i).1 p.1 * B (finProdFinEquiv.symm i).2 p.2)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hBrow, mul_one]
    exact hArow _
  have hABcol : ∀ j, ∑ i, kronFin A B i j = 1 := by
    intro j
    simp_rw [kronFin_apply]
    rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin m × Fin n =>
        A p.1 (finProdFinEquiv.symm j).1 * B p.2 (finProdFinEquiv.symm j).2)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hBcol, mul_one]
    exact hAcol _
  refine spectralRadiusQuot_le_of_forall (le_max_of_le_left hsrA_nonneg) ?_
  intro lam hlam
  rw [isQuotEigenvalue_iff_zero_sum (Nat.mul_pos hm hn) hABrow hABcol] at hlam
  obtain ⟨u, hu_ne, hsum_u, hABu⟩ := hlam
  let XM : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => u (finProdFinEquiv (i, j))
  have hX_ne : XM ≠ 0 := by
    intro h0
    apply hu_ne
    funext k
    have hk := congrFun (congrFun h0 (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
    simp only [XM, Matrix.of_apply, Matrix.zero_apply, Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  have hX_sum : ∑ i : Fin m, ∑ j : Fin n, XM i j = 0 := by
    have hXM : ∀ i j, XM i j = u (finProdFinEquiv (i, j)) := fun _ _ => rfl
    simp_rw [hXM]
    exact (Fintype.sum_prod_type (fun p : Fin m × Fin n => u (finProdFinEquiv p))).symm.trans
      ((Equiv.sum_comp finProdFinEquiv u).trans hsum_u)
  have hAXB : (A.map Complex.ofReal) * XM * (B.map Complex.ofReal).transpose = lam • XM := by
    ext i j
    have h1 := congrFun hABu (finProdFinEquiv (i, j))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kronFin_apply,
      Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h1' :
        ∑ p : Fin m × Fin n, ((A i p.1 * B j p.2 : ℝ) : ℂ) * u (finProdFinEquiv p) =
        ∑ x : Fin (m * n),
          ((A i (finProdFinEquiv.symm x).1 * B j (finProdFinEquiv.symm x).2 : ℝ) : ℂ) * u x := by
      have hc := Equiv.sum_comp finProdFinEquiv
        (fun x : Fin (m * n) =>
          ((A i (finProdFinEquiv.symm x).1 * B j (finProdFinEquiv.symm x).2 : ℝ) : ℂ) * u x)
      simpa only [Equiv.symm_apply_apply] using hc
    rw [← h1', Fintype.sum_prod_type] at h1
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, XM, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  let rVec : Fin m → ℂ := fun i => ∑ j : Fin n, XM i j
  let cVec : Fin n → ℂ := fun j => ∑ i : Fin m, XM i j
  by_cases hr_ne : rVec ≠ 0
  · have hr_eig : IsQuotEigenvalue A lam := by
      rw [isQuotEigenvalue_iff_zero_sum hm hArow hAcol]
      refine ⟨rVec, hr_ne, hX_sum, ?_⟩
      funext i
      have hsum_j : ∑ j : Fin n, ((A.map Complex.ofReal) * XM *
          (B.map Complex.ofReal).transpose) i j = ∑ j : Fin n, (lam • XM) i j :=
        Finset.sum_congr rfl fun j _ => congrFun (congrFun hAXB i) j
      have hlhs : ∑ j : Fin n, ((A.map Complex.ofReal) * XM *
          (B.map Complex.ofReal).transpose) i j = (A.map Complex.ofReal).mulVec rVec i := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, rVec]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hstep : ∀ k : Fin n,
            ∑ j : Fin n, ∑ l : Fin m, (A i l : ℂ) * XM l k * (B j k : ℂ) =
            ∑ l : Fin m, (A i l : ℂ) * XM l k := by
          intro k
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
          have hbk : (∑ j : Fin n, (B j k : ℂ)) = 1 := by exact_mod_cast hBcol k
          rw [hbk, mul_one]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
      rw [hlhs] at hsum_j
      simpa [rVec, Finset.mul_sum] using hsum_j
    exact (le_spectralRadiusQuot hA0 hArow hAcol hr_eig).trans (le_max_left _ _)
  · push Not at hr_ne
    by_cases hc_ne : cVec ≠ 0
    · have hc_eig : IsQuotEigenvalue B lam := by
        rw [isQuotEigenvalue_iff_zero_sum hn hBrow hBcol]
        refine ⟨cVec, hc_ne, ?_, ?_⟩
        · rw [Finset.sum_comm]; exact hX_sum
        · funext j
          have hsum_i : ∑ i : Fin m, ((A.map Complex.ofReal) * XM *
              (B.map Complex.ofReal).transpose) i j = ∑ i : Fin m, (lam • XM) i j :=
            Finset.sum_congr rfl fun i _ => congrFun (congrFun hAXB i) j
          have hlhs : ∑ i : Fin m, ((A.map Complex.ofReal) * XM *
              (B.map Complex.ofReal).transpose) i j = (B.map Complex.ofReal).mulVec cVec j := by
            simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
              Matrix.mulVec, dotProduct, cVec]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            have hstep : ∀ k : Fin n,
                ∑ i : Fin m, ∑ l : Fin m, (A i l : ℂ) * XM l k * (B j k : ℂ) =
                (B j k : ℂ) * ∑ l : Fin m, XM l k := by
              intro k
              rw [Finset.sum_comm]
              have hinner : ∀ l : Fin m,
                  ∑ i : Fin m, (A i l : ℂ) * XM l k * (B j k : ℂ) =
                  (B j k : ℂ) * XM l k := by
                intro l
                have hak : (∑ i : Fin m, (A i l : ℂ)) = 1 := by exact_mod_cast hAcol l
                calc ∑ i : Fin m, (A i l : ℂ) * XM l k * (B j k : ℂ)
                    = (∑ i : Fin m, (A i l : ℂ)) * (XM l k * (B j k : ℂ)) := by
                        rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun i _ => by ring
                  _ = (B j k : ℂ) * XM l k := by rw [hak, one_mul, mul_comm]
              simp_rw [hinner, ← Finset.mul_sum]
            simp_rw [hstep]
          rw [hlhs] at hsum_i
          simpa [cVec, Finset.mul_sum] using hsum_i
      exact (le_spectralRadiusQuot hB0 hBrow hBcol hc_eig).trans (le_max_right _ _)
    · push Not at hc_ne
      rcases m with _ | m'
      · omega
      rcases n with _ | n'
      · omega
      let Y : Matrix (Fin m') (Fin n') ℂ := Matrix.of fun i j =>
        XM i.succ j.succ - XM 0 j.succ - XM i.succ 0 + XM 0 0
      have hY_ne : Y ≠ 0 := by
        intro h0
        have hconst_diff : ∀ (i : Fin (m' + 1)) (j : Fin (n' + 1)),
            XM i j - XM 0 j = XM i 0 - XM 0 0 := by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · ring
          · refine Fin.cases ?_ (fun j' => ?_) j
            · ring
            · have hij := congrFun (congrFun h0 i') j'
              simp only [Y, Matrix.of_apply, Matrix.zero_apply] at hij
              linear_combination hij
        have hcol_zero : ∀ i : Fin (m' + 1), XM i 0 = XM 0 0 := by
          intro i
          have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hconst_diff i j
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at hsum
          have hi := congrFun hr_ne i
          have h0r := congrFun hr_ne 0
          simp only [rVec, Pi.zero_apply] at hi h0r
          rw [hi, h0r, sub_self] at hsum
          have hnC : ((n' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
          have hmul0 : ((n' + 1 : ℕ) : ℂ) * (XM i 0 - XM 0 0) = 0 := by
            linear_combination -hsum
          have : XM i 0 - XM 0 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hnC
          linear_combination this
        have hX00 : XM 0 0 = 0 := by
          have h0c := congrFun hc_ne 0
          simp only [cVec, Pi.zero_apply, hcol_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at h0c
          have hmC : ((m' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
          exact (mul_eq_zero.mp h0c).resolve_left hmC
        apply hX_ne
        ext i j
        have h2 : ∀ i' : Fin (m' + 1), XM i' j = XM 0 j := fun i' => by
          have hi' := hconst_diff i' j
          rw [hcol_zero i', hX00, sub_self] at hi'
          linear_combination hi'
        have hjc := congrFun hc_ne j
        simp only [cVec, Pi.zero_apply, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hjc
        have hmC : ((m' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
        have h0j : XM 0 j = 0 := (mul_eq_zero.mp hjc).resolve_left hmC
        rw [h2 i, h0j]
        rfl
      have hAYB : ((redMat A).map Complex.ofReal) * Y *
          ((redMat B).map Complex.ofReal).transpose = lam • Y := by
        have hArowC : ∀ i : Fin (m' + 1), ∑ j : Fin (m' + 1), (A i j : ℂ) = 1 := fun i => by
          exact_mod_cast hArow i
        have hBrowC : ∀ i : Fin (n' + 1), ∑ j : Fin (n' + 1), (B i j : ℂ) = 1 := fun i => by
          exact_mod_cast hBrow i
        have hAsum : ∀ i : Fin m',
            ∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) =
              (A 0 0 : ℂ) - (A i.succ 0 : ℂ) := by
          intro i
          have h1 := hArowC i.succ
          have h2 := hArowC 0
          rw [Fin.sum_univ_succ] at h1 h2
          rw [Finset.sum_sub_distrib]
          linear_combination h1 - h2
        have hBsum : ∀ j : Fin n',
            ∑ b : Fin n', ((B j.succ b.succ : ℂ) - (B 0 b.succ : ℂ)) =
              (B 0 0 : ℂ) - (B j.succ 0 : ℂ) := by
          intro j
          have h1 := hBrowC j.succ
          have h2 := hBrowC 0
          rw [Fin.sum_univ_succ] at h1 h2
          rw [Finset.sum_sub_distrib]
          linear_combination h1 - h2
        ext i j
        have h00 := congrFun (congrFun hAXB 0) 0
        have hi0 := congrFun (congrFun hAXB i.succ) 0
        have h0j := congrFun (congrFun hAXB 0) j.succ
        have hij := congrFun (congrFun hAXB i.succ) j.succ
        have hrhs : (lam • Y) i j =
            ((A.map Complex.ofReal) * XM * (B.map Complex.ofReal).transpose) i.succ j.succ -
            ((A.map Complex.ofReal) * XM * (B.map Complex.ofReal).transpose) 0 j.succ -
            ((A.map Complex.ofReal) * XM * (B.map Complex.ofReal).transpose) i.succ 0 +
            ((A.map Complex.ofReal) * XM * (B.map Complex.ofReal).transpose) 0 0 := by
          rw [hij, h0j, hi0, h00]
          simp only [Y, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hrhs]
        have hdiff_left : ∀ c : Fin (n' + 1),
            ∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) * (XM a.succ c - XM 0 c) =
            ∑ a : Fin (m' + 1), ((A i.succ a : ℂ) - (A 0 a : ℂ)) * XM a c := by
          intro c
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hAsum i]
          rw [Fin.sum_univ_succ]
          ring
        have hdiff_right : ∀ a : Fin (m' + 1),
            ∑ b : Fin n', (XM a b.succ - XM a 0) * ((B j.succ b.succ : ℂ) - (B 0 b.succ : ℂ)) =
            ∑ b : Fin (n' + 1), XM a b * ((B j.succ b : ℂ) - (B 0 b : ℂ)) := by
          intro a
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hBsum j]
          rw [Fin.sum_univ_succ]
          ring
        have hlhs_calc :
            (((redMat A).map Complex.ofReal) * Y *
              ((redMat B).map Complex.ofReal).transpose) i j =
            ∑ b : Fin n',
              (∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) *
                ((XM a.succ b.succ - XM 0 b.succ) - (XM a.succ 0 - XM 0 0))) *
              ((B j.succ b.succ : ℂ) - (B 0 b.succ : ℂ)) := by
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, redMat,
            Matrix.of_apply, Y, Complex.ofReal_sub]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [hlhs_calc]
        have hinner : ∀ b : Fin n',
            ∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) *
              ((XM a.succ b.succ - XM 0 b.succ) - (XM a.succ 0 - XM 0 0)) =
            ∑ a : Fin (m' + 1), ((A i.succ a : ℂ) - (A 0 a : ℂ)) * (XM a b.succ - XM a 0) := by
          intro b
          calc ∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) *
                ((XM a.succ b.succ - XM 0 b.succ) - (XM a.succ 0 - XM 0 0))
              = (∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) *
                  (XM a.succ b.succ - XM 0 b.succ)) -
                (∑ a : Fin m', ((A i.succ a.succ : ℂ) - (A 0 a.succ : ℂ)) *
                  (XM a.succ 0 - XM 0 0)) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = (∑ a : Fin (m' + 1), ((A i.succ a : ℂ) - (A 0 a : ℂ)) * XM a b.succ) -
                (∑ a : Fin (m' + 1), ((A i.succ a : ℂ) - (A 0 a : ℂ)) * XM a 0) := by
                  rw [hdiff_left b.succ, hdiff_left 0]
            _ = ∑ a : Fin (m' + 1), ((A i.succ a : ℂ) - (A 0 a : ℂ)) * (XM a b.succ - XM a 0) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hinner, Finset.sum_mul]
        rw [Finset.sum_comm]
        have houter : ∀ a : Fin (m' + 1),
            ∑ b : Fin n',
              ((A i.succ a : ℂ) - (A 0 a : ℂ)) * (XM a b.succ - XM a 0) *
                ((B j.succ b.succ : ℂ) - (B 0 b.succ : ℂ)) =
            ((A i.succ a : ℂ) - (A 0 a : ℂ)) *
              ∑ b : Fin (n' + 1), XM a b * ((B j.succ b : ℂ) - (B 0 b : ℂ)) := by
          intro a
          simp_rw [mul_assoc, ← Finset.mul_sum, hdiff_right a]
        simp_rw [houter]
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rcases matrix_eq_eigenvalue ((redMat A).map Complex.ofReal)
          ((redMat B).map Complex.ofReal) Y hY_ne lam hAYB with
        rfl | ⟨α, β, hα, hβ, rfl⟩
      · simpa using le_max_of_le_left hsrA_nonneg
      · have hα_eig : IsQuotEigenvalue A α :=
          (isQuotEigenvalue_iff_redMat_mulVec hArow α).mpr hα
        have hβ_eig : IsQuotEigenvalue B β :=
          (isQuotEigenvalue_iff_redMat_mulVec hBrow β).mpr hβ
        have hα1 : ‖α‖ ≤ 1 := isQuotEigenvalue_norm_le_one hA0 hArow hAcol hα_eig
        have hβ_le : ‖β‖ ≤ spectralRadiusQuot B := le_spectralRadiusQuot hB0 hBrow hBcol hβ_eig
        calc ‖α * β‖ = ‖α‖ * ‖β‖ := norm_mul α β
          _ ≤ 1 * spectralRadiusQuot B :=
              mul_le_mul hα1 hβ_le (norm_nonneg β) zero_le_one
          _ = spectralRadiusQuot B := one_mul _
          _ ≤ max (spectralRadiusQuot A) (spectralRadiusQuot B) := le_max_right _ _

private lemma gamma_mul_le_max {m n r s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    gamma (m * n) (r * s) ≤ max (gamma m r) (gamma n s) := by
  obtain ⟨⟨A0, hA0p, hA0u, _, _⟩, _, _⟩ := part2 m r hm hr
  obtain ⟨⟨B0, hB0p, hB0u, _, _⟩, _, _⟩ := part2 n s hn hs
  have hneA : {x : ℝ | ∃ A : Matrix (Fin m) (Fin m) ℝ,
      IsPrimitive A ∧ IsConvexPermComb r A ∧ spectralRadiusQuot A = x}.Nonempty :=
    ⟨spectralRadiusQuot A0, A0, hA0p, isUnifPermAvg_isConvexPermComb (by omega) hA0u, rfl⟩
  have hneB : {x : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive B ∧ IsConvexPermComb s B ∧ spectralRadiusQuot B = x}.Nonempty :=
    ⟨spectralRadiusQuot B0, B0, hB0p, isUnifPermAvg_isConvexPermComb (by omega) hB0u, rfl⟩
  have hstep : ∀ A : Matrix (Fin m) (Fin m) ℝ, IsPrimitive A → IsConvexPermComb r A →
      ∀ B : Matrix (Fin n) (Fin n) ℝ, IsPrimitive B → IsConvexPermComb s B →
      gamma (m * n) (r * s) ≤ max (spectralRadiusQuot A) (spectralRadiusQuot B) := by
    intro A hAp hAc B hBp hBc
    obtain ⟨hA0, hArow, hAcol⟩ := isConvexPermComb_doublyStochastic hAc
    obtain ⟨hB0, hBrow, hBcol⟩ := isConvexPermComb_doublyStochastic hBc
    calc gamma (m * n) (r * s) ≤ spectralRadiusQuot (kronFin A B) :=
          csInf_le (gamma_bddBelow (m * n) (r * s))
            ⟨kronFin A B, kronFin_isPrimitive hA0 hAcol hAp hB0 hBcol hBp,
              kronFin_isConvexPermComb hAc hBc, rfl⟩
      _ ≤ max (spectralRadiusQuot A) (spectralRadiusQuot B) :=
          spectralRadiusQuot_kronFin_le hm hn hA0 hArow hAcol hB0 hBrow hBcol
  by_contra hgt
  push Not at hgt
  have hltA : gamma m r < gamma (m * n) (r * s) := (le_max_left _ _).trans_lt hgt
  have hltB : gamma n s < gamma (m * n) (r * s) := (le_max_right _ _).trans_lt hgt
  obtain ⟨x, ⟨A, hAp, hAc, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hneA hltA
  obtain ⟨y, ⟨B, hBp, hBc, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hneB hltB
  have hmax : max (spectralRadiusQuot A) (spectralRadiusQuot B) < gamma (m * n) (r * s) :=
    max_lt hx hy
  linarith [hstep A hAp hAc B hBp hBc]

private lemma isQuotEigenvalue_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Matrix (Fin m) (Fin m) ℝ) (μ : ℂ) :
    IsQuotEigenvalue (A.reindex e e) μ ↔ IsQuotEigenvalue A μ := by
  constructor
  · rintro ⟨v, hvnc, c, hv⟩
    refine ⟨fun i => v (e i), ?_, c, ?_⟩
    · intro c' hc'
      apply hvnc c'
      funext j
      have := congrFun hc' (e.symm j)
      simpa using this
    · funext i
      have hi := congrFun hv (e i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      have h1 := Equiv.sum_comp e (fun j : Fin n => (A i (e.symm j) : ℂ) * v j)
      simp only [Equiv.symm_apply_apply] at h1
      rw [h1, hi]
  · rintro ⟨v, hvnc, c, hv⟩
    refine ⟨fun i => v (e.symm i), ?_, c, ?_⟩
    · intro c' hc'
      apply hvnc c'
      funext j
      have := congrFun hc' (e j)
      simpa using this
    · funext i
      have hi := congrFun hv (e.symm i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← hi]
      exact Equiv.sum_comp e.symm (fun j => (A (e.symm i) j : ℂ) * v j)

private lemma spectralRadiusQuot_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    spectralRadiusQuot (A.reindex e e) = spectralRadiusQuot A := by
  unfold spectralRadiusQuot
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, isQuotEigenvalue_reindex e A]

private def piFinSuccEquiv (n k : ℕ) : (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) :=
  { toFun := fun f => (f 0, fun i => f i.succ)
    invFun := fun p => Fin.cons p.1 p.2
    left_inv := fun f => by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    right_inv := fun p => by
      rcases p with ⟨a, g⟩
      ext
      · rfl
      · rfl }

/-- Canonical equivalence `(Fin k → Fin n) ≃ Fin (n ^ k)` built inductively from `finProdFinEquiv`. -/
private def tupleEquivFin (n : ℕ) : (k : ℕ) → (Fin k → Fin n) ≃ Fin (n ^ k)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun j => by
        ext
        dsimp only
        have hj : j.val < 1 := by simpa [pow_zero] using j.isLt
        omega }
  | k + 1 =>
    (piFinSuccEquiv n k).trans
      ((Equiv.prodCongr (Equiv.refl (Fin n)) (tupleEquivFin n k)).trans
        (finProdFinEquiv.trans (finCongr (show n * n ^ k = n ^ (k + 1) by rw [pow_succ']))))

/-- Tensor power `A^{⊗ k}` on `Fin (n ^ k)` matching `tupleEquivFin n k`. -/
private def tensorPowMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ
  | 0 => 1
  | k + 1 => (kronFin A (tensorPowMat A k)).reindex
      (finCongr (show n * n ^ k = n ^ (k + 1) by rw [pow_succ']))
      (finCongr (show n * n ^ k = n ^ (k + 1) by rw [pow_succ']))

private lemma tensorPowMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (f g : Fin k → Fin n) :
    tensorPowMat A k (tupleEquivFin n k f) (tupleEquivFin n k g) =
      ∏ j : Fin k, A (f j) (g j) := by
  induction k with
  | zero =>
    simp only [tensorPowMat, tupleEquivFin, Matrix.one_apply, Equiv.coe_fn_mk, ↓reduceIte,
      Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    simp only [tensorPowMat, tupleEquivFin, piFinSuccEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, kronFin_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
      Equiv.coe_fn_mk, Fin.prod_univ_succ]
    congr 1
    exact ih (fun i => f i.succ) (fun i => g i.succ)

private lemma tensorPowMat_ds_sr {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ((∀ i j, 0 ≤ tensorPowMat A k i j) ∧
      (∀ i, ∑ j, tensorPowMat A k i j = 1) ∧
      (∀ j, ∑ i, tensorPowMat A k i j = 1)) ∧
    spectralRadiusQuot (tensorPowMat A k) ≤ spectralRadiusQuot A := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · let e1 : Fin n ≃ Fin (n ^ 1) := finCongr (pow_one n).symm
      have heq : tensorPowMat A 1 = A.reindex e1 e1 := by
        ext i j
        have hi : i = tupleEquivFin n 1 (fun _ => e1.symm i) := by
          ext
          simp only [tupleEquivFin, piFinSuccEquiv, finProdFinEquiv, e1, Equiv.trans_apply,
            Equiv.coe_fn_mk, Equiv.prodCongr_apply, finCongr_apply,
            finCongr_symm, Fin.val_cast]
          simp [pow_zero]
        have hj : j = tupleEquivFin n 1 (fun _ => e1.symm j) := by
          ext
          simp only [tupleEquivFin, piFinSuccEquiv, finProdFinEquiv, e1, Equiv.trans_apply,
            Equiv.coe_fn_mk, Equiv.prodCongr_apply, finCongr_apply,
            finCongr_symm, Fin.val_cast]
          simp [pow_zero]
        conv_lhs => rw [hi, hj]
        rw [tensorPowMat_apply]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i j; rw [heq]; exact h0 _ _
      · intro i; rw [heq]
        change ∑ j, A (e1.symm i) (e1.symm j) = 1
        rw [Equiv.sum_comp e1.symm (fun j => A (e1.symm i) j)]
        exact hrow _
      · intro j; rw [heq]
        change ∑ i, A (e1.symm i) (e1.symm j) = 1
        rw [Equiv.sum_comp e1.symm (fun i => A i (e1.symm j))]
        exact hcol _
      · rw [heq, spectralRadiusQuot_reindex e1 A]
    · obtain ⟨⟨hB0, hBrow, hBcol⟩, hBsr⟩ := ih (Nat.succ_pos k)
      let B := tensorPowMat A (k + 1)
      let e : Fin (n * n ^ (k + 1)) ≃ Fin (n ^ (k + 2)) :=
        finCongr (show n * n ^ (k + 1) = n ^ (k + 2) by rw [pow_succ' n (k + 1)])
      have hK0 : ∀ i j, 0 ≤ kronFin A B i j := fun i j => by
        rw [kronFin_apply]; exact mul_nonneg (h0 _ _) (hB0 _ _)
      have hKrow : ∀ i, ∑ j, kronFin A B i j = 1 := by
        intro i
        calc ∑ j : Fin (n * n ^ (k + 1)), kronFin A B i j
            = ∑ j : Fin (n * n ^ (k + 1)),
                A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
                B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 :=
              Finset.sum_congr rfl fun j _ => kronFin_apply A B i j
          _ = ∑ p : Fin n × Fin (n ^ (k + 1)),
                A (finProdFinEquiv.symm i).1 p.1 * B (finProdFinEquiv.symm i).2 p.2 :=
              Equiv.sum_comp finProdFinEquiv.symm
                (fun p : Fin n × Fin (n ^ (k + 1)) =>
                  A (finProdFinEquiv.symm i).1 p.1 * B (finProdFinEquiv.symm i).2 p.2)
          _ = ∑ a : Fin n, ∑ b : Fin (n ^ (k + 1)),
                A (finProdFinEquiv.symm i).1 a * B (finProdFinEquiv.symm i).2 b :=
              Fintype.sum_prod_type _
          _ = ∑ a : Fin n, A (finProdFinEquiv.symm i).1 a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.mul_sum, hBrow, mul_one]
          _ = 1 := hrow _
      have hKcol : ∀ j, ∑ i, kronFin A B i j = 1 := by
        intro j
        calc ∑ i : Fin (n * n ^ (k + 1)), kronFin A B i j
            = ∑ i : Fin (n * n ^ (k + 1)),
                A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
                B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 :=
              Finset.sum_congr rfl fun i _ => kronFin_apply A B i j
          _ = ∑ p : Fin n × Fin (n ^ (k + 1)),
                A p.1 (finProdFinEquiv.symm j).1 * B p.2 (finProdFinEquiv.symm j).2 :=
              Equiv.sum_comp finProdFinEquiv.symm
                (fun p : Fin n × Fin (n ^ (k + 1)) =>
                  A p.1 (finProdFinEquiv.symm j).1 * B p.2 (finProdFinEquiv.symm j).2)
          _ = ∑ a : Fin n, ∑ b : Fin (n ^ (k + 1)),
                A a (finProdFinEquiv.symm j).1 * B b (finProdFinEquiv.symm j).2 :=
              Fintype.sum_prod_type _
          _ = ∑ a : Fin n, A a (finProdFinEquiv.symm j).1 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.mul_sum, hBcol, mul_one]
          _ = 1 := hcol _
      have hKsr : spectralRadiusQuot (kronFin A B) ≤ spectralRadiusQuot A :=
        (spectralRadiusQuot_kronFin_le hn (Nat.one_le_pow _ _ hn) h0 hrow hcol hB0 hBrow hBcol).trans
          (max_le le_rfl hBsr)
      have hsr_eq : spectralRadiusQuot (tensorPowMat A (k + 2)) =
          spectralRadiusQuot (kronFin A B) := by
        change spectralRadiusQuot ((kronFin A B).reindex e e) = _
        exact spectralRadiusQuot_reindex e (kronFin A B)
      refine ⟨⟨?_, ?_, ?_⟩, hsr_eq.le.trans hKsr⟩
      · intro i j; exact hK0 _ _
      · intro i
        change ∑ j, (kronFin A B) (e.symm i) (e.symm j) = 1
        rw [Equiv.sum_comp e.symm (fun j => kronFin A B (e.symm i) j)]
        exact hKrow _
      · intro j
        change ∑ i, (kronFin A B) (e.symm i) (e.symm j) = 1
        rw [Equiv.sum_comp e.symm (fun i => kronFin A B i (e.symm j))]
        exact hKcol _

private lemma gamma_tensor_pow_le {n r k : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (gamma (n ^ k) r) ^ k ≤ gamma n r := by
  obtain ⟨⟨A0, hA0p, hA0u, _, _⟩, _, _⟩ := part2 n r hn hr
  have hne : {x : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsPrimitive A ∧ IsConvexPermComb r A ∧ spectralRadiusQuot A = x}.Nonempty :=
    ⟨spectralRadiusQuot A0, A0, hA0p, isUnifPermAvg_isConvexPermComb (by omega) hA0u, rfl⟩
  have hnk : 1 ≤ n ^ k := Nat.one_le_pow k n hn
  obtain ⟨⟨B0, hB0p, hB0u, _, _⟩, _, _⟩ := part2 (n ^ k) r hnk hr
  have hgnk_nonneg : 0 ≤ gamma (n ^ k) r := by
    refine le_csInf ⟨spectralRadiusQuot B0, B0, hB0p,
        isUnifPermAvg_isConvexPermComb (by omega) hB0u, rfl⟩ ?_
    rintro x ⟨B, _, hBc, rfl⟩
    obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hBc
    exact spectralRadiusQuot_nonneg h0 hrow hcol
  refine le_csInf hne ?_
  rintro x ⟨A, hAp, ⟨w, σ, hw, hw1, rfl⟩, rfl⟩
  set A := ∑ i : Fin r, w i • (σ i).permMatrix ℝ
  have hAc : IsConvexPermComb r A := ⟨w, σ, hw, hw1, rfl⟩
  obtain ⟨hA0, hArow, hAcol⟩ := isConvexPermComb_doublyStochastic hAc
  -- Build C on Fin (n ^ k) via tupleEquivFin n k
  -- C(f, g) = A(f 0, g (k - 1)) if all remaining coordinates shift by 1, else 0
  let e : (Fin k → Fin n) ≃ Fin (n ^ k) := tupleEquivFin n k
  let shiftPerm : Equiv.Perm (Fin k → Fin n) :=
    { toFun := fun f j => f ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun f j => f ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun f => by
        funext j
        refine congrArg f (Fin.ext ?_)
        dsimp only
        have hj := j.isLt
        by_cases h0 : j.val = 0
        · rw [h0, zero_add]
          have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : k - 1 + 1 = k := by omega
          rw [this, Nat.mod_self]
        · have h1 : (j.val + k - 1) % k = j.val - 1 := by
            have : j.val + k - 1 = (j.val - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : j.val - 1 + 1 = j.val := by omega
          rw [this, Nat.mod_eq_of_lt hj]
      right_inv := fun f => by
        funext j
        refine congrArg f (Fin.ext ?_)
        dsimp only
        have hj := j.isLt
        by_cases hlast : j.val + 1 = k
        · rw [hlast, Nat.mod_self, zero_add]
          have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          omega
        · have hlt : j.val + 1 < k := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have : j.val + 1 + k - 1 = j.val + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  let liftPerm (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin k → Fin n) :=
    { toFun := fun f j => if j.val = 0 then τ (f j) else f j
      invFun := fun f j => if j.val = 0 then τ.symm (f j) else f j
      left_inv := fun f => by funext j; dsimp only; split_ifs <;> simp
      right_inv := fun f => by funext j; dsimp only; split_ifs <;> simp }
  let combPerm (i : Fin r) : Equiv.Perm (Fin (n ^ k)) :=
    e.symm.trans (((liftPerm (σ i)).trans shiftPerm).trans e)
  let C : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ :=
    ∑ i : Fin r, w i • (combPerm i).permMatrix ℝ
  have hCc : IsConvexPermComb r C := ⟨w, combPerm, hw, hw1, rfl⟩
  obtain ⟨hC0, hCrow, hCcol⟩ := isConvexPermComb_doublyStochastic hCc
  have hC_step : ∀ (f g : Fin k → Fin n),
      C (e f) (e g) =
        if ∀ j : Fin k, (hj : j.val + 1 < k) → g j = f ⟨j.val + 1, hj⟩
        then A (f ⟨0, by omega⟩) (g ⟨k - 1, by omega⟩)
        else 0 := by
    intro f g
    simp only [C, A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_eq]
    have hiff : ∀ i : Fin r,
        (e g = combPerm i (e f)) ↔
        (∀ j : Fin k, (hj : j.val + 1 < k) → g j = f ⟨j.val + 1, hj⟩) ∧
        g ⟨k - 1, by omega⟩ = σ i (f ⟨0, by omega⟩) := by
      intro i
      simp only [combPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [e.apply_eq_iff_eq]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj' := congrFun h j
          simp only [shiftPerm, liftPerm, Equiv.coe_fn_mk] at hj'
          have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt hj
          have hne0 : (j.val + 1) % k ≠ 0 := by omega
          simpa [hne0, hmod] using hj'
        · have hk' := congrFun h ⟨k - 1, by omega⟩
          simp only [shiftPerm, liftPerm, Equiv.coe_fn_mk] at hk'
          have hmod : (k - 1 + 1) % k = 0 := by
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          simpa [hmod] using hk'
      · rintro ⟨hshift, hlast⟩
        funext j
        simp only [shiftPerm, liftPerm, Equiv.coe_fn_mk]
        by_cases hj : j.val + 1 < k
        · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt hj
          have hne0 : (j.val + 1) % k ≠ 0 := by omega
          simpa [hne0, hmod] using hshift j hj
        · have hj_eq : j = ⟨k - 1, by omega⟩ := by ext; dsimp only; have := j.isLt; omega
          rw [hj_eq]
          have hmod : (k - 1 + 1) % k = 0 := by
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          simpa [hmod] using hlast
    by_cases hsh : ∀ j : Fin k, (hj : j.val + 1 < k) → g j = f ⟨j.val + 1, hj⟩
    · rw [if_pos hsh]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hlast : g ⟨k - 1, by omega⟩ = σ i (f ⟨0, by omega⟩)
      · rw [if_pos ((hiff i).mpr ⟨hsh, hlast⟩), if_pos hlast]
      · rw [if_neg (fun h => hlast ((hiff i).mp h).2), if_neg hlast]
    · rw [if_neg hsh]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : e g ≠ combPerm i (e f) := fun h => hsh ((hiff i).mp h).1
      rw [if_neg hne, mul_zero]
  have hC_pow_t : ∀ (t : ℕ) (ht : t ≤ k) (f g : Fin k → Fin n),
      (C ^ t) (e f) (e g) =
        if ∀ j : Fin k, (hj : j.val + t < k) → g j = f ⟨j.val + t, hj⟩
        then ∏ j : Fin t, A (f ⟨j.val, by have := j.isLt; omega⟩)
            (g ⟨j.val + (k - t), by have := j.isLt; omega⟩)
        else 0 := by
    intro t ht
    induction t with
    | zero =>
      intro f g
      simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Finset.univ_eq_empty,
        Finset.prod_empty]
      have hiff : e f = e g ↔ ∀ j : Fin k, (hj : j.val < k) → g j = f ⟨j.val, hj⟩ := by
        rw [e.apply_eq_iff_eq]
        constructor
        · intro h j _; exact congrFun h.symm j
        · intro h; funext j; exact (h j j.isLt).symm
      by_cases h : ∀ j : Fin k, (hj : j.val < k) → g j = f ⟨j.val, hj⟩
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun heq => h (hiff.mp heq)), if_neg h]
    | succ t ih =>
      intro f g
      rw [pow_succ]
      simp only [Matrix.mul_apply]
      rw [← Equiv.sum_comp e (fun z : Fin (n ^ k) => (C ^ t) (e f) z * C z (e g))]
      have ht_le : t ≤ k := by omega
      simp_rw [ih ht_le, hC_step]
      let hmid : Fin k → Fin n := fun j =>
        if hj : j.val = 0 then (if ht0 : t < k then f ⟨t, ht0⟩ else g ⟨0, by omega⟩)
        else g ⟨j.val - 1, by have := j.isLt; omega⟩
      by_cases hsh : ∀ j : Fin k, (hj : j.val + (t + 1) < k) → g j = f ⟨j.val + (t + 1), hj⟩
      · rw [if_pos hsh]
        have huniq : ∀ h : Fin k → Fin n,
            ((if ∀ j : Fin k, (hj : j.val + t < k) → h j = f ⟨j.val + t, hj⟩
              then ∏ j : Fin t, A (f ⟨j.val, by have := j.isLt; omega⟩)
                  (h ⟨j.val + (k - t), by have := j.isLt; omega⟩)
              else 0) *
             (if ∀ j : Fin k, (hj : j.val + 1 < k) → g j = h ⟨j.val + 1, hj⟩
              then A (h ⟨0, by omega⟩) (g ⟨k - 1, by omega⟩)
              else 0)) ≠ 0 → h = hmid := by
          intro h hne
          have h1 : ∀ j : Fin k, (hj : j.val + t < k) → h j = f ⟨j.val + t, hj⟩ := by
            by_contra hc; rw [if_neg hc, zero_mul] at hne; exact hne rfl
          have h2 : ∀ j : Fin k, (hj : j.val + 1 < k) → g j = h ⟨j.val + 1, hj⟩ := by
            by_contra hc; rw [if_neg hc, mul_zero] at hne; exact hne rfl
          funext j
          simp only [hmid]
          split_ifs with hj0 htk
          · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
            rw [hj_eq, h1 ⟨0, by omega⟩ (by simpa using htk)]
            simp
          · omega
          · have := h2 ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; have := j.isLt; omega)
            have hidx : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin k) = j := by
              ext; dsimp only; omega
            rw [hidx] at this
            exact this.symm
        rw [Finset.sum_eq_single hmid]
        · have hm1 : ∀ j : Fin k, (hj : j.val + t < k) → hmid j = f ⟨j.val + t, hj⟩ := by
            intro j hj
            simp only [hmid]
            split_ifs with hj0 htk
            · congr 1; ext; dsimp only; omega
            · omega
            · have := hsh ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp only; omega)
              rw [this]
              congr 1; ext; dsimp only; omega
          have hm2 : ∀ j : Fin k, (hj : j.val + 1 < k) → g j = hmid ⟨j.val + 1, hj⟩ := by
            intro j hj
            simp only [hmid]
            have hne0 : j.val + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte]
            congr 1
          rw [if_pos hm1, if_pos hm2]
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            congr 1
            simp only [hmid]
            have hne0 : j.val + (k - t) ≠ 0 := by have := j.isLt; omega
            simp only [hne0, ↓reduceDIte]
            congr 1; ext; dsimp only; simp only [Fin.val_castSucc]; have := j.isLt; omega
          · simp only [hmid, ↓reduceDIte, show t < k by omega]
            have hf_eq : f ⟨t, by omega⟩ = f ⟨(Fin.last t).val, by simp; omega⟩ := rfl
            have hg_eq : g ⟨k - 1, by omega⟩ =
                g ⟨(Fin.last t).val + (k - (t + 1)), by simp; omega⟩ := by
              congr 1; ext; dsimp only; simp only [Fin.val_last]; omega
            rw [hf_eq, hg_eq]
        · intro h _ hne
          by_contra h0
          exact hne (huniq h h0)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [if_neg hsh]
        refine Finset.sum_eq_zero fun h _ => ?_
        by_cases h1 : ∀ j : Fin k, (hj : j.val + t < k) → h j = f ⟨j.val + t, hj⟩
        · by_cases h2 : ∀ j : Fin k, (hj : j.val + 1 < k) → g j = h ⟨j.val + 1, hj⟩
          · exfalso
            apply hsh
            intro j hj
            have hstep1 := h2 j (by omega)
            have hstep2 := h1 ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
            rw [hstep1, hstep2]
            congr 1; ext; dsimp only; omega
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
  have hCk_eq : C ^ k = tensorPowMat A k := by
    ext x y
    obtain ⟨f, rfl⟩ := e.surjective x
    obtain ⟨g, rfl⟩ := e.surjective y
    rw [hC_pow_t k le_rfl f g, tensorPowMat_apply]
    have hvac : ∀ j : Fin k, (hj : j.val + k < k) → g j = f ⟨j.val + k, hj⟩ :=
      fun j hj => by omega
    rw [if_pos hvac]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hf : (⟨j.val, by have := j.isLt; omega⟩ : Fin k) = j := Fin.ext rfl
    have hg : (⟨j.val + (k - k), by have := j.isLt; omega⟩ : Fin k) = j := by
      ext; simp
    rw [hf, hg]
  have hC_prim : IsPrimitive C := by
    obtain ⟨m, hm, hAm⟩ := hAp
    refine ⟨k * m, Nat.mul_pos (by omega) hm, fun x y => ?_⟩
    rw [pow_mul, hCk_eq]
    have hpow_tensor : ∀ t : ℕ, tensorPowMat A k ^ t = tensorPowMat (A ^ t) k := by
      intro t
      induction t with
      | zero =>
        ext a b
        obtain ⟨f, rfl⟩ := e.surjective a
        obtain ⟨g, rfl⟩ := e.surjective b
        rw [pow_zero, pow_zero, Matrix.one_apply, tensorPowMat_apply]
        by_cases hfg : f = g
        · subst hfg; simp
        · have hne : e f ≠ e g := fun h => hfg (e.injective h)
          simp only [hne, ↓reduceIte]
          obtain ⟨j, hj⟩ : ∃ j : Fin k, f j ≠ g j := by
            by_contra hall; push Not at hall; exact hfg (funext hall)
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      | succ t ih =>
        ext a b
        obtain ⟨f, rfl⟩ := e.surjective a
        obtain ⟨g, rfl⟩ := e.surjective b
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_apply]
        rw [← Equiv.sum_comp e (fun z : Fin (n ^ k) =>
          tensorPowMat (A ^ t) k (e f) z * tensorPowMat A k z (e g))]
        dsimp only [e]
        simp_rw [tensorPowMat_apply, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun j y => (A ^ t) (f j) y * A y (g j))).symm.trans
          (Finset.prod_congr rfl fun j _ => rfl)
    rw [hpow_tensor m]
    obtain ⟨f, rfl⟩ := e.surjective x
    obtain ⟨g, rfl⟩ := e.surjective y
    rw [tensorPowMat_apply]
    exact Finset.prod_pos fun j _ => hAm (f j) (g j)
  have hle_C : gamma (n ^ k) r ≤ spectralRadiusQuot C :=
    csInf_le (gamma_bddBelow (n ^ k) r) ⟨C, hC_prim, hCc, rfl⟩
  calc (gamma (n ^ k) r) ^ k
      ≤ (spectralRadiusQuot C) ^ k := pow_le_pow_left₀ hgnk_nonneg hle_C k
    _ = spectralRadiusQuot (C ^ k) := (spectralRadiusQuot_pow hC0 hCrow hCcol hk).symm
    _ = spectralRadiusQuot (tensorPowMat A k) := by rw [hCk_eq]
    _ ≤ spectralRadiusQuot A := (tensorPowMat_ds_sr hn hA0 hArow hAcol k hk).2

private lemma part4 :
    (gamma 3 2 = 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < gammaUnif 3 2 ∧
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        IsPrimitive A ∧ IsConvexPermComb 2 A ∧ spectralRadiusQuot A = 2 - Real.sqrt 3) ∧
    (gamma 4 3 = 0 ∧ (0 : ℝ) < gammaUnif 4 3 ∧ ∀ k : ℕ, 0 < k → ¬ (4 ∣ 3 ^ k)) := by
  obtain ⟨A3, hA3p, hA3c, hA3sr⟩ := gamma_3_2_attaining
  have hgamma32 : gamma 3 2 = 2 - Real.sqrt 3 := by
    apply le_antisymm
    · rw [← hA3sr]
      exact csInf_le (gamma_bddBelow 3 2) ⟨A3, hA3p, hA3c, rfl⟩
    · refine le_csInf ⟨spectralRadiusQuot A3, A3, hA3p, hA3c, rfl⟩ ?_
      rintro x ⟨B, _, ⟨w, σ, hw, hw1, rfl⟩, rfl⟩
      have hw01 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw1
      have hw1_eq : w 1 = 1 - w 0 := by linarith
      have hB : ∑ i : Fin 2, w i • (σ i).permMatrix ℝ =
          w 0 • (σ 0).permMatrix ℝ + (1 - w 0) • (σ 1).permMatrix ℝ := by
        rw [Fin.sum_univ_two, hw1_eq]
      rw [hB]
      exact fin3_perm_pair_bound (σ 0) (σ 1) (hw 0) (by linarith [hw 1])
  have hndvd32 : ∀ k : ℕ, 0 < k → ¬ (3 ∣ 2 ^ k) := by
    intro k _ hdvd
    have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
    have := Nat.dvd_gcd (dvd_refl 3) hdvd
    rw [hcop.gcd_eq_one] at this
    omega
  have hgu32 : gammaUnif 3 2 = 1 / (2 : ℝ) :=
    (part3.2 3 2 (by norm_num) (by norm_num)).2 hndvd32
  have hlt32 : 2 - Real.sqrt 3 < gammaUnif 3 2 := by
    rw [hgu32]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hndvd43 : ∀ k : ℕ, 0 < k → ¬ (4 ∣ 3 ^ k) := by
    intro k _ hdvd
    have hcop : Nat.Coprime 4 (3 ^ k) := (by decide : Nat.Coprime 4 3).pow_right k
    have := Nat.dvd_gcd (dvd_refl 4) hdvd
    rw [hcop.gcd_eq_one] at this
    omega
  have hgu43 : gammaUnif 4 3 = 1 / (3 : ℝ) :=
    (part3.2 4 3 (by norm_num) (by norm_num)).2 hndvd43
  have hgamma43 : gamma 4 3 = 0 := by
    have hle1 : gamma 4 3 ≤ gamma 4 2 := gamma_mono (by norm_num) (by norm_num) (by norm_num)
    have hle2 : gamma 4 2 ≤ gammaUnif 4 2 := (part2 4 2 (by norm_num) (by norm_num)).2.1
    have hgu42 : gammaUnif 4 2 = 0 :=
      (part3.2 4 2 (by norm_num) (by norm_num)).1 ⟨2, by norm_num, by norm_num⟩
    apply le_antisymm (hle1.trans (hle2.trans hgu42.le))
    obtain ⟨⟨B0, hB0p, hB0u, _, _⟩, _, _⟩ := part2 4 3 (by norm_num) (by norm_num)
    refine le_csInf ⟨spectralRadiusQuot B0, B0, hB0p,
        isUnifPermAvg_isConvexPermComb (by norm_num) hB0u, rfl⟩ ?_
    rintro x ⟨B, _, hBc, rfl⟩
    obtain ⟨h0, hrow, hcol⟩ := isConvexPermComb_doublyStochastic hBc
    exact spectralRadiusQuot_nonneg h0 hrow hcol
  refine ⟨⟨hgamma32, hlt32, A3, hA3p, hA3c, hA3sr⟩, ⟨hgamma43, ?_, hndvd43⟩⟩
  rw [hgu43]
  norm_num

private lemma part5 :
    (∀ (n r s : ℕ), 1 ≤ n → 2 ≤ r → r ≤ s → gamma n s ≤ gamma n r) ∧
    (∀ (n : ℕ), 2 ≤ n → gamma n n = 0) ∧
    (∀ (n r k : ℕ), 1 ≤ n → 2 ≤ r → 1 ≤ k → gamma n (r ^ k) ≤ (gamma n r) ^ k) ∧
    (∀ (m n r s : ℕ), 1 ≤ m → 1 ≤ n → 2 ≤ r → 2 ≤ s →
      gamma (m * n) (r * s) ≤ max (gamma m r) (gamma n s)) ∧
    (∀ (n r k : ℕ), 1 ≤ n → 2 ≤ r → 1 ≤ k → (gamma (n ^ k) r) ^ k ≤ gamma n r) :=
  ⟨fun _ _ _ hn hr hrs => gamma_mono hn hr hrs,
   fun _ hn => gamma_diag_eq_zero hn,
   fun _ _ _ hn hr hk => gamma_pow_le hn hr hk,
   fun _ _ _ _ hm hn hr hs => gamma_mul_le_max hm hn hr hs,
   fun _ _ _ hn hr hk => gamma_tensor_pow_le hn hr hk⟩

end OMA.P_mo_396525_c2

theorem OMA.solution : type_of% @OMA.S_mo_396525_c2.main :=
  ⟨OMA.P_mo_396525_c2.part1,
   OMA.P_mo_396525_c2.part2,
   OMA.P_mo_396525_c2.part3,
   OMA.P_mo_396525_c2.part4,
   OMA.P_mo_396525_c2.part5⟩
