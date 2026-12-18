import OMAStatements.S_mo_258246
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_258246

namespace OMA.P_mo_258246

/-! ### Helper lemmas on `l2Inner`, `l2NormSq`, `HasSupport`, and `jacobiApply` -/

lemma l2NormSq_nonneg (N : ℕ) (v : ℕ → ℚ) : 0 ≤ l2NormSq N v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Inner_eq_of_support {N M : ℕ} {u v : ℕ → ℚ} (hNM : N ≤ M)
    (hu : HasSupport N u) : l2Inner M u v = l2Inner N u v := by
  unfold l2Inner
  refine (Finset.sum_subset (Finset.range_mono hNM) ?_).symm
  intro k _ hk
  have hge : N ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
  rw [hu k hge, zero_mul]

lemma l2NormSq_eq_of_support {N M : ℕ} {v : ℕ → ℚ} (hNM : N ≤ M)
    (hv : HasSupport N v) : l2NormSq M v = l2NormSq N v := by
  unfold l2NormSq
  refine (Finset.sum_subset (Finset.range_mono hNM) ?_).symm
  intro k _ hk
  have hge : N ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
  rw [hv k hge, zero_pow (by norm_num)]

lemma hasSupport_jacobiApply (a b : ℕ → ℚ) {N : ℕ} {v : ℕ → ℚ} (hv : HasSupport N v) :
    HasSupport (N + 1) (jacobiApply a b v) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    simp only [jacobiApply]
    rw [hv k' (by omega), hv (k' + 1) (by omega), hv (k' + 2) (by omega)]
    ring

lemma hasSupport_jacobiIter (a b : ℕ → ℚ) (k : ℕ) :
    HasSupport (k + 1) (jacobiIter a b k (basisVec 0)) := by
  induction k with
  | zero =>
    intro m hm
    unfold jacobiIter basisVec
    simp [show m ≠ 0 by omega]
  | succ k ih =>
    exact hasSupport_jacobiApply a b ih

lemma jacobiApply_symm (a b : ℕ → ℚ) (N : ℕ) (u v : ℕ → ℚ)
    (hu : HasSupport N u) (hv : HasSupport N v) :
    l2Inner (N + 1) u (jacobiApply a b v) = l2Inner (N + 1) (jacobiApply a b u) v := by
  -- Prove the general telescoping identity for any M:
  -- l2Inner M u (J v) - l2Inner M (J u) v = a(M-1) * (u(M-1) * v M - u M * v(M-1))
  have hgen : ∀ M : ℕ,
      l2Inner M u (jacobiApply a b v) - l2Inner M (jacobiApply a b u) v =
        if M = 0 then 0 else a (M - 1) * (u (M - 1) * v M - u M * v (M - 1)) := by
    intro M
    induction M with
    | zero => simp [l2Inner]
    | succ M ih =>
      unfold l2Inner at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      cases M with
      | zero =>
        simp [jacobiApply]
        ring
      | succ M' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
        have hsub :
            (∑ x ∈ Finset.range (M' + 1), u x * jacobiApply a b v x +
                u (M' + 1) * jacobiApply a b v (M' + 1)) -
            (∑ x ∈ Finset.range (M' + 1), jacobiApply a b u x * v x +
                jacobiApply a b u (M' + 1) * v (M' + 1)) =
            (∑ x ∈ Finset.range (M' + 1), u x * jacobiApply a b v x -
                ∑ x ∈ Finset.range (M' + 1), jacobiApply a b u x * v x) +
            (u (M' + 1) * jacobiApply a b v (M' + 1) - jacobiApply a b u (M' + 1) * v (M' + 1)) := by
          ring
        rw [hsub, ih]
        simp only [jacobiApply]
        ring
  have h := hgen (N + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
  rw [hu N (le_refl N), hv (N + 1) (by omega), hu (N + 1) (by omega), hv N (le_refl N)] at h
  linarith

/-! ### Part 1: Inverse spectral uniqueness -/

lemma jacobiIter_diag_pos (a b : ℕ → ℚ) (ha : ∀ n, 0 < a n) (n : ℕ) :
    0 < jacobiIter a b n (basisVec 0) n := by
  induction n with
  | zero => simp [jacobiIter, basisVec]
  | succ n ih =>
    simp only [jacobiIter, jacobiApply]
    have hsup := hasSupport_jacobiIter a b n
    rw [hsup (n + 1) (le_refl _), hsup (n + 2) (by omega)]
    have hmul : 0 < a n * jacobiIter a b n (basisVec 0) n := mul_pos (ha n) ih
    linarith

lemma jacobiIter_inner_eq_moment (a b : ℕ → ℚ) (m n : ℕ) :
    l2Inner (m + n + 1) (jacobiIter a b m (basisVec 0)) (jacobiIter a b n (basisVec 0)) =
      spectralMoment a b (m + n) := by
  induction m generalizing n with
  | zero =>
    rw [zero_add]
    simp only [l2Inner, jacobiIter, basisVec, spectralMoment]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  | succ m ih =>
    have hu : HasSupport (m + n + 1) (jacobiIter a b m (basisVec 0)) := fun k hk =>
      hasSupport_jacobiIter a b m k (by omega)
    have hv : HasSupport (m + n + 1) (jacobiIter a b n (basisVec 0)) := fun k hk =>
      hasSupport_jacobiIter a b n k (by omega)
    have hsym := jacobiApply_symm a b (m + n + 1) _ _ hu hv
    have h1 : m + 1 + n + 1 = m + n + 1 + 1 := by omega
    rw [h1]
    change l2Inner (m + n + 1 + 1) (jacobiApply a b (jacobiIter a b m (basisVec 0)))
        (jacobiIter a b n (basisVec 0)) = _
    rw [← hsym]
    have h2 : m + (n + 1) + 1 = m + n + 1 + 1 := by omega
    rw [← h2]
    have h3 : m + 1 + n = m + (n + 1) := by omega
    rw [h3]
    exact ih (n + 1)

lemma jacobiIter_agree (a b a' b' : ℕ → ℚ) (n : ℕ)
    (h : ∀ j < n, a j = a' j ∧ b j = b' j) :
    jacobiIter a b n (basisVec 0) = jacobiIter a' b' n (basisVec 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun j hj => h j (by omega))
    funext k
    unfold jacobiIter
    rw [hprev]
    have hsup := hasSupport_jacobiIter a' b' n
    cases k with
    | zero =>
      simp only [jacobiApply]
      have h0 := h 0 (by omega)
      rw [h0.1, h0.2]
    | succ k' =>
      simp only [jacobiApply]
      by_cases hk : k' < n
      · have h1 := h k' (by omega)
        have h2 := h (k' + 1) (by omega)
        rw [h1.1, h2.1, h2.2]
      · by_cases hk2 : k' = n
        · subst hk2
          have h1 := h k' (by omega)
          rw [hsup (k' + 1) (le_refl _), hsup (k' + 2) (by omega), h1.1]
          ring
        · rw [hsup k' (by omega), hsup (k' + 1) (by omega), hsup (k' + 2) (by omega)]
          ring

theorem part1_uniqueness (a b a' b' : ℕ → ℚ)
    (ha : ∀ n, 0 < a n) (ha' : ∀ n, 0 < a' n)
    (hmom : ∀ k, spectralMoment a b k = spectralMoment a' b' k) :
    ∀ n, a n = a' n ∧ b n = b' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv : jacobiIter a b n (basisVec 0) = jacobiIter a' b' n (basisVec 0) :=
      jacobiIter_agree a b a' b' n ih
    set v := jacobiIter a b n (basisVec 0)
    have hsup : HasSupport (n + 1) v := hasSupport_jacobiIter a b n
    have hvn_pos : 0 < v n := jacobiIter_diag_pos a b ha n
    -- Compare ⟨v, J v⟩ = spectralMoment (2n + 1) = ⟨v, J' v⟩ to get b n = b' n
    have hbn : b n = b' n := by
      have hinner : l2Inner (n + 1) v (jacobiApply a b v) =
          l2Inner (n + 1) v (jacobiApply a' b' v) := by
        have hL : l2Inner (n + (n + 1) + 1) v (jacobiApply a b v) = spectralMoment a b (n + (n + 1)) :=
          jacobiIter_inner_eq_moment a b n (n + 1)
        have hR : l2Inner (n + (n + 1) + 1) v (jacobiApply a' b' v) = spectralMoment a' b' (n + (n + 1)) := by
          rw [hv]; exact jacobiIter_inner_eq_moment a' b' n (n + 1)
        rw [← l2Inner_eq_of_support (by omega : n + 1 ≤ n + (n + 1) + 1) hsup, hL, hmom, ← hR,
            l2Inner_eq_of_support (by omega : n + 1 ≤ n + (n + 1) + 1) hsup]
      unfold l2Inner at hinner
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hinner
      have hinit_sum : ∑ k ∈ Finset.range n, v k * jacobiApply a b v k =
          ∑ k ∈ Finset.range n, v k * jacobiApply a' b' v k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < n := Finset.mem_range.mp hk
        congr 1
        cases k with
        | zero =>
          simp only [jacobiApply]
          have h0 := ih 0 hklt
          rw [h0.1, h0.2]
        | succ k' =>
          simp only [jacobiApply]
          have h1 := ih k' (by omega)
          have h2 := ih (k' + 1) hklt
          rw [h1.1, h2.1, h2.2]
      rw [hinit_sum] at hinner
      have hlast : v n * jacobiApply a b v n = v n * jacobiApply a' b' v n := by linarith
      have hJ : jacobiApply a b v n - jacobiApply a' b' v n = (b n - b' n) * v n := by
        cases n with
        | zero =>
          simp only [jacobiApply]
          rw [hsup 1 (le_refl 1)]
          ring
        | succ n' =>
          simp only [jacobiApply]
          have h1 := ih n' (by omega)
          rw [h1.1, hsup (n' + 2) (le_refl _)]
          ring
      have hdiff : (b n - b' n) * (v n * v n) = 0 := by
        have : v n * (jacobiApply a b v n - jacobiApply a' b' v n) = 0 := by linarith
        rw [hJ] at this
        linarith
      have hvn2 : v n * v n ≠ 0 := mul_ne_zero hvn_pos.ne' hvn_pos.ne'
      have hb0 : b n - b' n = 0 := (mul_eq_zero.mp hdiff).resolve_right hvn2
      linarith
    -- Now compare ‖J v‖² = spectralMoment (2n + 2) = ‖J' v‖² to get a n = a' n
    have han : a n = a' n := by
      have hsupJ : HasSupport (n + 2) (jacobiApply a b v) := hasSupport_jacobiApply a b hsup
      have hsupJ' : HasSupport (n + 2) (jacobiApply a' b' v) := hasSupport_jacobiApply a' b' hsup
      have hnorm : l2Inner (n + 2) (jacobiApply a b v) (jacobiApply a b v) =
          l2Inner (n + 2) (jacobiApply a' b' v) (jacobiApply a' b' v) := by
        have hL : l2Inner ((n + 1) + (n + 1) + 1) (jacobiApply a b v) (jacobiApply a b v) =
            spectralMoment a b ((n + 1) + (n + 1)) :=
          jacobiIter_inner_eq_moment a b (n + 1) (n + 1)
        have hR : l2Inner ((n + 1) + (n + 1) + 1) (jacobiApply a' b' v) (jacobiApply a' b' v) =
            spectralMoment a' b' ((n + 1) + (n + 1)) := by
          rw [hv]; exact jacobiIter_inner_eq_moment a' b' (n + 1) (n + 1)
        rw [← l2Inner_eq_of_support (by omega : n + 2 ≤ (n + 1) + (n + 1) + 1) hsupJ, hL, hmom, ← hR,
            l2Inner_eq_of_support (by omega : n + 2 ≤ (n + 1) + (n + 1) + 1) hsupJ']
      unfold l2Inner at hnorm
      rw [Finset.sum_range_succ (f := fun k => jacobiApply a b v k * jacobiApply a b v k),
          Finset.sum_range_succ (f := fun k => jacobiApply a' b' v k * jacobiApply a' b' v k)] at hnorm
      have hinit : ∑ k ∈ Finset.range (n + 1), jacobiApply a b v k * jacobiApply a b v k =
          ∑ k ∈ Finset.range (n + 1), jacobiApply a' b' v k * jacobiApply a' b' v k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkeq : jacobiApply a b v k = jacobiApply a' b' v k := by
          have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hklt : k < n
          · cases k with
            | zero =>
              simp only [jacobiApply]
              have h0 := ih 0 hklt
              rw [h0.1, h0.2]
            | succ k' =>
              simp only [jacobiApply]
              have h1 := ih k' (by omega)
              have h2 := ih (k' + 1) hklt
              rw [h1.1, h2.1, h2.2]
          · have hke : k = n := by omega
            rw [hke]
            cases n with
            | zero =>
              simp only [jacobiApply]
              rw [hbn, hsup 1 (le_refl 1)]
              ring
            | succ n' =>
              simp only [jacobiApply]
              have h1 := ih n' (by omega)
              rw [h1.1, hbn, hsup (n' + 2) (le_refl _)]
              ring
        rw [hkeq]
      rw [hinit] at hnorm
      have hlast : jacobiApply a b v (n + 1) * jacobiApply a b v (n + 1) =
          jacobiApply a' b' v (n + 1) * jacobiApply a' b' v (n + 1) := by linarith
      have hJn1 : jacobiApply a b v (n + 1) = a n * v n := by
        simp only [jacobiApply]
        rw [hsup (n + 1) (le_refl _), hsup (n + 2) (by omega)]
        ring
      have hJ'n1 : jacobiApply a' b' v (n + 1) = a' n * v n := by
        simp only [jacobiApply]
        rw [hsup (n + 1) (le_refl _), hsup (n + 2) (by omega)]
        ring
      rw [hJn1, hJ'n1] at hlast
      have hsq : (a n - a' n) * (a n + a' n) * (v n * v n) = 0 := by linarith
      have hvn2 : v n * v n ≠ 0 := mul_ne_zero hvn_pos.ne' hvn_pos.ne'
      have hsum_pos : a n + a' n ≠ 0 := (add_pos (ha n) (ha' n)).ne'
      have hdiff0 : (a n - a' n) * (a n + a' n) = 0 := (mul_eq_zero.mp hsq).resolve_right hvn2
      have ha0 : a n - a' n = 0 := (mul_eq_zero.mp hdiff0).resolve_right hsum_pos
      linarith
    exact ⟨han, hbn⟩

/-! ### Part 2: Christoffel–Darboux identity -/

theorem part2_christoffel_darboux (a b : ℕ → ℚ) (ha : ∀ n, a n ≠ 0) :
    ∀ (n : ℕ) (x y : ℚ),
      (x - y) * (∑ k ∈ Finset.range (n + 1), jacobiPolyEval a b k x * jacobiPolyEval a b k y) =
        a n * (jacobiPolyEval a b (n + 1) x * jacobiPolyEval a b n y -
          jacobiPolyEval a b n x * jacobiPolyEval a b (n + 1) y) := by
  intro n x y
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [jacobiPolyEval]
    have ha0 := ha 0
    field_simp [ha0]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [jacobiPolyEval]
    have han := ha (n + 1)
    field_simp [han]
    ring

/-! ### Part 3: Spectrum of the free Jacobi matrix `J₀` -/

lemma freeJacobiApply_zero (v : ℕ → ℚ) : freeJacobiApply v 0 = v 1 := by
  simp [freeJacobiApply, jacobiApply]

lemma freeJacobiApply_succ (v : ℕ → ℚ) (n : ℕ) :
    freeJacobiApply v (n + 1) = v n + v (n + 2) := by
  simp [freeJacobiApply, jacobiApply]

lemma part3_rayleigh (N : ℕ) (v : ℕ → ℚ) (hv : HasSupport N v) :
    |l2Inner N v (freeJacobiApply v)| ≤ 2 * l2NormSq N v := by
  -- Show both -2 * ‖v‖² ≤ ⟨v, J₀ v⟩ and ⟨v, J₀ v⟩ ≤ 2 * ‖v‖²
  have hboth : ∀ s : ℚ, s = 1 ∨ s = -1 →
      s * l2Inner N v (freeJacobiApply v) ≤ 2 * l2NormSq N v := by
    intro s hs
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    -- 2 * ‖v‖² - s * ⟨v, J₀ v⟩ = v 0^2 + ∑_{k < N} (v k - s * v (k+1))^2 ≥ 0
    have hid : ∀ M : ℕ,
        2 * l2NormSq M v - s * l2Inner M v (freeJacobiApply v) =
          (∑ k ∈ Finset.range M, (v k - s * v (k + 1)) ^ 2) +
          (if M = 0 then 0 else v 0 ^ 2 - v M ^ 2 + s * v (M - 1) * v M) := by
      intro M
      induction M with
      | zero => simp [l2NormSq, l2Inner]
      | succ M ih =>
        unfold l2NormSq l2Inner at ih ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        cases M with
        | zero =>
          simp only [Finset.sum_range_zero, zero_add, freeJacobiApply_zero,
            Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self]
          have : (v 0 - s * v 1) ^ 2 = v 0 ^ 2 - 2 * s * v 0 * v 1 + (s * s) * v 1 ^ 2 := by ring
          rw [this, hs2]
          ring
        | succ M' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
          have h1 :
              2 * (∑ k ∈ Finset.range (M' + 1), v k ^ 2 + v (M' + 1) ^ 2) -
              s * (∑ k ∈ Finset.range (M' + 1), v k * freeJacobiApply v k +
                  v (M' + 1) * freeJacobiApply v (M' + 1)) =
              (2 * ∑ k ∈ Finset.range (M' + 1), v k ^ 2 -
                s * ∑ k ∈ Finset.range (M' + 1), v k * freeJacobiApply v k) +
              (2 * v (M' + 1) ^ 2 - s * v (M' + 1) * freeJacobiApply v (M' + 1)) := by ring
          rw [h1, ih, freeJacobiApply_succ]
          have h2 : (v (M' + 1) - s * v (M' + 2)) ^ 2 =
              v (M' + 1) ^ 2 - 2 * s * v (M' + 1) * v (M' + 2) + (s * s) * v (M' + 2) ^ 2 := by ring
          rw [h2, hs2]
          ring
    have h := hid N
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, (v k - s * v (k + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    cases N with
    | zero => simp [l2NormSq, l2Inner]
    | succ N' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
      rw [hv (N' + 1) (le_refl _)] at h
      have hv0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
      linarith
  rw [abs_le]
  constructor
  · have := hboth (-1) (Or.inr rfl); linarith
  · have := hboth 1 (Or.inl rfl); linarith

lemma part3_coercivity (lam : ℚ) (hlam : 2 < |lam|) (N : ℕ) (v : ℕ → ℚ) (hv : HasSupport N v) :
    (|lam| - 2) ^ 2 * l2NormSq N v ≤
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) := by
  -- Expand ‖J₀ v - lam v‖² = ‖J₀ v‖² - 2 lam ⟨v, J₀ v⟩ + lam² ‖v‖²
  have hexpand : ∀ c : ℚ,
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - c * v k) =
        l2NormSq (N + 1) (freeJacobiApply v) - 2 * c * l2Inner N v (freeJacobiApply v) +
        c ^ 2 * l2NormSq N v := by
    intro c
    have h1 : l2NormSq (N + 1) (fun k => freeJacobiApply v k - c * v k) =
        l2NormSq (N + 1) (freeJacobiApply v) - 2 * c * l2Inner (N + 1) v (freeJacobiApply v) +
        c ^ 2 * l2NormSq (N + 1) v := by
      unfold l2NormSq l2Inner
      have hterm : ∀ k, (freeJacobiApply v k - c * v k) ^ 2 =
          freeJacobiApply v k ^ 2 - 2 * c * (v k * freeJacobiApply v k) + c ^ 2 * v k ^ 2 := by
        intro k; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, l2Inner_eq_of_support (Nat.le_succ N) hv, l2NormSq_eq_of_support (Nat.le_succ N) hv]
  have hray := part3_rayleigh N v hv
  rcases le_or_gt 0 lam with hpos | hneg
  · rw [abs_of_nonneg hpos] at hlam ⊢
    have h2nn : 0 ≤ l2NormSq (N + 1) (fun k => freeJacobiApply v k - 2 * v k) :=
      l2NormSq_nonneg _ _
    rw [hexpand 2] at h2nn
    rw [hexpand lam]
    have hray1 : l2Inner N v (freeJacobiApply v) ≤ 2 * l2NormSq N v := (abs_le.mp hray).2
    have hmul : 0 ≤ 2 * (lam - 2) * (2 * l2NormSq N v - l2Inner N v (freeJacobiApply v)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [abs_of_neg hneg] at hlam ⊢
    have h2nn : 0 ≤ l2NormSq (N + 1) (fun k => freeJacobiApply v k - (-2) * v k) :=
      l2NormSq_nonneg _ _
    rw [hexpand (-2)] at h2nn
    rw [hexpand lam]
    have hray1 : -(2 * l2NormSq N v) ≤ l2Inner N v (freeJacobiApply v) := (abs_le.mp hray).1
    have hmul : 0 ≤ 2 * (-lam - 2) * (2 * l2NormSq N v + l2Inner N v (freeJacobiApply v)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Chebyshev recurrence `u 0 = 0`, `u 1 = 1`, `u (k + 2) = lam * u (k + 1) - u k`. -/
def chebSeq (lam : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | k + 2 => lam * chebSeq lam (k + 1) - chebSeq lam k

lemma chebSeq_quadratic (lam : ℚ) (k : ℕ) :
    chebSeq lam k ^ 2 - lam * chebSeq lam k * chebSeq lam (k + 1) + chebSeq lam (k + 1) ^ 2 = 1 := by
  induction k with
  | zero => simp [chebSeq]
  | succ k ih =>
    simp only [chebSeq]
    linarith

/-- Tail-supported Weyl sequence for `J₀` at any `lam ∈ [-2, 2]` and starting index `M₀`. -/
lemma free_weyl_tail (lam : ℚ) (hlam : |lam| ≤ 2) (M₀ : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℚ), M₀ < N ∧ HasSupport N v ∧ (∀ k, k < M₀ → v k = 0) ∧
      0 < l2NormSq N v ∧
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) < ε * l2NormSq N v := by
  have hlam_le : -2 ≤ lam ∧ lam ≤ 2 := abs_le.mp hlam
  by_cases h2 : lam = 2 ∨ lam = -2
  · -- Constant or alternating vector on [M₀, M₀ + L - 1]
    set s : ℚ := if lam = 2 then 1 else -1
    have hs_lam : lam = 2 * s := by rcases h2 with rfl | rfl <;> simp [s]
    have hs2 : s ^ 2 = 1 := by rcases h2 with rfl | rfl <;> simp [s]
    obtain ⟨L, hL⟩ := exists_nat_gt (4 / ε)
    set L' := L + 2
    let v : ℕ → ℚ := fun k => if M₀ ≤ k ∧ k < M₀ + L' then s ^ k else 0
    refine ⟨M₀ + L', v, by omega, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp [v, show ¬ (M₀ ≤ k ∧ k < M₀ + L') by omega]
    · intro k hk; simp [v, show ¬ (M₀ ≤ k ∧ k < M₀ + L') by omega]
    · -- l2NormSq (M₀ + L') v = L' > 0
      have hnorm : l2NormSq (M₀ + L') v = (L' : ℚ) := by
        unfold l2NormSq
        have hsplit : ∑ k ∈ Finset.range (M₀ + L'), v k ^ 2 =
            ∑ k ∈ Finset.range M₀, v k ^ 2 + ∑ k ∈ Finset.range L', v (M₀ + k) ^ 2 := by
          rw [Finset.sum_range_add]
        rw [hsplit]
        have h0 : ∑ k ∈ Finset.range M₀, v k ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := Finset.mem_range.mp hk
            simp [v, show ¬ (M₀ ≤ k ∧ k < M₀ + L') by omega]
        have h1 : ∑ k ∈ Finset.range L', v (M₀ + k) ^ 2 = (L' : ℚ) := by
          have : ∀ k ∈ Finset.range L', v (M₀ + k) ^ 2 = 1 := fun k hk => by
            have := Finset.mem_range.mp hk
            simp only [v, show M₀ ≤ M₀ + k ∧ M₀ + k < M₀ + L' by omega, and_self, ↓reduceIte]
            rw [← pow_mul, mul_comm, pow_mul, hs2, one_pow]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [h0, h1, zero_add]
      rw [hnorm]; positivity
    · -- Bound error: only at k = M₀ - 1, M₀, M₀ + L' - 1, M₀ + L' is (J₀ v - lam v) k ≠ 0, each ≤ 1
      have hnorm : l2NormSq (M₀ + L') v = (L' : ℚ) := by
        unfold l2NormSq
        rw [Finset.sum_range_add]
        have h0 : ∑ k ∈ Finset.range M₀, v k ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := Finset.mem_range.mp hk
            simp [v, show ¬ (M₀ ≤ k ∧ k < M₀ + L') by omega]
        have h1 : ∑ k ∈ Finset.range L', v (M₀ + k) ^ 2 = (L' : ℚ) := by
          have : ∀ k ∈ Finset.range L', v (M₀ + k) ^ 2 = 1 := fun k hk => by
            have := Finset.mem_range.mp hk
            simp only [v, show M₀ ≤ M₀ + k ∧ M₀ + k < M₀ + L' by omega, and_self, ↓reduceIte]
            rw [← pow_mul, mul_comm, pow_mul, hs2, one_pow]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [h0, h1, zero_add]
      have herr_le : l2NormSq (M₀ + L' + 1) (fun k => freeJacobiApply v k - lam * v k) ≤ 4 := by
        unfold l2NormSq
        let B : Finset ℕ := {M₀ - 1, M₀, M₀ + L' - 1, M₀ + L'}
        have hsub : ∑ k ∈ Finset.range (M₀ + L' + 1), (freeJacobiApply v k - lam * v k) ^ 2 ≤
            ∑ k ∈ B, (freeJacobiApply v k - lam * v k) ^ 2 := by
          have h1 : ∑ k ∈ Finset.range (M₀ + L' + 1), (freeJacobiApply v k - lam * v k) ^ 2 =
              ∑ k ∈ Finset.range (M₀ + L' + 1) ∩ B, (freeJacobiApply v k - lam * v k) ^ 2 := by
            refine (Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_).symm
            have hnotB : k ∉ B := fun hB => hnot (Finset.mem_inter.mpr ⟨hk, hB⟩)
            have hne1 : k ≠ M₀ - 1 := fun h => hnotB (by simp [B, h])
            have hne2 : k ≠ M₀ := fun h => hnotB (by simp [B, h])
            have hne3 : k ≠ M₀ + L' - 1 := fun h => hnotB (by simp [B, h])
            have hne4 : k ≠ M₀ + L' := fun h => hnotB (by simp [B, h])
            have hzero : freeJacobiApply v k - lam * v k = 0 := by
              by_cases hin : M₀ < k ∧ k < M₀ + L' - 1
              · cases k with
                | zero => omega
                | succ k' =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show M₀ ≤ k' ∧ k' < M₀ + L' by omega,
                    show M₀ ≤ k' + 1 ∧ k' + 1 < M₀ + L' by omega,
                    show M₀ ≤ k' + 2 ∧ k' + 2 < M₀ + L' by omega, and_self, ↓reduceIte, hs_lam]
                  have hp2 : s ^ (k' + 2) = s ^ k' := by rw [pow_add, hs2, mul_one]
                  have hp1 : 2 * s * s ^ (k' + 1) = 2 * s ^ k' := by
                    have : s * s ^ (k' + 1) = s ^ (k' + 2) := by ring
                    rw [mul_assoc, this, hp2]
                  rw [hp2, hp1]; ring
              · cases k with
                | zero =>
                  rw [freeJacobiApply_zero]
                  simp only [v, show ¬ (M₀ ≤ 0 ∧ 0 < M₀ + L') by omega,
                    show ¬ (M₀ ≤ 1 ∧ 1 < M₀ + L') by omega, ↓reduceIte]
                  ring
                | succ k' =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show ¬ (M₀ ≤ k' ∧ k' < M₀ + L') by omega,
                    show ¬ (M₀ ≤ k' + 1 ∧ k' + 1 < M₀ + L') by omega,
                    show ¬ (M₀ ≤ k' + 2 ∧ k' + 2 < M₀ + L') by omega, ↓reduceIte]
                  ring
            rw [hzero]; norm_num
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => sq_nonneg _)
        have hB_le : ∑ k ∈ B, (freeJacobiApply v k - lam * v k) ^ 2 ≤ ∑ _k ∈ B, (1 : ℚ) := by
          refine Finset.sum_le_sum fun k hkB => ?_
          have h1 : (freeJacobiApply v k - lam * v k) ^ 2 ≤ 1 := by
            by_cases hk1 : k = M₀ - 1 ∧ M₀ ≠ 0
            · rcases hk1 with ⟨rfl, hM0⟩
              cases M₀ with
              | zero => exact absurd rfl hM0
              | succ m =>
                simp only [Nat.add_sub_cancel]
                cases m with
                | zero =>
                  rw [freeJacobiApply_zero]
                  simp only [v, show ¬ (1 ≤ 0 ∧ 0 < 1 + L') by omega,
                    show 1 ≤ 1 ∧ 1 < 1 + L' by omega, and_self, ↓reduceIte]
                  rw [mul_zero, sub_zero, pow_one, hs2]
                | succ m' =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show ¬ (m' + 2 ≤ m' ∧ m' < m' + 2 + L') by omega,
                    show ¬ (m' + 2 ≤ m' + 1 ∧ m' + 1 < m' + 2 + L') by omega,
                    show m' + 2 ≤ m' + 2 ∧ m' + 2 < m' + 2 + L' by omega, and_self, ↓reduceIte]
                  rw [zero_add, mul_zero, sub_zero, ← pow_mul, mul_comm, pow_mul, hs2, one_pow]
            · by_cases hk2 : k = M₀
              · rw [hk2]
                cases M₀ with
                | zero =>
                  rw [freeJacobiApply_zero]
                  simp only [v, show 0 ≤ 0 ∧ 0 < 0 + L' by omega,
                    show 0 ≤ 1 ∧ 1 < 0 + L' by omega, and_self, ↓reduceIte, hs_lam]
                  have : (s ^ 1 - 2 * s * s ^ 0) ^ 2 = s ^ 2 := by ring
                  rw [this, hs2]
                | succ m =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show ¬ (m + 1 ≤ m ∧ m < m + 1 + L') by omega,
                    show m + 1 ≤ m + 1 ∧ m + 1 < m + 1 + L' by omega,
                    show m + 1 ≤ m + 2 ∧ m + 2 < m + 1 + L' by omega, and_self, ↓reduceIte, hs_lam]
                  have : (0 + s ^ (m + 2) - 2 * s * s ^ (m + 1)) ^ 2 = (s ^ 2) ^ (m + 2) := by ring
                  rw [this, hs2, one_pow]
              · by_cases hk3 : k = M₀ + L' - 1
                · rw [hk3]
                  have hpos : M₀ + L' - 1 = (M₀ + L' - 2) + 1 := by omega
                  rw [hpos, freeJacobiApply_succ]
                  simp only [v, show M₀ ≤ M₀ + L' - 2 ∧ M₀ + L' - 2 < M₀ + L' by omega,
                    show M₀ ≤ M₀ + L' - 2 + 1 ∧ M₀ + L' - 2 + 1 < M₀ + L' by omega,
                    show ¬ (M₀ ≤ M₀ + L' - 2 + 2 ∧ M₀ + L' - 2 + 2 < M₀ + L') by omega,
                    and_self, ↓reduceIte, hs_lam]
                  have hsq : (s ^ (M₀ + L' - 2) + 0 - 2 * s * s ^ (M₀ + L' - 2 + 1)) ^ 2 =
                      (s ^ (M₀ + L' - 2) * (1 - 2 * s ^ 2)) ^ 2 := by ring
                  rw [hsq, hs2]
                  have : (s ^ (M₀ + L' - 2) * (1 - 2 * 1)) ^ 2 = (s ^ 2) ^ (M₀ + L' - 2) := by ring
                  rw [this, hs2, one_pow]
                · by_cases hk4 : k = M₀ + L'
                  · rw [hk4]
                    have hpos : M₀ + L' = (M₀ + L' - 1) + 1 := by omega
                    rw [hpos, freeJacobiApply_succ]
                    simp only [v, show M₀ ≤ M₀ + L' - 1 ∧ M₀ + L' - 1 < M₀ + L' by omega,
                      show ¬ (M₀ ≤ M₀ + L' - 1 + 1 ∧ M₀ + L' - 1 + 1 < M₀ + L') by omega,
                      show ¬ (M₀ ≤ M₀ + L' - 1 + 2 ∧ M₀ + L' - 1 + 2 < M₀ + L') by omega,
                      and_self, ↓reduceIte]
                    rw [add_zero, mul_zero, sub_zero, ← pow_mul, mul_comm, pow_mul, hs2, one_pow]
                  · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hkB
                    omega
          exact h1
        have hcard : (B.card : ℚ) ≤ 4 := by
          have : B.card ≤ 4 := by
            dsimp only [B]
            have h1 := Finset.card_insert_le (M₀ - 1) {M₀, M₀ + L' - 1, M₀ + L'}
            have h2 := Finset.card_insert_le M₀ {M₀ + L' - 1, M₀ + L'}
            have h3 := Finset.card_insert_le (M₀ + L' - 1) {M₀ + L'}
            simp at h1 h2 h3 ⊢; omega
          exact_mod_cast this
        calc ∑ k ∈ Finset.range (M₀ + L' + 1), (freeJacobiApply v k - lam * v k) ^ 2
            ≤ ∑ k ∈ B, (freeJacobiApply v k - lam * v k) ^ 2 := hsub
          _ ≤ ∑ _k ∈ B, (1 : ℚ) := hB_le
          _ = (B.card : ℚ) := by simp
          _ ≤ 4 := hcard
      rw [hnorm]
      have hL' : 4 / ε < (L' : ℚ) := by
        have : (L : ℚ) < (L' : ℚ) := by push_cast [L']; linarith
        linarith
      have h4 : 4 < (L' : ℚ) * ε := (div_lt_iff₀ hε).mp hL'
      linarith
  · -- Strict interior |lam| < 2: use Chebyshev sequence chebSeq lam!
    have hlt2 : |lam| < 2 := lt_of_le_of_ne hlam (fun heq => h2 (abs_eq (by norm_num) |>.mp heq))
    have h4m : 0 < 4 - lam ^ 2 := by nlinarith [abs_lt.mp hlt2]
    -- Uniform upper bound: chebSeq lam k ^ 2 ≤ 4 / (4 - lam ^ 2)
    have hcheb_ub : ∀ k, chebSeq lam k ^ 2 ≤ 4 / (4 - lam ^ 2) := by
      intro k
      have hq := chebSeq_quadratic lam k
      have hsq : 0 ≤ (chebSeq lam (k + 1) - (lam / 2) * chebSeq lam k) ^ 2 := sq_nonneg _
      have h1 : (4 - lam ^ 2) / 4 * chebSeq lam k ^ 2 ≤ 1 := by linarith
      rw [le_div_iff₀ h4m]
      linarith
    -- Uniform lower bound on consecutive pairs: 1 / 2 ≤ chebSeq lam k ^ 2 + chebSeq lam (k + 1) ^ 2
    have hcheb_lb : ∀ k, (1 : ℚ) / 2 ≤ chebSeq lam k ^ 2 + chebSeq lam (k + 1) ^ 2 := by
      intro k
      have hq := chebSeq_quadratic lam k
      have hsq1 : 0 ≤ (chebSeq lam k - chebSeq lam (k + 1)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (chebSeq lam k + chebSeq lam (k + 1)) ^ 2 := sq_nonneg _
      nlinarith
    set C : ℚ := 4 / (4 - lam ^ 2)
    have hCpos : 0 < C := div_pos (by norm_num) h4m
    obtain ⟨L, hL⟩ := exists_nat_gt (24 * C / ε)
    set L' := 2 * (L + 2)
    let v : ℕ → ℚ := fun k =>
      if M₀ ≤ k ∧ k < M₀ + L' then chebSeq lam (k - M₀ + 1) else 0
    refine ⟨M₀ + L', v, by omega, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp [v, show ¬ (M₀ ≤ k ∧ k < M₀ + L') by omega]
    · intro k hk; simp [v, show ¬ (M₀ ≤ k ∧ k < M₀ + L') by omega]
    · -- l2NormSq (M₀ + L') v ≥ (L + 2) / 2 > 0
      have hnorm_ge : ((L + 2 : ℕ) : ℚ) / 2 ≤ l2NormSq (M₀ + L') v := by
        unfold l2NormSq
        rw [Finset.sum_range_add]
        have h0 : 0 ≤ ∑ k ∈ Finset.range M₀, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hpair : ∀ m : ℕ, (m : ℚ) / 2 ≤ ∑ k ∈ Finset.range (2 * m), chebSeq lam (k + 1) ^ 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
            rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ]
            have hlb := hcheb_lb (2 * m + 1)
            push_cast
            linarith
        have h1 : ∑ k ∈ Finset.range L', v (M₀ + k) ^ 2 =
            ∑ k ∈ Finset.range (2 * (L + 2)), chebSeq lam (k + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have := Finset.mem_range.mp hk
          simp only [v, show M₀ ≤ M₀ + k ∧ M₀ + k < M₀ + L' by omega, and_self, ↓reduceIte,
            Nat.add_sub_cancel_left]
        rw [h1]
        linarith [hpair (L + 2)]
      have hpos : (0 : ℚ) < ((L + 2 : ℕ) : ℚ) / 2 := by positivity
      linarith
    · -- Norm lower bound + boundary error upper bound ≤ 12 * C
      have hnorm_ge : ((L + 2 : ℕ) : ℚ) / 2 ≤ l2NormSq (M₀ + L') v := by
        unfold l2NormSq
        rw [Finset.sum_range_add]
        have h0 : 0 ≤ ∑ k ∈ Finset.range M₀, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hpair : ∀ m : ℕ, (m : ℚ) / 2 ≤ ∑ k ∈ Finset.range (2 * m), chebSeq lam (k + 1) ^ 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
            rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ]
            have hlb := hcheb_lb (2 * m + 1)
            push_cast
            linarith
        have h1 : ∑ k ∈ Finset.range L', v (M₀ + k) ^ 2 =
            ∑ k ∈ Finset.range (2 * (L + 2)), chebSeq lam (k + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have := Finset.mem_range.mp hk
          simp only [v, show M₀ ≤ M₀ + k ∧ M₀ + k < M₀ + L' by omega, and_self, ↓reduceIte,
            Nat.add_sub_cancel_left]
        rw [h1]
        linarith [hpair (L + 2)]
      -- At every k, v k ^ 2 ≤ C
      have hv_ub : ∀ k, v k ^ 2 ≤ C := fun k => by
        unfold v
        split_ifs
        · exact hcheb_ub _
        · rw [zero_pow (by norm_num)]; exact hCpos.le
      -- At every k, (J₀ v k - lam * v k)^2 ≤ 3 * (v(k-1)^2 + v(k+1)^2 + 4 * v k^2) ≤ 18 * C
      -- Actually, even simpler: only at k ∈ B = {M₀ - 1, M₀, M₀ + L' - 1, M₀ + L'} is it nonzero,
      -- and on B each term is ≤ 3 * (C + C + 4 * C) = 18 * C, no wait: at k = M₀ - 1, M₀ + L' it's ≤ C,
      -- and at k = M₀, M₀ + L' - 1 it's ≤ (|v| + 2|v|)^2? Even simpler: 3 * (C + C + 4*C) = 18*C?
      -- Wait: at k = M₀: J₀ v M₀ - lam * v M₀ = v(M₀ + 1) - lam * v M₀ = u_2 - lam * u_1 = -u_0 = 0!
      -- At k = M₀ + L' - 1: J₀ v k - lam * v k = u_{L'-1} - lam * u_{L'} = -u_{L'+1}, square ≤ C!
      -- So EVERY boundary term has square ≤ C, total error ≤ 4 * C ≤ 12 * C!
      have herr_le : l2NormSq (M₀ + L' + 1) (fun k => freeJacobiApply v k - lam * v k) ≤ 12 * C := by
        unfold l2NormSq
        let B : Finset ℕ := {M₀ - 1, M₀, M₀ + L' - 1, M₀ + L'}
        have hsub : ∑ k ∈ Finset.range (M₀ + L' + 1), (freeJacobiApply v k - lam * v k) ^ 2 ≤
            ∑ k ∈ B, (freeJacobiApply v k - lam * v k) ^ 2 := by
          have h1 : ∑ k ∈ Finset.range (M₀ + L' + 1), (freeJacobiApply v k - lam * v k) ^ 2 =
              ∑ k ∈ Finset.range (M₀ + L' + 1) ∩ B, (freeJacobiApply v k - lam * v k) ^ 2 := by
            refine (Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_).symm
            have hnotB : k ∉ B := fun hB => hnot (Finset.mem_inter.mpr ⟨hk, hB⟩)
            have hne1 : k ≠ M₀ - 1 := fun h => hnotB (by simp [B, h])
            have hne2 : k ≠ M₀ := fun h => hnotB (by simp [B, h])
            have hne3 : k ≠ M₀ + L' - 1 := fun h => hnotB (by simp [B, h])
            have hne4 : k ≠ M₀ + L' := fun h => hnotB (by simp [B, h])
            have hzero : freeJacobiApply v k - lam * v k = 0 := by
              by_cases hin : M₀ < k ∧ k < M₀ + L' - 1
              · cases k with
                | zero => omega
                | succ k' =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show M₀ ≤ k' ∧ k' < M₀ + L' by omega,
                    show M₀ ≤ k' + 1 ∧ k' + 1 < M₀ + L' by omega,
                    show M₀ ≤ k' + 2 ∧ k' + 2 < M₀ + L' by omega, and_self, ↓reduceIte]
                  have e1 : k' + 1 - M₀ + 1 = (k' - M₀ + 1) + 1 := by omega
                  have e2 : k' + 2 - M₀ + 1 = (k' - M₀ + 1) + 2 := by omega
                  rw [e1, e2, chebSeq]
                  ring
              · cases k with
                | zero =>
                  rw [freeJacobiApply_zero]
                  simp only [v, show ¬ (M₀ ≤ 0 ∧ 0 < M₀ + L') by omega,
                    show ¬ (M₀ ≤ 1 ∧ 1 < M₀ + L') by omega, ↓reduceIte]
                  ring
                | succ k' =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show ¬ (M₀ ≤ k' ∧ k' < M₀ + L') by omega,
                    show ¬ (M₀ ≤ k' + 1 ∧ k' + 1 < M₀ + L') by omega,
                    show ¬ (M₀ ≤ k' + 2 ∧ k' + 2 < M₀ + L') by omega, ↓reduceIte]
                  ring
            rw [hzero]; norm_num
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => sq_nonneg _)
        have hB_le : ∑ k ∈ B, (freeJacobiApply v k - lam * v k) ^ 2 ≤ ∑ _k ∈ B, (3 * C) := by
          refine Finset.sum_le_sum fun k hkB => ?_
          have h1 : (freeJacobiApply v k - lam * v k) ^ 2 ≤ C := by
            by_cases hk1 : k = M₀ - 1 ∧ M₀ ≠ 0
            · rcases hk1 with ⟨rfl, hM0⟩
              cases M₀ with
              | zero => exact absurd rfl hM0
              | succ m =>
                simp only [Nat.add_sub_cancel]
                cases m with
                | zero =>
                  rw [freeJacobiApply_zero]
                  simp only [v, show ¬ (1 ≤ 0 ∧ 0 < 1 + L') by omega,
                    show 1 ≤ 1 ∧ 1 < 1 + L' by omega, and_self, ↓reduceIte]
                  rw [mul_zero, sub_zero]
                  exact hcheb_ub _
                | succ m' =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show ¬ (m' + 2 ≤ m' ∧ m' < m' + 2 + L') by omega,
                    show ¬ (m' + 2 ≤ m' + 1 ∧ m' + 1 < m' + 2 + L') by omega,
                    show m' + 2 ≤ m' + 2 ∧ m' + 2 < m' + 2 + L' by omega, and_self, ↓reduceIte]
                  rw [zero_add, mul_zero, sub_zero]
                  exact hcheb_ub _
            · by_cases hk2 : k = M₀
              · rw [hk2]
                cases M₀ with
                | zero =>
                  rw [freeJacobiApply_zero]
                  simp only [v, show 0 ≤ 0 ∧ 0 < 0 + L' by omega,
                    show 0 ≤ 1 ∧ 1 < 0 + L' by omega, and_self, ↓reduceIte]
                  simp only [Nat.sub_zero, zero_add, chebSeq]
                  have : (lam * 1 - 0 - lam * 1) ^ 2 = 0 := by ring
                  rw [this]; exact hCpos.le
                | succ m =>
                  rw [freeJacobiApply_succ]
                  simp only [v, show ¬ (m + 1 ≤ m ∧ m < m + 1 + L') by omega,
                    show m + 1 ≤ m + 1 ∧ m + 1 < m + 1 + L' by omega,
                    show m + 1 ≤ m + 2 ∧ m + 2 < m + 1 + L' by omega, and_self, ↓reduceIte]
                  have e1 : m + 1 - (m + 1) + 1 = 1 := by omega
                  have e2 : m + 2 - (m + 1) + 1 = 2 := by omega
                  rw [e1, e2]
                  have : (0 + chebSeq lam 2 - lam * chebSeq lam 1) ^ 2 = 0 := by
                    simp [chebSeq]
                  rw [this]; exact hCpos.le
              · by_cases hk3 : k = M₀ + L' - 1
                · subst hk3
                  have hpos : M₀ + L' - 1 = (M₀ + L' - 2) + 1 := by omega
                  rw [hpos, freeJacobiApply_succ]
                  simp only [v, show M₀ ≤ M₀ + L' - 2 ∧ M₀ + L' - 2 < M₀ + L' by omega,
                    show M₀ ≤ M₀ + L' - 2 + 1 ∧ M₀ + L' - 2 + 1 < M₀ + L' by omega,
                    show ¬ (M₀ ≤ M₀ + L' - 2 + 2 ∧ M₀ + L' - 2 + 2 < M₀ + L') by omega,
                    and_self, ↓reduceIte]
                  have e1 : M₀ + L' - 2 + 1 - M₀ + 1 = (M₀ + L' - 2 - M₀ + 1) + 1 := by omega
                  rw [e1]
                  have heq : (chebSeq lam (M₀ + L' - 2 - M₀ + 1) + 0 -
                      lam * chebSeq lam (M₀ + L' - 2 - M₀ + 1 + 1)) ^ 2 =
                      chebSeq lam ((M₀ + L' - 2 - M₀ + 1) + 2) ^ 2 := by
                    simp only [chebSeq]; ring
                  rw [heq]; exact hcheb_ub _
                · by_cases hk4 : k = M₀ + L'
                  · subst hk4
                    have hpos : M₀ + L' = (M₀ + L' - 1) + 1 := by omega
                    rw [hpos, freeJacobiApply_succ]
                    simp only [v, show M₀ ≤ M₀ + L' - 1 ∧ M₀ + L' - 1 < M₀ + L' by omega,
                      show ¬ (M₀ ≤ M₀ + L' - 1 + 1 ∧ M₀ + L' - 1 + 1 < M₀ + L') by omega,
                      show ¬ (M₀ ≤ M₀ + L' - 1 + 2 ∧ M₀ + L' - 1 + 2 < M₀ + L') by omega,
                      and_self, ↓reduceIte]
                    rw [add_zero, mul_zero, sub_zero]
                    exact hcheb_ub _
                  · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hkB
                    omega
          linarith
        have hcard : (B.card : ℚ) ≤ 4 := by
          have : B.card ≤ 4 := by
            dsimp only [B]
            have h1 := Finset.card_insert_le (M₀ - 1) {M₀, M₀ + L' - 1, M₀ + L'}
            have h2 := Finset.card_insert_le M₀ {M₀ + L' - 1, M₀ + L'}
            have h3 := Finset.card_insert_le (M₀ + L' - 1) {M₀ + L'}
            simp at h1 h2 h3 ⊢; omega
          exact_mod_cast this
        calc ∑ k ∈ Finset.range (M₀ + L' + 1), (freeJacobiApply v k - lam * v k) ^ 2
            ≤ ∑ k ∈ B, (freeJacobiApply v k - lam * v k) ^ 2 := hsub
          _ ≤ ∑ _k ∈ B, (3 * C) := hB_le
          _ = (B.card : ℚ) * (3 * C) := by simp
          _ ≤ 4 * (3 * C) := by nlinarith
          _ = 12 * C := by ring
      have hL2 : 24 * C / ε < ((L + 2 : ℕ) : ℚ) := by
        have : (L : ℚ) < ((L + 2 : ℕ) : ℚ) := by push_cast; linarith
        linarith
      have h12 : 12 * C < ε * (((L + 2 : ℕ) : ℚ) / 2) := by
        have h24 : 24 * C < ((L + 2 : ℕ) : ℚ) * ε := (div_lt_iff₀ hε).mp hL2
        linarith
      have hmul : ε * (((L + 2 : ℕ) : ℚ) / 2) ≤ ε * l2NormSq (M₀ + L') v :=
        mul_le_mul_of_nonneg_left hnorm_ge hε.le
      linarith

theorem part3_weyl (lam : ℚ) (hlam : |lam| ≤ 2) (ε : ℚ) (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℚ), HasSupport N v ∧ 0 < l2NormSq N v ∧
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) < ε * l2NormSq N v := by
  rcases free_weyl_tail lam hlam 0 ε hε with ⟨N, v, _, hsup, _, hpos, herr⟩
  exact ⟨N, v, hsup, hpos, herr⟩

/-! ### Part 4: Szegő/Nevai class characterization and Hilbert–Schmidt inclusion -/

lemma perturb_diff_bound (a b : ℕ → ℚ) (M : ℕ) (δ : ℚ) (_hδ : 0 ≤ δ)
    (hbound : ∀ n, M ≤ n → |b n| ≤ δ ∧ |a n - 1| ≤ δ)
    (N : ℕ) (v : ℕ → ℚ) (hv : HasSupport N v) :
    l2NormSq (N + 1) (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ≤
      9 * δ ^ 2 * l2NormSq N v := by
  -- Define tail coefficients α n = if n < M then 0 else a n - 1, β n = if n < M then 0 else b n
  let α : ℕ → ℚ := fun n => if n < M then 0 else a n - 1
  let β : ℕ → ℚ := fun n => if n < M then 0 else b n
  have hα : ∀ n, α n ^ 2 ≤ δ ^ 2 := fun n => by
    dsimp [α]
    split_ifs with h
    · exact sq_nonneg δ
    · rw [← sq_abs (a n - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound n (Nat.le_of_not_lt h)).2 2
  have hβ : ∀ n, β n ^ 2 ≤ δ ^ 2 := fun n => by
    dsimp [β]
    split_ifs with h
    · exact sq_nonneg δ
    · rw [← sq_abs (b n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound n (Nat.le_of_not_lt h)).1 2
  have hdiff_zero : jacobiPerturb a b v 0 - jacobiPerturbTrunc a b M v 0 =
      β 0 * v 0 + α 0 * v 1 := by
    simp only [jacobiPerturb, jacobiPerturbTrunc, jacobiApply, freeJacobiApply, α, β]
    split_ifs <;> ring
  have hdiff_succ : ∀ k, jacobiPerturb a b v (k + 1) - jacobiPerturbTrunc a b M v (k + 1) =
      α k * v k + β (k + 1) * v (k + 1) + α (k + 1) * v (k + 2) := by
    intro k
    simp only [jacobiPerturb, jacobiPerturbTrunc, jacobiApply, freeJacobiApply, α, β]
    split_ifs <;> ring
  -- Termwise bound: (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2)
  have hsq3 : ∀ x y z : ℚ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hterm : ∀ k, (jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ^ 2 ≤
      3 * δ ^ 2 * ((if k = 0 then 0 else v (k - 1) ^ 2) + v k ^ 2 + v (k + 1) ^ 2) := by
    intro k
    cases k with
    | zero =>
      rw [hdiff_zero]
      simp only [↓reduceIte, zero_add]
      have h1 := hsq3 0 (β 0 * v 0) (α 0 * v 1)
      have h2 : β 0 ^ 2 * v 0 ^ 2 ≤ δ ^ 2 * v 0 ^ 2 := mul_le_mul_of_nonneg_right (hβ 0) (sq_nonneg _)
      have h3 : α 0 ^ 2 * v 1 ^ 2 ≤ δ ^ 2 * v 1 ^ 2 := mul_le_mul_of_nonneg_right (hα 0) (sq_nonneg _)
      nlinarith
    | succ k' =>
      rw [hdiff_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 := hsq3 (α k' * v k') (β (k' + 1) * v (k' + 1)) (α (k' + 1) * v (k' + 2))
      have h2 : α k' ^ 2 * v k' ^ 2 ≤ δ ^ 2 * v k' ^ 2 := mul_le_mul_of_nonneg_right (hα k') (sq_nonneg _)
      have h3 : β (k' + 1) ^ 2 * v (k' + 1) ^ 2 ≤ δ ^ 2 * v (k' + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (hβ (k' + 1)) (sq_nonneg _)
      have h4 : α (k' + 1) ^ 2 * v (k' + 2) ^ 2 ≤ δ ^ 2 * v (k' + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (hα (k' + 1)) (sq_nonneg _)
      nlinarith
  -- Sum over k ∈ range (N + 1)
  have hsum1 : ∑ k ∈ Finset.range (N + 1), (if k = 0 then (0 : ℚ) else v (k - 1) ^ 2) = l2NormSq N v := by
    rw [Finset.sum_range_succ']
    simp [l2NormSq]
  have hsum2 : ∑ k ∈ Finset.range (N + 1), v k ^ 2 = l2NormSq N v :=
    l2NormSq_eq_of_support (Nat.le_succ N) hv
  have hsum3 : ∑ k ∈ Finset.range (N + 1), v (k + 1) ^ 2 ≤ l2NormSq N v := by
    have h1 : ∑ k ∈ Finset.range (N + 2), v k ^ 2 =
        ∑ k ∈ Finset.range (N + 1), v (k + 1) ^ 2 + v 0 ^ 2 := Finset.sum_range_succ' _ (N + 1)
    have h2 : ∑ k ∈ Finset.range (N + 2), v k ^ 2 = l2NormSq N v :=
      l2NormSq_eq_of_support (by omega : N ≤ N + 2) hv
    linarith [sq_nonneg (v 0)]
  unfold l2NormSq
  calc ∑ k ∈ Finset.range (N + 1), (jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ^ 2
      ≤ ∑ k ∈ Finset.range (N + 1),
          3 * δ ^ 2 * ((if k = 0 then 0 else v (k - 1) ^ 2) + v k ^ 2 + v (k + 1) ^ 2) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 3 * δ ^ 2 * ((∑ k ∈ Finset.range (N + 1), (if k = 0 then 0 else v (k - 1) ^ 2)) +
          (∑ k ∈ Finset.range (N + 1), v k ^ 2) +
          (∑ k ∈ Finset.range (N + 1), v (k + 1) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * δ ^ 2 * (l2NormSq N v + l2NormSq N v + l2NormSq N v) := by
        have : 0 ≤ 3 * δ ^ 2 := by positivity
        nlinarith [hsum1, hsum2, hsum3]
    _ = 9 * δ ^ 2 * l2NormSq N v := by ring

theorem part4_szego_iff (a b : ℕ → ℚ) :
    InSzegoClass a b ↔
      ∀ (ε : ℚ), 0 < ε → ∃ M : ℕ, ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
        l2NormSq (N + 1) (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ≤
          ε * l2NormSq N v := by
  constructor
  · intro hS ε hε
    set δ : ℚ := min 1 (ε / 9)
    have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
    have h9δ : 9 * δ ^ 2 ≤ ε := by
      have h1 : δ ≤ 1 := min_le_left _ _
      have h2 : δ ≤ ε / 9 := min_le_right _ _
      nlinarith
    rcases hS δ hδpos with ⟨M, hM⟩
    refine ⟨M, fun N v hv => ?_⟩
    have hb := perturb_diff_bound a b M δ hδpos.le
      (fun n hn => ⟨(hM n hn).1.le, (hM n hn).2.le⟩) N v hv
    have hnn := l2NormSq_nonneg N v
    nlinarith
  · intro hA ε hε
    rcases hA (ε ^ 2 / 2) (div_pos (sq_pos_of_pos hε) (by norm_num)) with ⟨M, hM⟩
    refine ⟨M, fun n hn => ?_⟩
    have hsup : HasSupport (n + 1) (basisVec n) := fun k hk => by
      simp [basisVec, show k ≠ n by omega]
    have hnorm : l2NormSq (n + 1) (basisVec n) = 1 := by
      unfold l2NormSq basisVec
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
    have hle := hM (n + 1) (basisVec n) hsup
    rw [hnorm, mul_one] at hle
    -- At k = n, the term is (b n)^2; at k = n + 1, the term is (a n - 1)^2
    have hbn_le : (jacobiPerturb a b (basisVec n) n - jacobiPerturbTrunc a b M (basisVec n) n) ^ 2 ≤
        l2NormSq (n + 2) (fun k => jacobiPerturb a b (basisVec n) k - jacobiPerturbTrunc a b M (basisVec n) k) :=
      Finset.single_le_sum (f := fun k => (jacobiPerturb a b (basisVec n) k - jacobiPerturbTrunc a b M (basisVec n) k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have han_le : (jacobiPerturb a b (basisVec n) (n + 1) - jacobiPerturbTrunc a b M (basisVec n) (n + 1)) ^ 2 ≤
        l2NormSq (n + 2) (fun k => jacobiPerturb a b (basisVec n) k - jacobiPerturbTrunc a b M (basisVec n) k) :=
      Finset.single_le_sum (f := fun k => (jacobiPerturb a b (basisVec n) k - jacobiPerturbTrunc a b M (basisVec n) k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have hbn_val : jacobiPerturb a b (basisVec n) n - jacobiPerturbTrunc a b M (basisVec n) n = b n := by
      cases n with
      | zero =>
        simp [jacobiPerturb, jacobiPerturbTrunc, jacobiApply, freeJacobiApply, basisVec,
          show ¬ (0 < M) by omega]
      | succ n' =>
        simp [jacobiPerturb, jacobiPerturbTrunc, jacobiApply, freeJacobiApply, basisVec,
          show ¬ (n' + 1 < M) by omega]
    have han_val : jacobiPerturb a b (basisVec n) (n + 1) - jacobiPerturbTrunc a b M (basisVec n) (n + 1) = a n - 1 := by
      simp [jacobiPerturb, jacobiPerturbTrunc, jacobiApply, freeJacobiApply, basisVec,
        show ¬ (n < M) by omega]
    rw [hbn_val] at hbn_le
    rw [han_val] at han_le
    have hbn2 : b n ^ 2 < ε ^ 2 := by nlinarith
    have han2 : (a n - 1) ^ 2 < ε ^ 2 := by nlinarith
    constructor
    · rw [← sq_abs (b n)] at hbn2
      nlinarith [abs_nonneg (b n)]
    · rw [← sq_abs (a n - 1)] at han2
      nlinarith [abs_nonneg (a n - 1)]

theorem part4_hs_imp_szego (a b : ℕ → ℚ) (hHS : IsHilbertSchmidt a b) : InSzegoClass a b := by
  rcases hHS with ⟨C, hC⟩
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Build a strictly increasing sequence of indices where b n^2 + (a n - 1)^2 ≥ ε^2
  have hstep : ∀ N : ℕ, ∃ n, N ≤ n ∧ ε ^ 2 ≤ b n ^ 2 + (a n - 1) ^ 2 := by
    intro N
    rcases hnot N with ⟨n, hn, hbad⟩
    refine ⟨n, hn, ?_⟩
    by_cases h1 : ε ≤ |b n|
    · have : ε ^ 2 ≤ b n ^ 2 := by
        rw [← sq_abs (b n)]; exact pow_le_pow_left₀ hε.le h1 2
      linarith [sq_nonneg (a n - 1)]
    · have h2 : ε ≤ |a n - 1| := hbad (lt_of_not_ge h1)
      have : ε ^ 2 ≤ (a n - 1) ^ 2 := by
        rw [← sq_abs (a n - 1)]; exact pow_le_pow_left₀ hε.le h2 2
      linarith [sq_nonneg (b n)]
  -- By induction on K, there exists N such that partial sum up to N is ≥ K * ε^2
  have hgrow : ∀ K : ℕ, ∃ N : ℕ,
      (K : ℚ) * ε ^ 2 ≤ (∑ k ∈ Finset.range N, b k ^ 2) + (∑ k ∈ Finset.range N, (a k - 1) ^ 2) := by
    intro K
    induction K with
    | zero => exact ⟨0, by simp⟩
    | succ K ih =>
      rcases ih with ⟨N, hN⟩
      rcases hstep N with ⟨n, hn, hbad⟩
      refine ⟨n + 1, ?_⟩
      have hmono : (∑ k ∈ Finset.range N, b k ^ 2) + (∑ k ∈ Finset.range N, (a k - 1) ^ 2) +
          (b n ^ 2 + (a n - 1) ^ 2) ≤
          (∑ k ∈ Finset.range (n + 1), b k ^ 2) + (∑ k ∈ Finset.range (n + 1), (a k - 1) ^ 2) := by
        have h1 : ∑ k ∈ Finset.range N, b k ^ 2 + b n ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), b k ^ 2 := by
          rw [Finset.sum_range_succ]
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => b k ^ 2) (Finset.range_mono hn)
            (fun _ _ _ => sq_nonneg _)
          linarith
        have h2 : ∑ k ∈ Finset.range N, (a k - 1) ^ 2 + (a n - 1) ^ 2 ≤
            ∑ k ∈ Finset.range (n + 1), (a k - 1) ^ 2 := by
          rw [Finset.sum_range_succ]
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (a k - 1) ^ 2) (Finset.range_mono hn)
            (fun _ _ _ => sq_nonneg _)
          linarith
        linarith
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε ^ 2)
  rcases hgrow K with ⟨N, hN⟩
  have h1 : C < (K : ℚ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).mp hK
  linarith [hC N]

/-! ### Part 5: Essential-spectrum stability -/

theorem part5_ess_spectrum (a b : ℕ → ℚ) (hS : InSzegoClass a b)
    (lam : ℚ) (hlam : |lam| ≤ 2) (M₀ : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℚ), M₀ < N ∧ HasSupport N v ∧ (∀ k, k < M₀ → v k = 0) ∧
      0 < l2NormSq N v ∧
      l2NormSq (N + 1) (fun k => jacobiApply a b v k - lam * v k) < ε * l2NormSq N v := by
  rcases (part4_szego_iff a b).mp hS (ε / 4) (by linarith) with ⟨M₁, hM₁⟩
  set M₂ := max M₀ (M₁ + 2)
  rcases free_weyl_tail lam hlam M₂ (ε / 4) (by linarith) with ⟨N, v, hN, hsup, htail, hpos, hweyl⟩
  refine ⟨N, v, by omega, hsup, fun k hk => htail k (by omega), hpos, ?_⟩
  -- Since v vanishes on k < M₁ + 1, jacobiPerturbTrunc a b M₁ v = 0 everywhere!
  have htrunc0 : ∀ k, jacobiPerturbTrunc a b M₁ v k = 0 := by
    intro k
    cases k with
    | zero =>
      simp only [jacobiPerturbTrunc, jacobiPerturb, jacobiApply, freeJacobiApply]
      rw [htail 0 (by omega), htail 1 (by omega)]
      ring
    | succ k' =>
      simp only [jacobiPerturbTrunc, jacobiPerturb, jacobiApply, freeJacobiApply]
      by_cases hk : k' < M₁
      · rw [htail k' (by omega), htail (k' + 1) (by omega), htail (k' + 2) (by omega)]
        ring
      · have hk1 : ¬ (k' + 1 < M₁) := by omega
        simp [hk, hk1]
  have hK : l2NormSq (N + 1) (jacobiPerturb a b v) ≤ (ε / 4) * l2NormSq N v := by
    have h := hM₁ N v hsup
    have heq : (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M₁ v k) = jacobiPerturb a b v := by
      funext k; rw [htrunc0 k, sub_zero]
    rwa [heq] at h
  -- (J v - lam v) k = (J₀ v - lam v) k + (K v) k, so (J v - lam v)^2 ≤ 2 (J₀ v - lam v)^2 + 2 (K v)^2
  have htri : l2NormSq (N + 1) (fun k => jacobiApply a b v k - lam * v k) ≤
      2 * l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) +
      2 * l2NormSq (N + 1) (jacobiPerturb a b v) := by
    unfold l2NormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have heq : jacobiApply a b v k - lam * v k =
        (freeJacobiApply v k - lam * v k) + jacobiPerturb a b v k := by
      unfold jacobiPerturb; ring
    dsimp only
    rw [heq]
    nlinarith [sq_nonneg ((freeJacobiApply v k - lam * v k) - jacobiPerturb a b v k)]
  linarith

end OMA.P_mo_258246

theorem OMA.solution : type_of% @OMA.S_mo_258246.main :=
  ⟨OMA.P_mo_258246.part1_uniqueness,
   OMA.P_mo_258246.part2_christoffel_darboux,
   ⟨OMA.P_mo_258246.part3_coercivity,
    OMA.P_mo_258246.part3_rayleigh,
    OMA.P_mo_258246.part3_weyl⟩,
   ⟨OMA.P_mo_258246.part4_szego_iff,
    OMA.P_mo_258246.part4_hs_imp_szego⟩,
   OMA.P_mo_258246.part5_ess_spectrum⟩
