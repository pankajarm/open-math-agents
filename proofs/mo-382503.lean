import OMAStatements.S_mo_382503
import Mathlib

namespace W238C

open Finset PowerSeries OMA.S_mo_382503

theorem complete_one {R : Type*} [CommRing R] (n : ℕ) : complete [(1 : R)] n = 1 := by
  simp only [complete]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    have : n - j ≠ 0 := by
      have := Finset.mem_range.mp hj
      omega
    simp [this]
  · intro h; simp at h

theorem schur_one_single {R : Type*} [CommRing R] (a : ℕ) : schur [(1 : R)] [a] = 1 := by
  simp [schur, Matrix.det_unique, complete_one]

theorem schur_one_long {R : Type*} [CommRing R] (s : List ℕ) (h2 : 2 ≤ s.length)
    (hpos : ∀ k ∈ s, 1 ≤ k) : schur [(1 : R)] s = 0 := by
  unfold schur
  have h1 : 1 ≤ s.get ⟨1, by omega⟩ := hpos _ (List.get_mem _ _)
  apply Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
  · simp [Fin.ext_iff]
  · funext j
    simp only [Matrix.of_apply, complete_one]
    rw [if_pos (by simp), if_pos (le_trans h1 (Nat.le_add_right _ _))]

theorem rows_pos {n : ℕ} (p : Nat.Partition n) : ∀ k ∈ rows p, 1 ≤ k := by
  intro k hk
  unfold rows at hk
  rw [Multiset.mem_sort] at hk
  exact p.parts_pos hk

theorem model_one_one {K : Type*} [Field K] [CharZero K] (G : PowerSeries K) (n : ℕ)
    (hn : n ≠ 0) : model G n n [1] [1] = embed (content G 0 [n]) := by
  unfold model
  rw [if_pos rfl]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete n)]
  · have : rows (Nat.Partition.indiscrete n) = [n] := by
      simp [rows, Nat.Partition.indiscrete_parts hn, Multiset.sort_singleton]
    rw [this, schur_one_single]
    simp
  · intro p _ hp
    have hlen : 2 ≤ (rows p).length := by
      unfold rows
      rw [Multiset.length_sort]
      by_contra hc
      have hc' : Multiset.card p.parts = 0 ∨ Multiset.card p.parts = 1 := by omega
      rcases hc' with hc' | hc'
      · rw [Multiset.card_eq_zero] at hc'
        have := p.parts_sum
        rw [hc'] at this
        simp at this
        exact hn this.symm
      · obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp hc'
        apply hp
        have hs := p.parts_sum
        rw [hk] at hs
        simp at hs
        ext1
        rw [hk, Nat.Partition.indiscrete_parts hn, hs]
    rw [schur_one_long _ hlen (rows_pos p)]
    simp
  · intro h; simp at h

theorem model_11 {K : Type*} [Field K] [CharZero K] (G : PowerSeries K) :
    model G 1 1 [1] [1] = embed (C (constantCoeff G)) := by
  rw [model_one_one G 1 one_ne_zero]
  simp [content, rescale_zero]

theorem model_22 {K : Type*} [Field K] [CharZero K] (G : PowerSeries K) :
    model G 2 2 [1] [1] = embed (C (constantCoeff G) * G) := by
  rw [model_one_one G 2 two_ne_zero]
  simp [content, rescale_zero, Finset.prod_range_succ, rescale_one]

theorem embed_coeff {K : Type*} [Field K] (F : PowerSeries K) (n : ℕ) :
    (embed F).coeff (n : ℤ) = PowerSeries.coeff n F := by
  unfold embed
  exact HahnSeries.ofPowerSeries_apply_coeff F n

theorem content_zero_of {K : Type*} [Field K] [CharZero K] (G : PowerSeries K)
    (h0 : constantCoeff G = 0) (k : ℕ) (hk : 1 ≤ k) (ks : List ℕ) :
    content G 0 (k :: ks) = 0 := by
  simp only [content]
  rw [Finset.prod_eq_zero (i := 0) (by simp; omega)]
  · simp
  · simp [rescale_zero, h0]

theorem model_eq_of_zero {K : Type*} [Field K] [CharZero K] (G : PowerSeries K)
    (h0 : constantCoeff G = 0) : model G = model (0 : PowerSeries K) := by
  funext d e x y
  simp only [model]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    congr 2
    have hp := rows_pos p
    revert hp
    cases rows p with
    | nil => intro _; rfl
    | cons k ks =>
      intro hp
      rw [content_zero_of G h0 k (hp k (by simp)), content_zero_of 0 (by simp) k
        (hp k (by simp))]
  · rfl

theorem candidate_model {K : Type*} [Field K] [CharZero K] (G : PowerSeries K) :
    model (candidate (model G)) = model G := by
  by_cases h0 : constantCoeff G = 0
  · have hc : candidate (model G) = 0 := by
      ext n
      simp only [candidate, reconstruct, coeff_mk, model_11, h0, map_zero]
      simp [embed]
    rw [hc, model_eq_of_zero G h0]
  · have hc : candidate (model G) = G := by
      ext n
      simp only [candidate, reconstruct, coeff_mk, model_11, model_22]
      have e1 := embed_coeff (C (constantCoeff G) * G) n
      have e0 := embed_coeff (C (constantCoeff G)) 0
      simp only [Nat.cast_zero] at e0
      rw [e1, e0, coeff_C_mul]
      simp
      field_simp
    rw [hc]

end W238C

open Finset PowerSeries OMA.S_mo_382503 in
theorem OMA.solution : type_of% @OMA.S_mo_382503.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    constructor
    · rintro ⟨G, hG⟩
      rw [hG, W238C.candidate_model]
    · intro h; exact ⟨_, h⟩
  · intro A x y hA
    set a := realize A x y with ha
    have hconst : constantCoeff a = 0 := by
      ext e
      simp [a, realize, hA]
    have hsub : HasSubst a := HasSubst.of_constantCoeff_zero' hconst
    have hpow : ∀ r d, coeff d (a ^ r) = mk fun e => convolutionPower A r d e x y := by
      intro r
      induction r with
      | zero =>
        intro d
        ext e
        by_cases hd : d = 0 <;> by_cases he : e = 0 <;>
          simp [convolutionPower, coeff_one, hd, he]
      | succ r ih =>
        intro d
        ext1 e
        rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [map_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ih]
        simp only [a, realize, coeff_mk, convolutionPower, mulSlice, Nat.succ_eq_add_one]
    have hlow : ∀ r d, d < r → coeff d (a ^ r) = 0 := by
      intro r d hdr
      obtain ⟨b, hb⟩ := X_dvd_iff.mpr hconst
      rw [hb, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
    ext1 d
    rw [coeff_subst' hsub]
    rw [finsum_eq_sum_of_support_subset (s := range (d + 1))]
    · ext1 e
      simp only [realize, coeff_mk, expSlices, map_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hpow, exponentialKernel, coeff_map, coeff_exp, smul_eq_mul, scalarHom,
        RingHom.comp_apply, RingHom.comp_apply, coeff_C_mul, coeff_mk]
      have hq : (algebraMap ℚ ℂ) (1 / (r.factorial : ℚ)) = ((r.factorial : ℂ))⁻¹ := by simp
      rw [hq]
      rfl
    · intro r hr
      rw [Function.mem_support] at hr
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hr
      rw [hlow r d (by omega), smul_zero]
  · intro g d q
    unfold numerator
    by_cases hg : g = 0
    · simp only [hg, if_true, true_and]
      rw [Polynomial.coeff_C_mul_X_pow]
    · simp [hg]
  · intro g q
    exact Polynomial.differentiable _
  · rintro ⟨G, hG⟩
    have h11 := congrArg (fun F => F 1 1 [1] [1]) hG
    have h22 := congrArg (fun F => F 2 2 [1] [1]) hG
    simp only [W238C.model_11, W238C.model_22] at h11 h22
    simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ] at h11 h22
    have e0 := W238C.embed_coeff (C (constantCoeff G)) 0
    rw [← h11] at e0
    simp at e0
    rw [← e0] at h22
    have h := congrArg (fun z : Laurent ℂ => z.coeff ((1 : ℕ) : ℤ)) h22
    simp only [parameter] at h
    rw [show embed (1 : PowerSeries ℂ) * embed X = embed (1 * X) from by simp [embed],
      W238C.embed_coeff, W238C.embed_coeff] at h
    simp at h
