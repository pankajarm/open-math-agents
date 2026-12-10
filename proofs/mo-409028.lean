import OMAStatements.S_mo_409028
import Mathlib

open Finset in
theorem OMA.S_mo_409028.key1 {N : ℕ} (θ : Fin N → ℝ) :
    ∏ i, (Complex.I * (Real.sin (θ i) : ℂ) + (Real.cos (θ i) : ℂ)) =
      ∑ A : Finset (Fin N), Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp only [OMA.S_mo_409028.P, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.compl_eq_univ_sdiff]
  ring

open Finset in
theorem OMA.S_mo_409028.key2 {N : ℕ} (θ : Fin N → ℝ) (k : Fin N) :
    ∑ A : Finset (Fin N), (if k ∈ A then Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ) else 0) =
      Complex.I * (Real.sin (θ k) : ℂ) *
        ∏ i ∈ univ.erase k, (Complex.I * (Real.sin (θ i) : ℂ) + (Real.cos (θ i) : ℂ)) := by
  classical
  set g : Fin N → ℂ := Function.update (fun i => (Real.cos (θ i) : ℂ)) k 0 with hg
  have h1 : ∏ i, (Complex.I * (Real.sin (θ i) : ℂ) + g i) =
      Complex.I * (Real.sin (θ k) : ℂ) *
        ∏ i ∈ univ.erase k, (Complex.I * (Real.sin (θ i) : ℂ) + (Real.cos (θ i) : ℂ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp [hg]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have : i ≠ k := Finset.ne_of_mem_erase hi
      simp [hg, this]
  rw [← h1, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  simp only [OMA.S_mo_409028.P, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib,
    Finset.prod_const, ← Finset.compl_eq_univ_sdiff]
  split_ifs with hk
  · have : ∏ i ∈ Aᶜ, g i = ∏ i ∈ Aᶜ, (Real.cos (θ i) : ℂ) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have : i ≠ k := by rintro rfl; simp [hk] at hi
      simp [hg, this]
    rw [this]; ring
  · have : ∏ i ∈ Aᶜ, g i = 0 := by
      apply Finset.prod_eq_zero (i := k) (by simpa using hk)
      simp [hg]
    rw [this]; ring

open Finset in
theorem OMA.S_mo_409028.zexp {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) :
    ∏ i ∈ s, (Complex.I * (Real.sin (θ i) : ℂ) + (Real.cos (θ i) : ℂ)) =
      Complex.exp (((∑ i ∈ s, θ i : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

theorem OMA.S_mo_409028.Ipow_even (m : ℕ) : Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [pow_mul, Complex.I_sq]; push_cast; rfl

theorem OMA.S_mo_409028.w2 (n : ℕ) (x : ℝ) :
    (if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) * x else 0) =
      -(Complex.I ^ n * (((n : ℝ) * x : ℝ) : ℂ)).re := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [OMA.S_mo_409028.Ipow_even, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases m with _ | m
    · simp
    · have h1 : Even (2 * (m + 1)) ∧ 2 ≤ 2 * (m + 1) := ⟨even_two_mul _, by omega⟩
      have h2 : (2 * (m + 1) - 2) / 2 = m := by omega
      rw [if_pos h1, h2, pow_succ]; push_cast; ring
  · have h1 : ¬ (Even (2 * m + 1) ∧ 2 ≤ 2 * m + 1) := fun h => (Nat.not_even_two_mul_add_one m) h.1
    rw [if_neg h1, pow_succ, OMA.S_mo_409028.Ipow_even]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring

theorem OMA.S_mo_409028.w3 (n : ℕ) (x : ℝ) :
    (if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) * x else 0) =
      -(Complex.I ^ n * (((n : ℝ) * x : ℝ) : ℂ)).im + (Complex.I ^ n * ((x : ℝ) : ℂ)).im := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : ¬ (Odd (2 * m) ∧ 3 ≤ 2 * m) := fun h => (Nat.not_odd_iff_even.mpr (even_two_mul m)) h.1
    rw [if_neg h1, OMA.S_mo_409028.Ipow_even, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_im, Complex.ofReal_im]; ring
  · rw [pow_succ, OMA.S_mo_409028.Ipow_even]
    rcases m with _ | m
    · simp [Complex.mul_im]
    · have h1 : Odd (2 * (m + 1) + 1) ∧ 3 ≤ 2 * (m + 1) + 1 := ⟨odd_two_mul_add_one _, by omega⟩
      have h2 : (2 * (m + 1) + 1 - 3) / 2 = m := by omega
      rw [if_pos h1, h2]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      push_cast; ring

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_409028.main := by
  intro N θ hθ
  classical
  set z : Fin N → ℂ := fun i => Complex.I * (Real.sin (θ i) : ℂ) + (Real.cos (θ i) : ℂ) with hz
  -- S1
  have hS1 : ∑ A : Finset (Fin N), (A.card : ℂ) * (Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ)) =
      ∑ k, (-(Complex.I * (Real.sin (θ k) * Real.cos (θ k) : ℝ)) - ((Real.sin (θ k) ^ 2 : ℝ) : ℂ)) := by
    have hc : ∀ A : Finset (Fin N), (A.card : ℂ) = ∑ k, if k ∈ A then 1 else 0 := by
      intro A; simp [Finset.sum_boole]
    calc _ = ∑ A : Finset (Fin N), ∑ k, (if k ∈ A then Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun A _ => ?_)
            rw [hc, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            split_ifs <;> simp
      _ = ∑ k, ∑ A : Finset (Fin N), (if k ∈ A then Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ) else 0) :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [OMA.S_mo_409028.key2, OMA.S_mo_409028.zexp, Finset.sum_erase_eq_sub (Finset.mem_univ k), hθ]
            have e : (((Real.pi - θ k : ℝ)) : ℂ) * Complex.I = ((Real.pi - θ k : ℝ) : ℂ) * Complex.I := rfl
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub]
            push_cast
            ring_nf
            rw [Complex.I_sq]; ring
  have hP : ∑ A : Finset (Fin N), Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ) = -1 := by
    rw [← OMA.S_mo_409028.key1, OMA.S_mo_409028.zexp, hθ, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
    simp
  have hf2 : OMA.S_mo_409028.f2 θ = -(∑ A : Finset (Fin N), (A.card : ℂ) * (Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ))).re := by
    rw [OMA.S_mo_409028.f2, Finset.sum_filter, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [show (A.card : ℂ) * (Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ)) =
      Complex.I ^ A.card * (((A.card : ℝ) * OMA.S_mo_409028.P θ A : ℝ) : ℂ) by push_cast; ring]
    exact OMA.S_mo_409028.w2 _ _
  have hf3 : OMA.S_mo_409028.f3 θ = -(∑ A : Finset (Fin N), (A.card : ℂ) * (Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ))).im
      + (∑ A : Finset (Fin N), Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ)).im := by
    rw [OMA.S_mo_409028.f3, Finset.sum_filter, Complex.im_sum, Complex.im_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [show (A.card : ℂ) * (Complex.I ^ A.card * ((OMA.S_mo_409028.P θ A : ℝ) : ℂ)) =
      Complex.I ^ A.card * (((A.card : ℝ) * OMA.S_mo_409028.P θ A : ℝ) : ℂ) by push_cast; ring]
    exact OMA.S_mo_409028.w3 _ _
  refine ⟨?_, ?_⟩
  · rw [hf3, hS1, hP, Finset.mul_sum]
    simp only [Complex.im_sum, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_im]
    simp only [Complex.neg_im, Complex.one_im, neg_zero, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Real.sin_two_mul]; ring
  · rw [hf2, hS1]
    simp only [Complex.re_sum, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
