import OMAStatements.S_mo_300516_c2
import Mathlib

namespace P300516
open OMA.S_mo_300516_c2 Topology Filter

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b : HilbertBasis ι ℂ V)

noncomputable def N (A : V →L[ℂ] V) : ENNReal := ∑' i, ‖A (b i)‖ₑ ^ 2

lemma hs_eq (A : V →L[ℂ] V) : hsNorm b A = N b A ^ (1 / 2 : ℝ) := rfl

lemma hs_mono {A B : V →L[ℂ] V} (h : N b A ≤ N b B) : hsNorm b A ≤ hsNorm b B :=
  ENNReal.rpow_le_rpow h (by norm_num)

lemma hs_top {A : V →L[ℂ] V} : hsNorm b A ≠ ⊤ ↔ N b A ≠ ⊤ := by
  rw [hs_eq, not_iff_not]
  exact ENNReal.rpow_eq_top_iff_of_pos (by norm_num)

lemma hs_sq (A : V →L[ℂ] V) : N b A = hsNorm b A ^ (2 : ℝ) := by
  rw [hs_eq, ← ENNReal.rpow_mul]; norm_num

lemma parseval (x : V) : ‖x‖ₑ ^ 2 = ∑' j, ‖inner ℂ (b j) x‖ₑ ^ 2 := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  have e : ∀ j, Complex.reCLM (inner ℂ x (b j) * inner ℂ (b j) x) = ‖inner ℂ (b j) x‖ ^ 2 := by
    intro j
    rw [← inner_conj_symm x (b j), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have e2 : Complex.reCLM (inner ℂ x x) = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  simp only [e, e2] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
  refine tsum_congr fun j => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma N_star [CompleteSpace V] (A : V →L[ℂ] V) : N b (star A) = N b A := by
  unfold N
  simp_rw [parseval b (A _), parseval b ((star A) _)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  congr 1
  simp only [enorm_eq_nnnorm]
  rw [RCLike.nnnorm_conj]

lemma N_mul_left (A B : V →L[ℂ] V) : N b (A * B) ≤ ‖A‖ₑ ^ 2 * N b B := by
  unfold N
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (A.le_opENorm _) 2

lemma N_mul_right [CompleteSpace V] (A B : V →L[ℂ] V) : N b (A * B) ≤ ‖B‖ₑ ^ 2 * N b A := by
  rw [← N_star b (A * B), ← N_star b A, star_mul]
  refine (N_mul_left b _ _).trans ?_
  have : ‖star B‖ₑ = ‖B‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_star]
  rw [this]

lemma N_add (A B : V →L[ℂ] V) : N b (A + B) ≤ 2 * (N b A + N b B) := by
  unfold N
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [add_apply]
  simp only [enorm_eq_nnnorm]
  have h1 := nnnorm_add_le (A (b i)) (B (b i))
  have h2 := (pow_le_pow_left₀ zero_le h1 2).trans add_sq_le
  exact_mod_cast h2

lemma N_smul (c : ℂ) (hc : ‖c‖ ≤ 1) (A : V →L[ℂ] V) : N b (c • A) ≤ N b A := by
  refine ENNReal.tsum_le_tsum fun i => pow_le_pow_left₀ zero_le ?_ 2
  rw [smul_apply, ← ofReal_norm, ← ofReal_norm, norm_smul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hc)

lemma norm_le_one [CompleteSpace V] {A : V →L[ℂ] V} (h : star A * A = 1) : ‖A‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := A)
  rw [h] at h1
  have h2 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg A]

lemma enorm_sq_le {A : V →L[ℂ] V} (h : ‖A‖ ≤ 1) : ‖A‖ₑ ^ 2 ≤ 1 := by
  refine pow_le_one₀ zero_le ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

lemma N_comm (L : Submodule ℂ V) [L.HasOrthogonalProjection] (A : V →L[ℂ] V) :
    N b (A * L.starProjection - L.starProjection * A) ≤
      N b (A * unitaryStructure L - unitaryStructure L * A) := by
  have : A * L.starProjection - L.starProjection * A =
      (-Complex.I / 2) • (A * unitaryStructure L - unitaryStructure L * A) := by
    unfold unitaryStructure
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    have : -Complex.I / 2 * Complex.I = 1 / 2 := by
      have := Complex.I_mul_I
      linear_combination (-1 / 2) * this
    rw [this]
    have h : A * (L.starProjection - (1 - L.starProjection)) - (L.starProjection - (1 - L.starProjection)) * A
      = (2 : ℂ) • (A * L.starProjection - L.starProjection * A) := by
      rw [two_smul]; noncomm_ring
    rw [h, smul_smul]
    norm_num
  rw [this]
  refine N_smul b _ ?_ _
  rw [norm_div, norm_neg, Complex.norm_I]
  norm_num

/-- Two nearby self-adjoint projections are intertwined by an invertible close to 1. -/
lemma intertwine [CompleteSpace V] {P Q : V →L[ℂ] V} (hP : P * P = P) (hQ : Q * Q = Q)
    (sP : star P = P) (h : ‖Q - P‖ < 1) :
    ∃ G : (V →L[ℂ] V)ˣ, G * P * (G⁻¹ : (V →L[ℂ] V)ˣ) = Q ∧
      ‖(G : V →L[ℂ] V) - 1‖ < 1 ∧ hsNorm b ((G : V →L[ℂ] V) - 1) ≤ hsNorm b (Q - P) := by
  set R : V →L[ℂ] V := P + P - 1 with hR
  have hRn : ‖R‖ ≤ 1 := by
    apply norm_le_one
    have : star R = R := by rw [hR, star_sub, star_add, sP, star_one]
    rw [this, hR]
    have : (P + P - 1) * (P + P - 1) = 4 • (P * P) - 4 • P + 1 := by noncomm_ring
    rw [this, hP]; simp
  have hn : ‖(Q - P) * R‖ < 1 :=
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hRn)).trans_lt h
  have hn' : ‖-((Q - P) * R)‖ < 1 := by rwa [norm_neg]
  let G := Units.oneSub (-((Q - P) * R)) hn'
  have hG : (G : V →L[ℂ] V) = 1 + (Q - P) * R := by
    change 1 - -((Q - P) * R) = _
    rw [sub_neg_eq_add]
  have hG1 : (G : V →L[ℂ] V) - 1 = (Q - P) * R := by rw [hG]; abel
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [Units.mul_inv_eq_iff_eq_mul, hG, hR]
    have e1 : (1 + (Q - P) * (P + P - 1)) * P = P + 2 • (Q * (P * P)) - Q * P - 2 • (P * P * P) + P * P := by
      noncomm_ring
    have e2 : Q * (1 + (Q - P) * (P + P - 1)) = Q + 2 • (Q * Q * P) - Q * Q - 2 • (Q * (P * P)) + Q * P := by
      noncomm_ring
    rw [e1, e2, hP, hP, hQ]
    abel
  · rwa [hG1]
  · rw [hG1]
    apply hs_mono
    refine (N_mul_right b _ _).trans ?_
    exact mul_le_of_le_one_left zero_le (enorm_sq_le hRn)

end P300516

open P300516 OMA.S_mo_300516_c2 Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_300516_c2.main := by
  intro V ι T _ _ _ _ b L _ U hU hfin hcont P
  have pi : L.starProjection * L.starProjection = L.starProjection := L.isIdempotentElem_starProjection
  have ps : star L.starProjection = L.starProjection := isSelfAdjoint_starProjection L
  have u1 : ∀ t, star (U t) * U t = 1 := fun t => (Unitary.mem_iff.1 (hU t)).1
  have u2 : ∀ t, U t * star (U t) = 1 := fun t => (Unitary.mem_iff.1 (hU t)).2
  have n1 : ∀ t, ‖U t‖ₑ ^ 2 ≤ 1 := fun t => enorm_sq_le (norm_le_one (u1 t))
  have n2 : ∀ t, ‖star (U t)‖ₑ ^ 2 ≤ 1 := fun t => enorm_sq_le (by rw [norm_star]; exact norm_le_one (u1 t))
  have conj_le : ∀ (A B C : V →L[ℂ] V), ‖A‖ₑ ^ 2 ≤ 1 → ‖C‖ₑ ^ 2 ≤ 1 → N b (A * B * C) ≤ N b B := by
    intro A B C hA hC
    refine (N_mul_right b _ _).trans ((mul_le_of_le_one_left zero_le hC).trans ?_)
    exact (N_mul_left b _ _).trans (mul_le_of_le_one_left zero_le hA)
  have hD : ∀ t, N b (U t * L.starProjection - L.starProjection * U t) ≠ ⊤ := by
    intro t
    have h1 : hsNorm b (U t * unitaryStructure L - unitaryStructure L * U t) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin t) le_add_self
    exact ne_top_of_le_ne_top ((hs_top b).1 h1) (N_comm b L _)
  have pp : ∀ t, P t * P t = P t := by
    intro t
    change U t * L.starProjection * star (U t) * (U t * L.starProjection * star (U t)) = _
    calc _ = U t * L.starProjection * (star (U t) * U t) * L.starProjection * star (U t) := by
            simp only [mul_assoc]
      _ = U t * (L.starProjection * L.starProjection) * star (U t) := by
            rw [u1, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [pi]
  have sp : ∀ t, star (P t) = P t := by
    intro t
    change star (U t * L.starProjection * star (U t)) = U t * L.starProjection * star (U t)
    rw [star_mul, star_mul, star_star, ps, mul_assoc]
  refine ⟨fun t => le_antisymm ?_ ?_, fun t => ?_, fun s => ?_, fun s t h => ?_⟩
  · exact hs_mono b (conj_le _ _ _ (n1 t) (n2 t))
  · apply hs_mono b
    have : L.starProjection = star (U t) * P t * U t := by
      change _ = star (U t) * (U t * L.starProjection * star (U t)) * U t
      calc L.starProjection = (star (U t) * U t) * L.starProjection * (star (U t) * U t) := by
            rw [u1, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    calc N b L.starProjection = N b (star (U t) * P t * U t) := by rw [← this]
      _ ≤ _ := conj_le _ _ _ (n2 t) (n1 t)
  · rw [hs_top]
    have e : P t - L.starProjection = (U t * L.starProjection - L.starProjection * U t) * star (U t) := by
      change U t * L.starProjection * star (U t) - _ = _
      rw [sub_mul, mul_assoc L.starProjection, u2, mul_one]
    rw [e]
    exact ne_top_of_le_ne_top (hD t) ((N_mul_right b _ _).trans (mul_le_of_le_one_left zero_le (n2 t)))
  · have a1 : Tendsto (fun t => ‖U t - U s‖ₑ) (𝓝 s) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcont s) (fun _ => zero_le)
        (fun _ => le_self_add)
    have a2 : Tendsto (fun t => hsNorm b ((U t - U s) * unitaryStructure L - unitaryStructure L * (U t - U s)))
        (𝓝 s) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcont s) (fun _ => zero_le)
        (fun _ => le_add_self)
    have a3 := a2.ennrpow_const 2
    simp only [← hs_sq] at a3
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at a3
    have a4 : Tendsto (fun t => ‖U t - U s‖ₑ ^ 2 * N b (U s * L.starProjection - L.starProjection * U s))
        (𝓝 s) (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := N b (U s * L.starProjection - L.starProjection * U s))
        (ENNReal.Tendsto.pow (n := 2) a1) (Or.inr (hD s))
      simpa using this
    have a5 := ENNReal.Tendsto.const_mul (a := 2) (a3.add a4) (Or.inr (by norm_num))
    rw [add_zero, mul_zero] at a5
    have a6 : Tendsto (fun t => N b (P t - P s)) (𝓝 s) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a5 (fun _ => zero_le) fun t => ?_
      have e : P t - P s = ((U t - U s) * L.starProjection - L.starProjection * (U t - U s)) * star (U t) +
          (U s * L.starProjection - L.starProjection * U s) * star (U t - U s) := by
        change U t * L.starProjection * star (U t) - U s * L.starProjection * star (U s) = _
        have x1 : L.starProjection * U t * star (U t) = L.starProjection := by rw [mul_assoc, u2, mul_one]
        have x2 : L.starProjection * U s * star (U s) = L.starProjection := by rw [mul_assoc, u2, mul_one]
        rw [star_sub]
        simp only [sub_mul, mul_sub]
        rw [x1, x2]
        abel
      rw [e]
      refine (N_add b _ _).trans (mul_le_mul_right (add_le_add ?_ ?_) 2)
      · exact ((N_mul_right b _ _).trans (mul_le_of_le_one_left zero_le (n2 t))).trans (N_comm b L _)
      · refine (N_mul_right b _ _).trans ?_
        have : ‖star (U t - U s)‖ₑ = ‖U t - U s‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, norm_star]
        rw [this]
    have a7 := a6.ennrpow_const (1 / 2)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at a7
    exact a7
  · exact intertwine b (pp s) (pp t) (sp s) h
