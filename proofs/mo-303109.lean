import OMAStatements.S_mo_303109
import Mathlib

namespace OMA.H297_303109

theorem N_smul {n : ℕ} (t : ℝ) (v : Fin n → ℝ) :
    ∑ i, (t • v) i * (t • v) i = t ^ 2 * ∑ i, v i * v i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem Q_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : Fin n → ℝ) :
    ∑ i, (t • v) i * (M.mulVec (t • v)) i = t ^ 2 * ∑ i, v i * (M.mulVec v) i := by
  rw [Finset.mul_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem N_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ ∑ i, v i * v i :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem N_eq_zero {n : ℕ} (v : Fin n → ℝ) (h : ∑ i, v i * v i = 0) : v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))] at h
  funext i
  exact mul_self_eq_zero.1 (h i (Finset.mem_univ i))

theorem N_pos {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < ∑ i, v i * v i := by
  rcases (N_nonneg v).lt_or_eq with h | h
  · exact h
  · exact absurd (N_eq_zero v h.symm) hv

theorem transfer_low {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (h : ∀ w : Fin n → ℝ, ∑ i, w i * w i = 1 → a ≤ ∑ i, w i * (M.mulVec w) i)
    (v : Fin n → ℝ) : a * ∑ i, v i * v i ≤ ∑ i, v i * (M.mulVec v) i := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hN := N_pos v hv
  set N := ∑ i, v i * v i with hNdef
  set t := (Real.sqrt N)⁻¹ with ht
  have ht2 : t ^ 2 = N⁻¹ := by
    rw [ht, inv_pow, Real.sq_sqrt hN.le]
  have h1 := h (t • v) (by rw [N_smul, ht2]; exact inv_mul_cancel₀ hN.ne')
  rw [Q_smul, ht2] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hN] at h1
  linarith

theorem transfer_up {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (h : ∀ w : Fin n → ℝ, ∑ i, w i * w i = 1 → ∑ i, w i * (M.mulVec w) i ≤ b)
    (v : Fin n → ℝ) : ∑ i, v i * (M.mulVec v) i ≤ b * ∑ i, v i * v i := by
  have := transfer_low (-M) (-b) (fun w hw => by
    have := h w hw
    simp only [Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    linarith) v
  simp only [Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at this
  linarith

theorem S_compact (n : ℕ) : IsCompact {w : Fin n → ℝ | ∑ i, w i * w i = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : w i * w i ≤ ∑ j, w j * w j :=
      Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
        (Finset.mem_univ i)
    have hw' : ∑ j, w j * w j = 1 := hw
    rw [hw'] at h1
    rw [Real.norm_eq_abs]
    nlinarith [abs_mul_abs_self (w i), abs_nonneg (w i)]

theorem G_cont {n : ℕ} (U K : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContinuousOn A U) (hKU : K ⊆ U) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, p.2 i * ((A p.1).mulVec p.2) i)
      (K ×ˢ {w : Fin n → ℝ | ∑ i, w i * w i = 1}) := by
  have hA' : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1)
      (K ×ˢ {w : Fin n → ℝ | ∑ i, w i * w i = 1}) :=
    (hA.mono hKU).comp continuousOn_fst (fun p hp => hp.1)
  simp only [Matrix.mulVec, dotProduct]
  apply continuousOn_finsetSum
  intro i _
  apply ContinuousOn.mul
  · exact ((continuous_apply i).comp continuous_snd).continuousOn
  · apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.mul
    · exact (Continuous.matrix_elem continuous_id i j).comp_continuousOn hA'
    · exact ((continuous_apply j).comp continuous_snd).continuousOn

theorem upper {n : ℕ} (U K : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContinuousOn A U) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ v : Fin n → ℝ,
      ∑ i, v i * ((A x).mulVec v) i ≤ C * ∑ i, v i * v i := by
  obtain ⟨C, hC⟩ := (hK.prod (S_compact n)).exists_bound_of_continuousOn (G_cont U K A hA hKU)
  refine ⟨C, fun x hx v => transfer_up (A x) C (fun w hw => ?_) v⟩
  have := hC (x, w) ⟨hx, hw⟩
  exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)

end OMA.H297_303109

open OMA.H297_303109 in
theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U A hU hA hpos K hKU hK
    obtain ⟨C, hC⟩ := upper U K A hA hKU hK
    have hlow : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ w : Fin n → ℝ, ∑ i, w i * w i = 1 →
        c ≤ ∑ i, w i * ((A x).mulVec w) i := by
      by_cases hne : (K ×ˢ {w : Fin n → ℝ | ∑ i, w i * w i = 1}).Nonempty
      · obtain ⟨p0, hp0, hmin⟩ :=
          (hK.prod (S_compact n)).exists_isMinOn hne (G_cont U K A hA hKU)
        refine ⟨_, hpos p0.1 (hKU hp0.1) p0.2 ?_, fun x hx w hw => isMinOn_iff.1 hmin (x, w) ⟨hx, hw⟩⟩
        intro h0
        have := hp0.2
        simp [h0] at this
      · refine ⟨1, one_pos, fun x hx w hw => ?_⟩
        exact absurd ⟨(x, w), hx, hw⟩ hne
    obtain ⟨c, hc, hlow⟩ := hlow
    refine ⟨c, max C c, hc, le_max_right _ _, fun x hx v => ⟨?_, ?_⟩⟩
    · exact transfer_low (A x) c (hlow x hx) v
    · exact le_trans (hC x hx v) (mul_le_mul_of_nonneg_right (le_max_left _ _) (N_nonneg v))
  · intro n U A hU hA hb x hx v hv
    obtain ⟨c, C, hc, _, h⟩ := hb {x} (by simpa using hx) isCompact_singleton
    have h1 := (h x rfl v).1
    have h2 := N_pos v hv
    nlinarith
  · intro n U A lam hU hA hlam hlpos hlow K hKU hK
    obtain ⟨C, hC⟩ := upper U K A hA hKU hK
    have hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ lam x := by
      by_cases hne : K.Nonempty
      · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (hlam.mono hKU)
        exact ⟨lam x0, hlpos x0 (hKU hx0), fun x hx => hmin hx⟩
      · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩
    obtain ⟨c, hc, hcl⟩ := hc
    refine ⟨c, max C c, hc, le_max_right _ _, fun x hx v => ⟨?_, ?_⟩⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (hcl x hx) (N_nonneg v)) (hlow x (hKU hx) v)
    · exact le_trans (hC x hx v) (mul_le_mul_of_nonneg_right (le_max_left _ _) (N_nonneg v))
  · refine ⟨?_, ?_, ?_⟩
    · apply Continuous.continuousOn
      exact continuous_pi fun i => continuous_pi fun j => by
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq]
          exact continuous_id'
        · simpa [Matrix.diagonal_apply_ne _ h] using continuous_const
    · intro x hx v hv
      have h0 : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        rw [Subsingleton.elim i 0, h]
        rfl
      simp only [Fin.sum_univ_one, Matrix.mulVec_diagonal]
      have := hx.1
      have : 0 < v 0 * v 0 := mul_self_pos.2 h0
      nlinarith
    · rintro ⟨c, hc, h⟩
      have hm : min (c / 2) (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      have := h _ hm (fun _ => 1)
      simp only [Fin.sum_univ_one, Matrix.mulVec_diagonal, mul_one] at this
      have := min_le_left (c / 2) (1 / 2)
      linarith
