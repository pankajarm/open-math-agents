import OMAStatements.S_mo_406433_c2
import Mathlib

namespace P_mo_406433_c2
open OMA.S_mo_406433_c2 Matrix

theorem cancel {n : ℕ} (A P Q : Mat n) (hA : A.IsSymm) :
    (J (Fin n) ℝ * A * P)ᵀ * J (Fin n) ℝ * Q + Pᵀ * J (Fin n) ℝ * (J (Fin n) ℝ * A * Q) = 0 := by
  have h1 : (J (Fin n) ℝ * A * P)ᵀ * J (Fin n) ℝ * Q
      = -(Pᵀ * A * (J (Fin n) ℝ * J (Fin n) ℝ) * Q) := by
    rw [transpose_mul, transpose_mul, J_transpose, hA.eq]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have h2 : Pᵀ * J (Fin n) ℝ * (J (Fin n) ℝ * A * Q)
      = Pᵀ * (J (Fin n) ℝ * J (Fin n) ℝ) * A * Q := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, J_squared]
  simp

theorem pairing {n : ℕ} {A Φ Ψ : ℝ → Mat n} (hA : ∀ t, (A t).IsSymm) (h1 : Solves A Φ)
    (h2 : Solves A Ψ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Φ t)ᵀ * J (Fin n) ℝ * Ψ t = J (Fin n) ℝ := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun τ => ((Φ τ)ᵀ * J (Fin n) ℝ * Ψ τ) i j) 0 (Set.Icc 0 1) t := by
    intro t ht i j
    have e := congrFun (congrFun (cancel (A t) (Φ t) (Ψ t) (hA t)) i) j
    have hs : HasDerivWithinAt
        (fun τ => ∑ b, (∑ a, Φ τ a i * J (Fin n) ℝ a b) * Ψ τ b j)
        (∑ b, ((∑ a, (J (Fin n) ℝ * A t * Φ t) a i * J (Fin n) ℝ a b) * Ψ t b j +
          (∑ a, Φ t a i * J (Fin n) ℝ a b) * (J (Fin n) ℝ * A t * Ψ t) b j)) (Set.Icc 0 1) t := by
      refine HasDerivWithinAt.fun_sum fun b _ => ?_
      refine HasDerivWithinAt.fun_mul ?_ (h2.2 t ht b j)
      exact HasDerivWithinAt.fun_sum fun a _ => (h1.2 t ht a i).mul_const _
    rw [Finset.sum_add_distrib] at hs
    have e' : (∑ b, (∑ a, (J (Fin n) ℝ * A t * Φ t) a i * J (Fin n) ℝ a b) * Ψ t b j +
        ∑ b, (∑ a, Φ t a i * J (Fin n) ℝ a b) * (J (Fin n) ℝ * A t * Ψ t) b j) = 0 := e
    rw [e'] at hs
    exact hs
  intro t ht
  ext i j
  have hc := constant_of_has_deriv_right_zero
    (f := fun τ => ((Φ τ)ᵀ * J (Fin n) ℝ * Ψ τ) i j) (a := 0) (b := 1)
    (fun x hx => (hd x hx i j).continuousWithinAt)
    (fun x hx => (hd x (Set.Ico_subset_Icc_self hx) i j).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) t ht
  simpa [h1.1, h2.1] using hc

theorem unique {n : ℕ} {A Φ Ψ : ℝ → Mat n} (hA : ∀ t, (A t).IsSymm) (h1 : Solves A Φ)
    (h2 : Solves A Ψ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ t = Ψ t := by
  intro t ht
  have e1 := pairing hA h1 h1 t ht
  have e2 := pairing hA h1 h2 t ht
  have hu : IsUnit ((Φ t)ᵀ * J (Fin n) ℝ) := by
    refine IsUnit.of_mul_eq_one (-(Φ t * J (Fin n) ℝ)) ?_
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, e1, J_squared, neg_neg]
  exact hu.mul_left_cancel (e1.trans e2.symm)

/-- The interpolated family. -/
noncomputable def fam {n : ℕ} (S : ℝ → ℝ → Mat n) (Sp Sm : ℝ → Mat n) (T s t : ℝ) : Mat n :=
  S s t + Real.smoothTransition (s - T + 1) • (Sp t - S s t)
    + Real.smoothTransition (-s - T + 1) • (Sm t - S s t)

theorem bound {c x δ : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (h : c ≠ 0 → |x| ≤ δ) (hδ : 0 ≤ δ) :
    |c * x| ≤ δ := by
  by_cases hc : c = 0
  · simpa [hc] using hδ
  · rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg x) h1).trans (h hc)

theorem exists_family (n : ℕ) (S : ℝ → ℝ → Mat n) (Sp Sm : ℝ → Mat n)
    (hS : ∀ s t, (S s t).IsSymm) (hp : ∀ t, (Sp t).IsSymm) (hm : ∀ t, (Sm t).IsSymm)
    (hSp : ∀ δ > 0, ∃ R : ℝ, ∀ s ≥ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |S s t i j - Sp t i j| ≤ δ)
    (hSm : ∀ δ > 0, ∃ R : ℝ, ∀ s ≤ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |S s t i j - Sm t i j| ≤ δ)
    (ε : ℝ) (hε : ε > 0) : ∃ T > 0, ∃ S' : ℝ → ℝ → Mat n,
      (∀ s t, (S' s t).IsSymm) ∧
      (∀ s ≥ T, ∀ t, S' s t = Sp t) ∧ (∀ s ≤ -T, ∀ t, S' s t = Sm t) ∧
      (∀ s, |s| ≤ T - 1 → ∀ t, S' s t = S s t) ∧
      (∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |S' s t i j - S s t i j| ≤ ε) ∧
      (∀ r : ℕ∞, SmoothFamily r S → SmoothFamily r (fun _ => Sp) → SmoothFamily r (fun _ => Sm) →
        SmoothFamily r S') := by
  obtain ⟨R1, h1⟩ := hSp (ε / 2) (by positivity)
  obtain ⟨R2, h2⟩ := hSm (ε / 2) (by positivity)
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : ℝ, 1 ≤ T ∧ R1 ≤ T - 1 ∧ -(T - 1) ≤ R2 :=
    ⟨max 1 (max (R1 + 1) (1 - R2)), le_max_left _ _,
      by linarith [(le_max_left (R1 + 1) (1 - R2)).trans (le_max_right (1 : ℝ) _)],
      by linarith [(le_max_right (R1 + 1) (1 - R2)).trans (le_max_right (1 : ℝ) _)]⟩
  refine ⟨T, by linarith, fam S Sp Sm T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact ((hS s t).add (((hp t).sub (hS s t)).smul _)).add (((hm t).sub (hS s t)).smul _)
  · intro s hs t
    simp only [fam, Real.smoothTransition.one_of_one_le (show 1 ≤ s - T + 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -s - T + 1 ≤ 0 by linarith)]
    simp
  · intro s hs t
    simp only [fam, Real.smoothTransition.one_of_one_le (show 1 ≤ -s - T + 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show s - T + 1 ≤ 0 by linarith)]
    simp
  · intro s hs t
    obtain ⟨ha, hb⟩ := abs_le.mp hs
    simp only [fam, Real.smoothTransition.zero_of_nonpos (show -s - T + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show s - T + 1 ≤ 0 by linarith)]
    simp
  · intro s t ht i j
    have e : fam S Sp Sm T s t i j - S s t i j =
        Real.smoothTransition (s - T + 1) * (Sp t i j - S s t i j)
          + Real.smoothTransition (-s - T + 1) * (Sm t i j - S s t i j) := by
      simp only [fam, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have b1 : |Real.smoothTransition (s - T + 1) * (Sp t i j - S s t i j)| ≤ ε / 2 := by
      refine bound (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_
        (by positivity)
      intro hc
      have : 0 < s - T + 1 := by
        by_contra h
        exact hc (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
      rw [abs_sub_comm]
      exact h1 s (by linarith) t ht i j
    have b2 : |Real.smoothTransition (-s - T + 1) * (Sm t i j - S s t i j)| ≤ ε / 2 := by
      refine bound (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_
        (by positivity)
      intro hc
      have : 0 < -s - T + 1 := by
        by_contra h
        exact hc (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
      rw [abs_sub_comm]
      exact h2 s (by linarith) t ht i j
    rw [e]
    linarith [abs_add_le (Real.smoothTransition (s - T + 1) * (Sp t i j - S s t i j))
      (Real.smoothTransition (-s - T + 1) * (Sm t i j - S s t i j))]
  · intro r a1 a2 a3 i j
    have c1 : ContDiff ℝ r (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - T + 1)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).add contDiff_const)
    have c2 : ContDiff ℝ r (fun p : ℝ × ℝ => Real.smoothTransition (-p.1 - T + 1)) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_fst.neg.sub contDiff_const).add contDiff_const)
    exact ((a1 i j).add (c1.mul ((a2 i j).sub (a1 i j)))).add (c2.mul ((a3 i j).sub (a1 i j)))

end P_mo_406433_c2

theorem OMA.solution : type_of% @OMA.S_mo_406433_c2.main := by
  intro n S Sp Sm hS hp hm hSp hSm ε hε
  obtain ⟨T, hT, S', h1, h2, h3, h4, h5, h6⟩ :=
    P_mo_406433_c2.exists_family n S Sp Sm hS hp hm hSp hSm ε hε
  refine ⟨T, hT, S', h1, h2, h3, h4, h5, h6, fun s Ψ hΨ => ⟨?_, ?_, ?_⟩⟩
  · exact P_mo_406433_c2.pairing (h1 s) hΨ hΨ
  · intro hs Ψp hp'
    rw [show S' s = Sp from funext (h2 s hs)] at hΨ
    exact P_mo_406433_c2.unique hp hΨ hp'
  · intro hs Ψm hm'
    rw [show S' s = Sm from funext (h3 s hs)] at hΨ
    exact P_mo_406433_c2.unique hm hΨ hm'
